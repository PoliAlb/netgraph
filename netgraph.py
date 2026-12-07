#!/usr/bin/env python3
"""
netgraph.py — inventario dell'infrastruttura aziendale come grafo gerarchico,
gestito da una shell in stile filesystem e salvato in XML.

Uso:
  netgraph.py --file grafo.xml                 shell interattiva
  netgraph.py --file grafo.xml --summary       dashboard + grafo completo
  netgraph.py --file grafo.xml --summary --depth 3 --no-color | less -R

Nella shell i nodi si comportano come directory: `cd` seleziona un nodo,
`mk` crea un figlio del nodo selezionato. `help` mostra i comandi.

Requisiti: Python >= 3.9, solo libreria standard.
"""
from __future__ import annotations

import argparse
import cmd
import datetime as dt
import ipaddress
import os
import re
import shlex
import shutil
import sys
import uuid
import xml.etree.ElementTree as ET
from collections import Counter, defaultdict
from dataclasses import dataclass
from typing import Callable, Iterator

try:
    import readline
except ImportError:  # es. Windows senza pyreadline3
    readline = None

FORMAT_VERSION = "1"
HISTORY_FILE = os.path.expanduser("~/.netgraph_history")

# --------------------------------------------------------------------------- #
# Colori / misure testo
# --------------------------------------------------------------------------- #
_ANSI = re.compile(r"\x1b\[[0-9;]*m")
USE_COLOR = sys.stdout.isatty() and "NO_COLOR" not in os.environ


def c(text: str, code: str) -> str:
    return f"\x1b[{code}m{text}\x1b[0m" if USE_COLOR and code else text


def vlen(s: str) -> int:
    return len(_ANSI.sub("", s))


def clip(s: str, width: int) -> str:
    if vlen(s) <= width:
        return s
    return _ANSI.sub("", s)[: max(0, width - 1)] + "…"


# --------------------------------------------------------------------------- #
# Validatori
# --------------------------------------------------------------------------- #
def v_date(s: str) -> str:
    for fmt in ("%Y-%m-%d", "%d/%m/%Y"):
        try:
            return dt.datetime.strptime(s.strip(), fmt).date().isoformat()
        except ValueError:
            pass
    raise ValueError("data non valida (AAAA-MM-GG o GG/MM/AAAA)")


def v_cf(s: str) -> str:
    s = s.strip().upper()
    if not re.fullmatch(r"[A-Z0-9]{16}", s):
        raise ValueError("codice fiscale: 16 caratteri alfanumerici")
    return s


def v_email(s: str) -> str:
    if not re.fullmatch(r"[^@\s]+@[^@\s]+\.[^@\s]+", s.strip()):
        raise ValueError("email non valida")
    return s.strip().lower()


def v_ip(s: str) -> str:
    try:
        return str(ipaddress.ip_address(s.strip()))
    except ValueError:
        raise ValueError(f"indirizzo IP non valido: {s}") from None


def v_int(lo: int, hi: int, what: str) -> Callable[[str], str]:
    def f(s: str) -> str:
        try:
            n = int(s)
        except ValueError:
            raise ValueError(f"{what}: numero intero atteso") from None
        if not lo <= n <= hi:
            raise ValueError(f"{what}: valore tra {lo} e {hi}")
        return str(n)
    return f


def v_mac(s: str) -> str:
    h = re.sub(r"[^0-9a-fA-F]", "", s)
    if len(h) != 12:
        raise ValueError("MAC non valido")
    return ":".join(h[i:i + 2] for i in range(0, 12, 2)).lower()


_LABEL = r"(?!-)[a-z0-9-]{1,63}(?<!-)"
_FQDN = re.compile(rf"{_LABEL}(\.{_LABEL})+")


def v_fqdn(s: str) -> str:
    s = s.strip().lower().rstrip(".")
    if len(s) > 253 or not _FQDN.fullmatch(s):
        raise ValueError(f"nome di dominio non valido: {s}")
    return s


# --------------------------------------------------------------------------- #
# Schema dei tipi di nodo
# --------------------------------------------------------------------------- #
@dataclass(frozen=True)
class Field:
    key: str
    label: str
    required: bool = False
    choices: tuple[str, ...] = ()
    validate: Callable[[str], str] | None = None
    private: bool = False          # mai mostrato nel grafo/summary

    def check(self, value: str) -> str:
        value = value.strip()
        if not value:
            if self.required:
                raise ValueError(f"{self.label}: campo obbligatorio")
            return ""
        if self.choices:
            v = value.lower()
            if v not in self.choices:
                raise ValueError(f"{self.label}: valori ammessi {', '.join(self.choices)}")
            return v
        return self.validate(value) if self.validate else value


@dataclass(frozen=True)
class NodeType:
    key: str
    label: str
    plural: str
    icon: str
    color: str
    fields: tuple[Field, ...] = ()
    name_hint: str = "nome"
    summary: tuple[str, ...] = ()  # campi pubblici mostrati accanto al nodo


_P = {"private": True}

TYPES: dict[str, NodeType] = {t.key: t for t in (
    NodeType("gruppo", "Gruppo (sede, reparto, VLAN, rack…)", "Gruppi", "▣", "37",
             (Field("descrizione", "Descrizione"),), summary=("descrizione",)),
    NodeType("dipendente", "Dipendente", "Dipendenti", "●", "33", (
        Field("nome", "Nome", True, **_P),
        Field("cognome", "Cognome", True, **_P),
        Field("matricola", "Matricola", **_P),
        Field("codice_fiscale", "Codice fiscale", validate=v_cf, **_P),
        Field("sesso", "Sesso", choices=("m", "f", "x"), **_P),
        Field("data_nascita", "Data di nascita", validate=v_date, **_P),
        Field("luogo_nascita", "Luogo di nascita", **_P),
        Field("indirizzo", "Indirizzo di residenza", **_P),
        Field("email", "Email", validate=v_email, **_P),
        Field("telefono", "Telefono", **_P),
        Field("reparto", "Reparto", **_P),
        Field("ruolo", "Ruolo/mansione", **_P),
        Field("data_assunzione", "Data di assunzione", validate=v_date, **_P),
    ), name_hint="username (es. m.rossi)"),
    NodeType("host", "Host (PC, notebook, VM, device)", "Host", "■", "34", (
        Field("os", "Sistema operativo"),
        Field("os_versione", "Versione OS"),
        Field("produttore", "Produttore"),
        Field("modello", "Modello"),
        Field("seriale", "Numero di serie"),
        Field("cpu", "CPU"),
        Field("ram", "RAM"),
    ), name_hint="hostname", summary=("os", "os_versione")),
    NodeType("server", "Server (con servizio offerto)", "Server", "▲", "35", (
        Field("servizio", "Servizio offerto", True),
        Field("porta", "Porta", validate=v_int(1, 65535, "porta")),
        Field("protocollo", "Protocollo", choices=("tcp", "udp", "tcp+udp")),
        Field("versione", "Versione del servizio"),
        Field("os", "Sistema operativo"),
    ), name_hint="hostname"),
    NodeType("software", "Software", "Software", "◇", "32", (
        Field("versione", "Versione", True),
        Field("produttore", "Produttore"),
        Field("licenza", "Licenza"),
    ), name_hint="nome prodotto"),
    NodeType("rete", "Nodo di rete (router/switch/ap)", "Apparati rete", "◈", "36", (
        Field("tipo", "Tipo apparato", True, choices=("router", "switch", "ap")),
        Field("produttore", "Produttore"),
        Field("modello", "Modello"),
        Field("seriale", "Numero di serie"),
        Field("firmware", "Firmware"),
    ), name_hint="nome apparato", summary=("tipo", "modello")),
    NodeType("ip", "Indirizzo IP", "IP", "◦", "37", (
        Field("prefisso", "Prefisso (es. 24)", validate=v_int(0, 128, "prefisso")),
        Field("assegnazione", "Assegnazione", choices=("statico", "dhcp", "riservato")),
        Field("vlan", "VLAN", validate=v_int(1, 4094, "vlan")),
        Field("mac", "MAC address", validate=v_mac),
    ), name_hint="indirizzo (es. 10.0.10.14 o 10.0.10.14/24)"),
    NodeType("dominio", "Dominio / FQDN", "Domini", "◎", "31", (
        Field("registrar", "Registrar / DNS provider"),
        Field("scadenza", "Scadenza", validate=v_date),
    ), name_hint="fqdn (es. corp.metis.it)"),
)}

NETWORK_KINDS = ("router", "switch", "ap")
HOSTLIKE = ("host", "server", "rete")

# etichette degli archi padre → figlio
EDGES = {
    ("dipendente", "host"): "possiede", ("dipendente", "*"): "assegnato",
    ("host", "ip"): "ip", ("host", "software"): "esegue", ("host", "server"): "ospita",
    ("host", "dominio"): "fqdn", ("host", "*"): "collegato",
    ("server", "ip"): "ascolta", ("server", "software"): "esegue",
    ("server", "dominio"): "vhost", ("server", "*"): "collegato",
    ("rete", "rete"): "uplink", ("rete", "ip"): "mgmt", ("rete", "*"): "link",
    ("dominio", "dominio"): "sub", ("dominio", "ip"): "A", ("dominio", "*"): "A",
    ("ip", "dominio"): "PTR", ("ip", "*"): "usato da",
    ("software", "*"): "dipende",
}


def edge_label(parent_type: str, child_type: str) -> str:
    return EDGES.get((parent_type, child_type)) or EDGES.get((parent_type, "*"), "")


# --------------------------------------------------------------------------- #
# Modello
# --------------------------------------------------------------------------- #
class Node:
    def __init__(self, name: str, type_: str, attrs: dict | None = None,
                 id_: str | None = None, created: str | None = None):
        self.name = name
        self.type = type_
        self.attrs: dict[str, str] = dict(attrs or {})
        self.id = id_ or uuid.uuid4().hex[:12]
        self.created = created or dt.datetime.now().isoformat(timespec="seconds")
        self.parent: Node | None = None
        self.children: list[Node] = []

    def add(self, child: "Node") -> "Node":
        child.parent = self
        self.children.append(child)
        return child

    def detach(self) -> None:
        if self.parent:
            self.parent.children.remove(self)
            self.parent = None

    def child(self, name: str) -> "Node | None":
        return next((ch for ch in self.children if ch.name == name), None)

    def walk(self) -> Iterator["Node"]:
        yield self
        for ch in self.children:
            yield from ch.walk()

    def ancestors(self) -> Iterator["Node"]:
        n = self.parent
        while n:
            yield n
            n = n.parent

    def root(self) -> "Node":
        n = self
        while n.parent:
            n = n.parent
        return n

    @property
    def path(self) -> str:
        parts = [self.name] + [a.name for a in self.ancestors()][:-1] if self.parent else []
        return "/" + "/".join(reversed(parts))

    def descendants_count(self) -> int:
        return sum(1 for _ in self.walk()) - 1


# --------------------------------------------------------------------------- #
# Persistenza XML
# --------------------------------------------------------------------------- #
def load(path: str, default_name: str | None = None) -> Node:
    if not os.path.exists(path):
        return Node(default_name or "Infrastruttura", "root")
    tree = ET.parse(path)
    r = tree.getroot()
    if r.tag != "netgraph":
        raise ValueError("radice XML diversa da <netgraph>")
    root = Node(r.get("name", "Infrastruttura"), "root", id_="root", created=r.get("created"))

    def rec(el: ET.Element, parent: Node) -> None:
        for ne in el.findall("node"):
            attrs = {a.get("k"): (a.text or "") for a in ne.findall("attr") if a.get("k")}
            n = parent.add(Node(ne.get("name", "?"), ne.get("type", "gruppo"), attrs,
                                ne.get("id"), ne.get("created")))
            rec(ne, n)

    rec(r, root)
    return root


def save(root: Node, path: str) -> None:
    r = ET.Element("netgraph", name=root.name, version=FORMAT_VERSION,
                   created=root.created,
                   saved=dt.datetime.now().isoformat(timespec="seconds"))

    def rec(n: Node, el: ET.Element) -> None:
        for ch in n.children:
            ce = ET.SubElement(el, "node", id=ch.id, type=ch.type, name=ch.name,
                               created=ch.created)
            for k, v in ch.attrs.items():
                if v:
                    ET.SubElement(ce, "attr", k=k).text = v
            rec(ch, ce)

    rec(root, r)
    tree = ET.ElementTree(r)
    ET.indent(tree)
    tmp = f"{path}.tmp"
    tree.write(tmp, encoding="utf-8", xml_declaration=True)
    os.chmod(tmp, 0o600)                     # contiene dati personali
    if os.path.exists(path):
        shutil.copy2(path, f"{path}.bak")
    os.replace(tmp, path)                    # scrittura atomica


# --------------------------------------------------------------------------- #
# Rendering: etichette, albero, ego-graph
# --------------------------------------------------------------------------- #
def short_info(n: Node) -> str:
    a = n.attrs
    if n.type == "ip":
        parts = [f"/{a['prefisso']}" if a.get("prefisso") else "",
                 a.get("assegnazione", ""), f"vlan {a['vlan']}" if a.get("vlan") else ""]
        return " ".join(p for p in parts if p)
    if n.type == "server":
        s = a.get("servizio", "")
        if a.get("porta"):
            s += f" :{a['porta']}" + (f"/{a['protocollo']}" if a.get("protocollo") else "")
        if a.get("versione"):
            s += f" {a['versione']}"
        return s
    if n.type == "software":
        return a.get("versione", "")
    t = TYPES.get(n.type)
    if not t:
        return ""
    return " ".join(a[k] for k in t.summary if a.get(k))


def label(n: Node) -> str:
    if n.type == "root":
        return c(f"◉ {n.name}", "1")
    t = TYPES.get(n.type)
    icon, color = (t.icon, t.color) if t else ("?", "0")
    info = short_info(n)
    return (c(f"{icon} {n.name}", f"1;{color}") + " " + c(f"‹{n.type}›", "2")
            + (" " + c(info, "36") if info else ""))


def link(parent: Node, child: Node) -> str:
    e = edge_label(parent.type, child.type)
    return f"─{c(e, '2;3')}─▶ " if e else "─▶ "


def render_tree(node: Node, max_depth: int | None = None) -> list[str]:
    out = [label(node)]

    def rec(n: Node, prefix: str, depth: int) -> None:
        for i, ch in enumerate(n.children):
            last = i == len(n.children) - 1
            out.append(prefix + ("└─" if last else "├─") + link(n, ch) + label(ch))
            nxt = prefix + ("   " if last else "│  ")
            if ch.children:
                if max_depth is not None and depth + 1 >= max_depth:
                    out.append(nxt + c(f"└╌ … {ch.descendants_count()} discendenti", "2"))
                else:
                    rec(ch, nxt, depth + 1)

    rec(node, "", 0)
    return out


def render_ego(node: Node, depth: int = 2) -> list[str]:
    out: list[str] = []
    focus = render_tree(node, max_depth=depth)
    focus[0] += c("  ◀ selezionato", "1;35")
    anc = list(node.ancestors())[::-1]           # root … parent
    if len(anc) > 1:
        out.append(c(" ▸ ".join(a.name for a in anc[:-1]) + " ▸", "2"))
    if node.parent:
        out.append(label(node.parent))
        lk = "└─" + link(node.parent, node)
        out.append(lk + focus[0])
        pad = " " * vlen(lk)
        out += [pad + line for line in focus[1:]]
    else:
        out += focus

    # stesso oggetto presente altrove nel grafo (es. IP sotto host e sotto dominio)
    if node.type not in ("root", "gruppo"):
        refs = [n for n in node.root().walk()
                if n is not node and n.type == node.type and n.name == node.name]
        if refs:
            out.append("")
            out.append(c(f"↔ {node.type} '{node.name}' presente anche in:", "35"))
            out += [f"   {r.path}" for r in refs[:10]]
            if len(refs) > 10:
                out.append(c(f"   … e altri {len(refs) - 10}", "2"))
    return out


# --------------------------------------------------------------------------- #
# Dashboard
# --------------------------------------------------------------------------- #
def bar(v: int, vmax: int, width: int = 10) -> str:
    if vmax <= 0:
        return c("░" * width, "2")
    full = round(width * v / vmax)
    return c("█" * full, "36") + c("░" * (width - full), "2")


def nearest(n: Node, types: tuple[str, ...]) -> Node | None:
    return next((a for a in n.ancestors() if a.type in types), None)


def analyze(root: Node) -> dict:
    nodes = [n for n in root.walk() if n.type != "root"]
    by_type = Counter(n.type for n in nodes)

    ip_owners: dict[str, dict[str, Node]] = defaultdict(dict)
    for n in nodes:
        if n.type == "ip" and (o := nearest(n, HOSTLIKE)):
            ip_owners[n.name][o.id] = o
    conflicts = {ip: list(o.values()) for ip, o in ip_owners.items() if len(o) > 1}

    sw: dict[str, list[str]] = defaultdict(list)
    for n in nodes:
        if n.type == "software":
            sw[n.name].append(n.attrs.get("versione", "?"))

    today = dt.date.today()
    expiring = []
    for n in nodes:
        if n.type == "dominio" and n.attrs.get("scadenza"):
            try:
                if (dt.date.fromisoformat(n.attrs["scadenza"]) - today).days <= 30:
                    expiring.append(n)
            except ValueError:
                pass

    return {
        "nodes": nodes,
        "by_type": by_type,
        "net": Counter(n.attrs.get("tipo", "?") for n in nodes if n.type == "rete"),
        "services": Counter(n.attrs.get("servizio", "?") for n in nodes if n.type == "server"),
        "software": sw,
        "conflicts": conflicts,
        "host_no_ip": [n for n in nodes if n.type in ("host", "server")
                       and not any(d.type == "ip" for d in n.walk())],
        "host_unassigned": [n for n in nodes if n.type == "host"
                            and not nearest(n, ("dipendente",))],
        "emp_no_asset": [n for n in nodes if n.type == "dipendente" and not n.children],
        "sw_multi": [k for k, v in sw.items() if len(set(v)) > 1],
        "expiring": expiring,
    }


def panels(st: dict) -> list[tuple[str, list[str]]]:
    bt = st["by_type"]
    m = max(bt.values(), default=0)
    asset = [f"{t.icon} {t.plural:<14}{bt.get(k, 0):>4} {bar(bt.get(k, 0), m, 8)}"
             for k, t in TYPES.items()]

    nm = max(st["net"].values(), default=0)
    rete = [f"{k:<8}{st['net'].get(k, 0):>4}  {bar(st['net'].get(k, 0), nm)}"
            for k in NETWORK_KINDS]
    rete.append(c(f"{'totale':<8}{sum(st['net'].values()):>4}", "2"))

    servizi = [f"{name[:20]:<20}{n:>4}" for name, n in st["services"].most_common(6)]

    software = []
    for name, vers in sorted(st["software"].items(), key=lambda kv: -len(kv[1]))[:6]:
        nv = len(set(vers))
        tag = c(f"{nv} ver", "33") if nv > 1 else c(f"v{vers[0]}"[:10], "2")
        software.append(f"{name[:16]:<16} ×{len(vers):<3} {tag}")

    def chk(text: str, n: int, severe: bool = False) -> str:
        mark = c("✓", "32") if n == 0 else (c("✖", "31") if severe else c("⚠", "33"))
        return f"{mark} {text:<25}{n:>4}"

    controlli = [
        chk("IP in conflitto", len(st["conflicts"]), True),
        chk("Domini in scadenza ≤30gg", len(st["expiring"]), True),
        chk("Host/server senza IP", len(st["host_no_ip"])),
        chk("Host non assegnati", len(st["host_unassigned"])),
        chk("Dipendenti senza asset", len(st["emp_no_asset"])),
        chk("Software multi-versione", len(st["sw_multi"])),
    ]
    return [("Asset", asset), ("Rete", rete), ("Servizi", servizi),
            ("Software", software), ("Controlli", controlli)]


def grid(items: list[tuple[str, list[str]]], total_width: int, bw: int = 40) -> list[str]:
    bw = min(bw, total_width)
    per_row = max(1, (total_width + 1) // (bw + 1))
    inner = bw - 2
    out: list[str] = []
    for i in range(0, len(items), per_row):
        chunk = items[i:i + per_row]
        h = max(max(len(rows), 1) for _, rows in chunk)
        boxes = []
        for title, rows in chunk:
            rows = (rows or [c("—", "2")]) + [""] * (h - max(len(rows), 1))
            t = f" {title} "
            b = ["┌" + c(t, "1") + "─" * max(0, inner - len(t)) + "┐"]
            for r in rows:
                r = clip(r, inner - 2)
                b.append("│ " + r + " " * (inner - 2 - vlen(r)) + " │")
            b.append("└" + "─" * inner + "┘")
            boxes.append(b)
        out += [" ".join(lines) for lines in zip(*boxes)]
    return out


def summary(root: Node, path: str, depth: int | None = None) -> list[str]:
    width = shutil.get_terminal_size((120, 40)).columns
    st = analyze(root)
    out = [c(f" {root.name} ", "1;7") + c(
        f"  {os.path.basename(path)} · {len(st['nodes'])} nodi · "
        f"{dt.datetime.now():%Y-%m-%d %H:%M}", "2"), ""]
    out += grid(panels(st), width)
    if st["conflicts"]:
        out.append("")
        out.append(c("IP in conflitto:", "1;31"))
        for ip, owners in st["conflicts"].items():
            out.append(f"  {ip} → " + ", ".join(o.path for o in owners))
    out += ["", c("Grafo ", "1") + c("─" * max(0, min(width, 100) - 6), "2")]
    out += render_tree(root, depth)
    return out


# --------------------------------------------------------------------------- #
# Shell
# --------------------------------------------------------------------------- #
class ShellError(Exception):
    pass


class Abort(Exception):
    pass


def ask(prompt: str, default: str = "") -> str:
    suffix = f" [{default}]" if default else ""
    try:
        v = input(f"  {prompt}{suffix}: ")
    except (EOFError, KeyboardInterrupt):
        print()
        raise Abort from None
    return v if v.strip() else default


def prompt_field(f: Field, current: str = "") -> str:
    hint = f" ({'/'.join(f.choices)})" if f.choices else ""
    mark = "*" if f.required else " "
    while True:
        raw = ask(f"{mark} {f.label}{hint}", current)
        if raw.strip() == "-":
            raw = ""
        try:
            return f.check(raw)
        except ValueError as e:
            print("    " + c(str(e), "31"))


def resolve_type(tok: str) -> tuple[str, dict[str, str]]:
    tok = tok.strip().lower()
    if tok in TYPES:
        return tok, {}
    if tok in NETWORK_KINDS:
        return "rete", {"tipo": tok}
    matches = [k for k in TYPES if tok and k.startswith(tok)]
    if len(matches) == 1:
        return matches[0], {}
    raise ShellError(f"tipo sconosciuto '{tok}' — tipi: {', '.join(TYPES)}, "
                     f"{', '.join(NETWORK_KINDS)}")


def normalize_name(type_key: str, name: str, kv: dict[str, str]) -> str:
    name = name.strip()
    if type_key == "ip":
        addr, _, pfx = name.partition("/")
        name = v_ip(addr)
        if pfx:
            kv.setdefault("prefisso", pfx)
    elif type_key == "dominio":
        name = v_fqdn(name)
    if not name or name in (".", "..") or "/" in name:
        raise ShellError(f"nome non valido: '{name}'")
    return name


def split_args(tokens: list[str]) -> tuple[list[str], dict[str, str]]:
    pos, kv = [], {}
    for t in tokens:
        if "=" in t and not t.startswith("="):
            k, v = t.split("=", 1)
            kv[k.strip()] = v
        else:
            pos.append(t)
    return pos, kv


class Shell(cmd.Cmd):
    def __init__(self, root: Node, path: str):
        super().__init__()
        self.root, self.path, self.cwd = root, path, root
        self.interactive = sys.stdin.isatty()
        new = "nuovo file" if not os.path.exists(path) else f"{root.descendants_count()} nodi"
        self.intro = (c(f"netgraph — {path} ({new})", "1")
                      + c("\n'help' per i comandi, 'types' per i tipi di nodo, Tab completa i percorsi.", "2"))

    # --- infrastruttura cmd ------------------------------------------------
    @property
    def prompt(self) -> str:  # type: ignore[override]
        p = f"{self.root.name}:{self.cwd.path}"
        if USE_COLOR and readline and self.interactive:
            return f"\001\x1b[1;34m\002{p}\001\x1b[0m\002$ "
        return f"{p}$ "

    def preloop(self) -> None:
        if readline:
            readline.set_completer_delims(" \t\n")
            try:
                readline.read_history_file(HISTORY_FILE)
            except OSError:
                pass

    def postloop(self) -> None:
        if readline:
            try:
                readline.set_history_length(2000)
                readline.write_history_file(HISTORY_FILE)
            except OSError:
                pass

    def onecmd(self, line: str) -> bool:
        try:
            return super().onecmd(line)
        except Abort:
            print(c("annullato", "33"))
        except (ShellError, ValueError) as e:
            print(c(f"errore: {e}", "31"))
        return False

    def emptyline(self) -> bool:
        return False

    def default(self, line: str) -> None:
        print(c(f"comando sconosciuto: {line.split()[0]} — 'help' per l'elenco", "31"))

    # --- helper -------------------------------------------------------------
    def resolve(self, p: str | None) -> Node:
        if not p:
            return self.cwd
        node = self.root if p.startswith("/") else self.cwd
        for part in p.split("/"):
            if part in ("", "."):
                continue
            if part == "..":
                node = node.parent or node
                continue
            nxt = node.child(part)
            if nxt is None:
                raise ShellError(f"nodo non trovato: {p}")
            node = nxt
        return node

    def commit(self) -> None:
        save(self.root, self.path)

    def fill(self, t: NodeType, kv: dict[str, str], current: dict[str, str] | None,
             prompt_optional: bool) -> dict[str, str]:
        known = {f.key for f in t.fields}
        if unknown := set(kv) - known:
            raise ShellError(f"campi non previsti per '{t.key}': {', '.join(sorted(unknown))}"
                             f" (validi: {', '.join(f.key for f in t.fields)})")
        attrs = dict(current or {})
        to_prompt = []
        for f in t.fields:
            if f.key in kv:
                try:
                    attrs[f.key] = f.check(kv[f.key])
                except ValueError as e:
                    raise ShellError(str(e)) from None
            elif prompt_optional or (f.required and not attrs.get(f.key)):
                to_prompt.append(f)
        if to_prompt:
            print(c(f"  {t.label} — * obbligatorio, Invio = "
                    f"{'mantieni' if current else 'salta'}, '-' = svuota", "2"))
            for f in to_prompt:
                attrs[f.key] = prompt_field(f, attrs.get(f.key, ""))
        return {k: v for k, v in attrs.items() if v}

    def choose_type(self) -> tuple[str, dict[str, str]]:
        keys = list(TYPES)
        print("  Tipo del nodo:")
        for i, k in enumerate(keys, 1):
            print(f"   {i}) {TYPES[k].icon} {k:<11}{c(TYPES[k].label, '2')}")
        while True:
            raw = ask("Tipo (numero o nome)")
            if raw.isdigit() and 1 <= int(raw) <= len(keys):
                return keys[int(raw) - 1], {}
            try:
                return resolve_type(raw)
            except ShellError as e:
                print("    " + c(str(e), "31"))

    # --- comandi: navigazione -----------------------------------------------
    def do_ls(self, line: str) -> None:
        """ls [-l] [percorso] — elenca i figli del nodo."""
        pos = shlex.split(line)
        long = "-l" in pos
        pos = [p for p in pos if p != "-l"]
        node = self.resolve(pos[0] if pos else None)
        if not node.children:
            print(c("(nessun figlio)", "2"))
            return
        for ch in node.children:
            n = ch.descendants_count()
            extra = c(f"  [{n}]", "2") if n else ""
            if long:
                e = edge_label(node.type, ch.type) or "-"
                print(f"{c(ch.id, '2')} {c(f'{e:<10}', '2;3')} {label(ch)}{extra}"
                      f"  {c(ch.created, '2')}")
            else:
                print(label(ch) + extra)

    def do_cd(self, line: str) -> None:
        """cd [percorso] — seleziona un nodo (senza argomenti: radice). Supporta .. e /."""
        pos = shlex.split(line)
        self.cwd = self.resolve(pos[0]) if pos else self.root

    def do_pwd(self, line: str) -> None:
        """pwd — percorso del nodo selezionato."""
        print(self.cwd.path)

    # --- comandi: creazione / modifica --------------------------------------
    def do_mk(self, line: str) -> None:
        """mk [-q] <nome> [tipo] [campo=valore ...] — crea un figlio del nodo selezionato.
        Senza tipo viene chiesto. Tipi: gruppo dipendente host server software rete ip dominio
        (scorciatoie: router, switch, ap). I campi non passati vengono chiesti;
        con -q si chiedono solo gli obbligatori mancanti.
        Es.: mk m.rossi dipendente     mk SW-CORE-01 switch modello=C9300
             mk 10.0.10.14/24 ip -q    mk web01 server servizio=nginx porta=443"""
        tokens = shlex.split(line)
        quick = "-q" in tokens
        pos, kv = split_args([t for t in tokens if t != "-q"])
        if not pos:
            raise ShellError("uso: mk [-q] <nome> [tipo] [campo=valore ...]")
        type_key, preset = resolve_type(pos[1]) if len(pos) > 1 else self.choose_type()
        for k, v in preset.items():
            kv.setdefault(k, v)
        t = TYPES[type_key]
        name = normalize_name(type_key, pos[0], kv)
        if self.cwd.child(name):
            raise ShellError(f"esiste già '{name}' in {self.cwd.path}")
        attrs = self.fill(t, kv, None, prompt_optional=not quick)
        node = self.cwd.add(Node(name, type_key, attrs))
        self.commit()
        print(c("✓ creato ", "32") + label(node) + c(f"  in {self.cwd.path}", "2"))

    do_add = do_mkdir = do_touch = do_mk

    def do_edit(self, line: str) -> None:
        """edit [percorso] [campo=valore ...] — modifica i campi di un nodo.
        Senza campo=valore richiede tutti i campi (Invio mantiene, '-' svuota)."""
        pos, kv = split_args(shlex.split(line))
        node = self.resolve(pos[0] if pos else None)
        if node.type == "root":
            raise ShellError("la radice non ha campi (usa 'rename / <nome>')")
        t = TYPES.get(node.type)
        if not t:
            raise ShellError(f"tipo '{node.type}' non gestito")
        node.attrs = self.fill(t, kv, node.attrs, prompt_optional=not kv)
        self.commit()
        print(c("✓ aggiornato ", "32") + label(node))

    def do_rename(self, line: str) -> None:
        """rename <percorso> <nuovo_nome> — rinomina un nodo (anche la radice: rename / Nome)."""
        pos = shlex.split(line)
        if len(pos) != 2:
            raise ShellError("uso: rename <percorso> <nuovo_nome>")
        node = self.resolve(pos[0])
        if node.type == "root":
            node.name = pos[1]
        else:
            kv: dict[str, str] = {}
            new = normalize_name(node.type, pos[1], kv)
            if node.parent and node.parent.child(new) not in (None, node):
                raise ShellError(f"esiste già '{new}' in {node.parent.path}")
            node.name = new
            if "prefisso" in kv:
                node.attrs["prefisso"] = TYPES["ip"].fields[0].check(kv["prefisso"])
        self.commit()
        print(c("✓ rinominato ", "32") + node.path)

    def do_mv(self, line: str) -> None:
        """mv <percorso> <nuovo_padre> — sposta un nodo (con tutto il sottoalbero)."""
        pos = shlex.split(line)
        if len(pos) != 2:
            raise ShellError("uso: mv <percorso> <nuovo_padre>")
        src, dst = self.resolve(pos[0]), self.resolve(pos[1])
        if src.type == "root":
            raise ShellError("impossibile spostare la radice")
        if dst is src or src in dst.ancestors():
            raise ShellError("destinazione interna al nodo da spostare")
        if dst.child(src.name):
            raise ShellError(f"esiste già '{src.name}' in {dst.path}")
        src.detach()
        dst.add(src)
        self.commit()
        print(c("✓ spostato ", "32") + src.path)

    def do_rm(self, line: str) -> None:
        """rm [-r] [-f] <percorso> — elimina un nodo; -r per nodi con figli, -f senza conferma."""
        tokens = shlex.split(line)
        rec, force = "-r" in tokens or "-rf" in tokens, "-f" in tokens or "-rf" in tokens
        pos = [t for t in tokens if t not in ("-r", "-f", "-rf")]
        if len(pos) != 1:
            raise ShellError("uso: rm [-r] [-f] <percorso>")
        node = self.resolve(pos[0])
        if node.type == "root":
            raise ShellError("impossibile eliminare la radice")
        n = node.descendants_count()
        if n and not rec:
            raise ShellError(f"'{node.name}' ha {n} discendenti: usa rm -r")
        if not force and self.interactive:
            if ask(f"Eliminare {node.path} ({n + 1} nodi)? s/N").strip().lower() not in ("s", "si", "sì", "y"):
                raise Abort
        if self.cwd is node or node in self.cwd.ancestors():
            self.cwd = node.parent  # type: ignore[assignment]
        node.detach()
        self.commit()
        print(c(f"✓ eliminati {n + 1} nodi", "32"))

    # --- comandi: visualizzazione -------------------------------------------
    def do_show(self, line: str) -> None:
        """show [percorso] — tutti i dettagli del nodo, inclusi i dati anagrafici riservati."""
        pos = shlex.split(line)
        node = self.resolve(pos[0] if pos else None)
        print(label(node))
        meta = [("percorso", node.path), ("id", node.id), ("tipo", node.type),
                ("creato", node.created), ("discendenti", str(node.descendants_count()))]
        for k, v in meta:
            print(f"  {c(f'{k:<24}', '2')}{v}")
        t = TYPES.get(node.type)
        fields = list(t.fields) if t else []
        if fields:
            print(c("  " + "─" * 40, "2"))
        for f in fields:
            v = node.attrs.get(f.key, "")
            tag = c(" (riservato)", "2;33") if f.private else ""
            print(f"  {f.label:<24}{v or c('—', '2')}{tag if v else ''}")
        for k, v in node.attrs.items():
            if k not in {f.key for f in fields}:
                print(f"  {k:<24}{v} " + c("(campo non da schema)", "2"))

    do_cat = do_info = do_show

    def do_tree(self, line: str) -> None:
        """tree [percorso] [-d N] — grafo del sottoalbero (profondità massima N)."""
        tokens = shlex.split(line)
        depth = None
        if "-d" in tokens:
            i = tokens.index("-d")
            try:
                depth = int(tokens[i + 1])
            except (IndexError, ValueError):
                raise ShellError("uso: tree [percorso] [-d N]") from None
            del tokens[i:i + 2]
        node = self.resolve(tokens[0] if tokens else None)
        print("\n".join(render_tree(node, depth)))

    def do_ego(self, line: str) -> None:
        """ego [percorso] [-d N] — ego-graph: padre, nodo, figli fino a N livelli (default 2)
        e occorrenze dello stesso oggetto altrove nel grafo."""
        tokens = shlex.split(line)
        depth = 2
        if "-d" in tokens:
            i = tokens.index("-d")
            depth = int(tokens[i + 1])
            del tokens[i:i + 2]
        print("\n".join(render_ego(self.resolve(tokens[0] if tokens else None), depth)))

    def do_find(self, line: str) -> None:
        """find <testo> [-t tipo] — cerca nei nomi e in tutti i campi (anche riservati)."""
        tokens = shlex.split(line)
        tfilter = None
        if "-t" in tokens:
            i = tokens.index("-t")
            tfilter = resolve_type(tokens[i + 1])[0]
            del tokens[i:i + 2]
        if not tokens:
            raise ShellError("uso: find <testo> [-t tipo]")
        q = " ".join(tokens).lower()
        hits = [n for n in self.root.walk() if n.type != "root"
                and (tfilter is None or n.type == tfilter)
                and (q in n.name.lower() or any(q in v.lower() for v in n.attrs.values()))]
        for n in hits:
            print(f"{label(n)}  {c(n.path, '2')}")
        print(c(f"{len(hits)} risultati", "2"))

    def do_summary(self, line: str) -> None:
        """summary [-d N] — dashboard e grafo completo."""
        tokens = shlex.split(line)
        depth = int(tokens[1]) if len(tokens) == 2 and tokens[0] == "-d" else None
        print("\n".join(summary(self.root, self.path, depth)))

    def do_types(self, line: str) -> None:
        """types — tipi di nodo e relativi campi."""
        for k, t in TYPES.items():
            print(c(f"{t.icon} {k}", f"1;{t.color}") + c(f"  {t.label} — nome: {t.name_hint}", "2"))
            for f in t.fields:
                extra = []
                if f.required:
                    extra.append("obbligatorio")
                if f.choices:
                    extra.append("/".join(f.choices))
                if f.private:
                    extra.append("riservato")
                print(f"    {f.key:<17}{c(', '.join(extra), '2')}")

    # --- comandi: sessione --------------------------------------------------
    def do_save(self, line: str) -> None:
        """save — salva subito (il salvataggio è comunque automatico a ogni modifica)."""
        self.commit()
        print(c(f"✓ salvato in {self.path}", "32"))

    def do_exit(self, line: str) -> bool:
        """exit — esce (anche quit o Ctrl-D)."""
        return True

    do_quit = do_exit

    def do_EOF(self, line: str) -> bool:
        print()
        return True

    def do_help(self, arg: str) -> None:
        if arg:
            fn = getattr(self, f"do_{arg}", None)
            print(fn.__doc__ if fn and fn.__doc__ else f"nessun aiuto per '{arg}'")
            return
        seen = set()
        for name in self.get_names():
            if not name.startswith("do_") or name == "do_EOF":
                continue
            fn = getattr(self, name)
            if fn in seen or not fn.__doc__:
                continue
            seen.add(fn)
            print("  " + fn.__doc__.splitlines()[0])
        print(c("  help <comando> per i dettagli", "2"))

    # --- completamento ------------------------------------------------------
    def _complete_path(self, text: str, line: str, begidx: int, endidx: int) -> list[str]:
        if "/" in text:
            head = text[: text.rfind("/") + 1]
            base = text[len(head):]
        else:
            head, base = "", text
        try:
            node = self.resolve(head or None)
        except ShellError:
            return []
        return [head + ch.name for ch in node.children if ch.name.startswith(base)]

    complete_cd = complete_ls = complete_show = complete_cat = complete_info = _complete_path
    complete_edit = complete_rename = complete_mv = complete_rm = _complete_path
    complete_tree = complete_ego = _complete_path

    def complete_mk(self, text: str, line: str, begidx: int, endidx: int) -> list[str]:
        pos = [t for t in line[:begidx].split()[1:] if t != "-q" and "=" not in t]
        if len(pos) == 1:
            return [k for k in (*TYPES, *NETWORK_KINDS) if k.startswith(text)]
        return []

    complete_add = complete_mkdir = complete_touch = complete_mk


# --------------------------------------------------------------------------- #
def main(argv: list[str] | None = None) -> None:
    global USE_COLOR
    ap = argparse.ArgumentParser(
        description="Inventario dell'infrastruttura come grafo gerarchico (XML).")
    ap.add_argument("--file", "-f", required=True, help="file XML del grafo (creato se assente)")
    ap.add_argument("--summary", "-s", action="store_true", help="dashboard + grafo ed esce")
    ap.add_argument("--depth", "-d", type=int, help="profondità massima del grafo nel summary")
    ap.add_argument("--name", help="nome dell'infrastruttura (solo per un file nuovo)")
    ap.add_argument("--no-color", action="store_true", help="disattiva i colori ANSI")
    args = ap.parse_args(argv)
    if args.no_color:
        USE_COLOR = False

    try:
        root = load(args.file, args.name)
    except (ET.ParseError, ValueError) as e:
        sys.exit(f"errore nella lettura di {args.file}: {e}")

    if args.summary:
        if not os.path.exists(args.file):
            sys.exit(f"{args.file} non esiste")
        print("\n".join(summary(root, args.file, args.depth)))
        return

    try:
        Shell(root, args.file).cmdloop()
    except KeyboardInterrupt:
        print()


if __name__ == "__main__":
    main()
