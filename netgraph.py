#!/usr/bin/env python3
"""
netgraph.py — inventario dell'infrastruttura aziendale come grafo gerarchico,
gestito da una shell in stile filesystem e salvato in XML.

Uso:
  netgraph.py --file grafo.xml                 vista web: stampa il link, Ctrl-C per fermare
  netgraph.py --file grafo.xml --port 9000 --no-browser
  netgraph.py --file grafo.xml --shell         shell del grafo nel terminale
  netgraph.py --file grafo.xml --summary       dashboard + grafo completo
  netgraph.py --file grafo.xml --summary --depth 3 --no-color | less -R
  echo 'mk Roma sede' | netgraph.py --file grafo.xml --shell     comandi da script

In entrambe le modalità il programma resta in primo piano nel terminale:
- senza opzioni parte un server locale su 127.0.0.1 protetto da token e viene
  stampato l'URL completo da aprire nel browser; Ctrl-C lo ferma;
- con --shell si lavora sul grafo dalla riga di comando, con gli stessi comandi del
  terminale web (lettura e scrittura), cronologia e completamento con Tab; 'exit' o
  Ctrl-D esce. Non parte nessun server.

Ogni nodo ha un genitore principale (che ne dà il percorso) e può essere collegato con
'ln' anche sotto altri nodi: resta un solo oggetto con più genitori (es. un IP sotto
l'host e sotto il record DNS, uno switch con due uplink). Nel file sono <link ref="id"/>.

Uno stesso file può essere aperto da un solo netgraph alla volta (lock in
$XDG_RUNTIME_DIR, niente file accanto all'XML): un secondo avvio indica chi lo
tiene aperto ed esce.

La pagina mostra il grafo interattivo, i dettagli dei nodi, la dashboard e un vero
terminale (PTY) sulla macchina che esegue netgraph, con la shell dell'utente che l'ha
avviato: vim, htop, ssh, sudo ecc. funzionano. La sessione sopravvive al ricaricamento
della pagina ed è condivisa tra le schede (solo POSIX; --no-terminal la disattiva).

Nel terminale (bash e zsh, senza toccare i loro rc) il grafo si usa con 'ng':
  ng ls /Rack · ng ego web01 · ng mk … · ng 'cd /Domini && ls'   comandi del grafo
  ng                                    shell del grafo, Ctrl-D torna a bash/zsh
  ssh admin@$(ng get web01 ip)          valori nudi da usare nei comandi ('ng help get')
'ng cd' vale per i comandi successivi dello stesso terminale; clic su un nodo = cd lì,
Ctrl+clic (o Alt+clic, clic centrale) scrive al cursore il valore del nodo (IP, FQDN…).
Tab completa i percorsi del grafo. Da un altro terminale locale, con la vista web aperta:
  alias ng='python3 /percorso/netgraph.py --ng'   (in ~/.bashrc; più grafi: NETGRAPH_FILE=…)
In --shell, '!comando' esegue un comando di sistema. Il server ascolta solo su 127.0.0.1 ed è protetto da token, ma non va
mai esposto in rete.

L'emulatore nel browser è xterm.js: al primo uso netgraph scarica i pacchetti npm
@xterm/xterm 6.0.0 e @xterm/addon-fit 0.11.0 da registry.npmjs.org, ne verifica lo
SHA-256 e li tiene in ~/.cache/netgraph/ (serve internet solo quella volta).

Requisiti: Python >= 3.9, solo libreria standard.
"""
from __future__ import annotations

import argparse
import cmd
import base64
import contextlib
import datetime as dt
import io
import hashlib
import ipaddress
import json
import os
import re
import secrets
import shlex
import shutil
import signal
import struct
import tarfile
import sys
import threading
import time
import traceback
import urllib.request
import uuid
import webbrowser
import xml.etree.ElementTree as ET
from collections import Counter, defaultdict
from dataclasses import dataclass
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from typing import Callable, Iterator
from urllib.parse import parse_qs, urlparse

try:                                   # solo POSIX
    import fcntl
    import pty
    import termios
except ImportError:
    fcntl = pty = termios = None  # type: ignore[assignment]

try:
    import readline
except ImportError:                    # es. Windows senza pyreadline3
    readline = None  # type: ignore[assignment]

FORMAT_VERSION = "2"                   # 2: <link ref="id"/> per i genitori aggiuntivi
DEFAULT_PORT = 8765
HISTORY_FILE = os.path.expanduser("~/.netgraph_history")

# --------------------------------------------------------------------------- #
# Colori / misure testo
# --------------------------------------------------------------------------- #
_ANSI = re.compile(r"\x1b\[[0-9;]*m")
USE_COLOR = sys.stdout.isatty() and "NO_COLOR" not in os.environ
_tls = threading.local()      # override per thread (richieste web: colori sempre, larghezza)


def color_on() -> bool:
    v = getattr(_tls, "color", None)
    return USE_COLOR if v is None else v


def term_cols() -> int:
    return getattr(_tls, "cols", None) or shutil.get_terminal_size((120, 40)).columns


def c(text: str, code: str) -> str:
    return f"\x1b[{code}m{text}\x1b[0m" if color_on() and code else text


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


def v_cap(s: str) -> str:
    if not re.fullmatch(r"\d{5}", s.strip()):
        raise ValueError("CAP: 5 cifre")
    return s.strip()


def v_prov(s: str) -> str:
    if not re.fullmatch(r"[A-Za-z]{2}", s.strip()):
        raise ValueError("provincia: sigla di 2 lettere (es. MI)")
    return s.strip().upper()


# protocolli senza cifratura (segnalati salvo tls=si, es. STARTTLS)
CLEARTEXT = {"ftp", "telnet", "http", "http-alt", "pop3", "imap", "smtp", "ldap", "ldap-gc",
             "snmp", "snmptrap", "tftp", "vnc", "mqtt", "netbios", "nfs", "redis", "memcached",
             "docker", "sip", "rsync", "syslog", "amqp", "elasticsearch"}
# servizi che non dovrebbero essere raggiungibili da internet
SENSITIVE = {"telnet", "ftp", "tftp", "smb", "netbios", "msrpc", "rpcbind", "rdp", "vnc",
             "snmp", "ldap", "ldap-gc", "nfs", "mysql", "postgresql", "mssql", "oracle", "redis",
             "memcached", "mongodb", "elasticsearch", "docker", "winrm", "winrm-https",
             "kubernetes-api", "proxmox", "zabbix-agent", "zabbix-trapper", "prometheus"}

_PORT = re.compile(r"(?:(tcp|udp|sctp)[/:])?(\d{1,5})(?:-(\d{1,5}))?(?:[/:](tcp|udp|sctp))?")


def v_portname(s: str) -> str:
    """Nome canonico 'protocollo:porta' ('/' separa i percorsi, quindi non si può usare):
    '443' → 'tcp:443', '53/udp' o 'udp/53' → 'udp:53', '8000-8010/TCP' → 'tcp:8000-8010'."""
    m = _PORT.fullmatch(s.strip().lower())
    if not m or (m.group(1) and m.group(4)):
        raise ValueError(f"porta non valida: {s} (es. 443, 53/udp, tcp:8000-8010)")
    lo = int(m.group(2))
    hi = int(m.group(3)) if m.group(3) else lo
    if not 1 <= lo <= hi <= 65535:
        raise ValueError(f"porta fuori intervallo 1-65535: {s}")
    proto = m.group(1) or m.group(4) or "tcp"
    return f"{proto}:" + (f"{lo}-{hi}" if hi != lo else str(lo))


def v_url(s: str) -> str:
    s = s.strip()
    if not re.fullmatch(r"https?://[^\s/]+(/\S*)?", s, re.I):
        raise ValueError("URL non valido (http:// o https://)")
    return s


_SOCIAL = re.compile(r"([a-z0-9][a-z0-9.+-]*):@?([^\s/:@]+)")


def v_socialname(s: str) -> str:
    """'LinkedIn:@consorzio-metis' → 'linkedin:consorzio-metis' (piattaforma:account)."""
    s = s.strip()
    plat, sep, rest = s.partition(":")
    m = _SOCIAL.fullmatch(plat.lower() + sep + rest)
    if not m:
        raise ValueError(f"nome non valido: {s} — usa piattaforma:account "
                         "(es. linkedin:consorzio-metis, instagram:@metis)")
    return f"{m.group(1)}:{m.group(2)}"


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
    NodeType("gruppo", "Gruppo (reparto, VLAN, rack…)", "Gruppi", "▣", "37",
             (Field("descrizione", "Descrizione"),), summary=("descrizione",)),
    NodeType("sede", "Sede", "Sedi", "⌂", "37", (
        Field("indirizzo", "Indirizzo"),
        Field("cap", "CAP", validate=v_cap),
        Field("citta", "Città"),
        Field("provincia", "Provincia", validate=v_prov),
        Field("referente", "Referente"),
        Field("telefono", "Telefono"),
        Field("descrizione", "Descrizione"),
    ), name_hint="nome sede (es. Milano)", summary=("citta", "provincia")),
    NodeType("dipendente", "Dipendente", "Dipendenti", "●", "33", (
        Field("nome", "Nome", True, **_P),
        Field("cognome", "Cognome", True, **_P),
        Field("codice_fiscale", "Codice fiscale", validate=v_cf, **_P),
        Field("data_nascita", "Data di nascita", validate=v_date, **_P),
        Field("luogo_nascita", "Luogo di nascita", **_P),
        Field("email", "Email", validate=v_email, **_P),
        Field("telefono", "Telefono", **_P),
        Field("reparto", "Reparto", **_P),
        Field("ruolo", "Ruolo/mansione", **_P),
        Field("commenti", "Commenti", **_P),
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
        Field("organizzazione", "Organizzazione proprietaria"),
    ), name_hint="indirizzo (es. 10.0.10.14 o 10.0.10.14/24)"),
    NodeType("dominio", "Dominio / FQDN", "Domini", "◎", "31", (
        Field("registrar", "Registrar / DNS provider"),
        Field("login", "Pagine di login / aree riservate", choices=("si", "no")),
        Field("login_url", "URL della pagina di login", validate=v_url),
        Field("download", "File scaricabili", choices=("si", "no")),
        Field("download_note", "File scaricabili (URL, tipo, contenuto)"),
        Field("note", "Note"),
    ), name_hint="fqdn (es. corp.metis.it)"),
    NodeType("posta", "Dominio di posta elettronica", "Domini posta", "✉", "36", (
        Field("provider", "Provider di posta"),
        Field("mx", "Record MX (priorità host; separati da ;)"),
        Field("spf", "SPF (record)"),
        Field("dkim", "DKIM (selettori / chiavi)"),
        Field("dmarc", "DMARC policy", choices=("none", "quarantine", "reject")),
        Field("txt", "Altri record TXT"),
        Field("note", "Note"),
    ), name_hint="fqdn (es. metis.it)", summary=("provider", "dmarc")),
    NodeType("porta", "Porta in ascolto (sotto un IP)", "Porte", "⊙", "33", (
        Field("servizio", "Servizio / protocollo applicativo"),
        Field("applicazione", "Applicazione (es. nginx, OpenSSH)"),
        Field("versione", "Versione"),
        Field("esposizione", "Esposizione", choices=("interna", "dmz", "internet")),
        Field("tls", "Cifrato (TLS/STARTTLS)", choices=("si", "no")),
        Field("verificata", "Ultima verifica", validate=v_date),
        Field("note", "Note"),
    ), name_hint="porta[/protocollo] → tcp:443 (es. 443, 53/udp, 8000-8010)"),
    NodeType("social", "Profilo social aziendale", "Social", "✦", "35", (
        Field("url", "URL del profilo", validate=v_url),
        Field("stato", "Stato", choices=("attivo", "dormiente", "dismesso")),
        Field("responsabile", "Responsabile / gestore"),
        Field("email_account", "Email di accesso", validate=v_email),
        Field("mfa", "MFA attiva", choices=("si", "no")),
        Field("recupero", "Recupero account (email/telefono)"),
        Field("verificata", "Ultima verifica", validate=v_date),
        Field("note", "Note"),
    ), name_hint="piattaforma:account (es. linkedin:consorzio-metis) — niente password"),
)}

NETWORK_KINDS = ("router", "switch", "ap")
CONTAINERS = ("root", "gruppo", "sede")
NO_TWINS = (*CONTAINERS, "porta")          # niente "presente anche in" (tcp:443 è ovunque)
HOSTLIKE = ("host", "server", "rete")

# etichette degli archi padre → figlio
EDGES = {
    ("dipendente", "host"): "possiede", ("dipendente", "*"): "assegnato",
    ("host", "ip"): "ip", ("host", "software"): "esegue", ("host", "server"): "ospita",
    ("host", "dominio"): "fqdn", ("host", "*"): "collegato",
    ("server", "ip"): "ascolta", ("server", "software"): "esegue",
    ("server", "dominio"): "vhost", ("server", "*"): "collegato",
    ("rete", "rete"): "uplink", ("rete", "ip"): "mgmt", ("rete", "*"): "link",
    ("dominio", "dominio"): "sub", ("dominio", "ip"): "A", ("dominio", "posta"): "mail",
    ("dominio", "*"): "A",
    ("ip", "dominio"): "PTR", ("ip", "*"): "usato da",
    ("software", "*"): "dipende",
    ("ip", "porta"): "apre", ("host", "porta"): "apre", ("server", "porta"): "apre",
    ("rete", "porta"): "apre",
    ("dipendente", "social"): "gestisce",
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
        self.parent: Node | None = None          # genitore principale: dà il percorso
        self.children: list[Node] = []
        self.links: list[Node] = []              # figli collegati (il loro genitore è altrove)
        self.xparents: list[Node] = []           # genitori aggiuntivi (inverso di links)

    def add(self, child: "Node") -> "Node":
        child.parent = self
        self.children.append(child)
        return child

    def detach(self) -> None:
        if self.parent:
            self.parent.children.remove(self)
            self.parent = None

    def link(self, child: "Node") -> None:
        self.links.append(child)
        child.xparents.append(self)

    def unlink(self, child: "Node") -> None:
        self.links.remove(child)
        child.xparents.remove(self)

    def purge_links(self) -> list["Node"]:
        """Toglie tutti i collegamenti da e verso il sottoalbero (prima di eliminarlo).
        Restituisce i genitori esterni che perdono un collegamento."""
        sub = set(self.walk())
        lost: list[Node] = []
        for n in sub:
            for p in list(n.xparents):
                p.unlink(n)
                if p not in sub:
                    lost.append(p)
            for t in list(n.links):
                n.unlink(t)
        return lost

    def child(self, name: str) -> "Node | None":
        """Figlio diretto o collegato con quel nome (i nomi sono unici tra entrambi)."""
        return next((ch for ch in (*self.children, *self.links) if ch.name == name), None)

    def all_parents(self) -> list["Node"]:
        return ([self.parent] if self.parent else []) + self.xparents

    def all_ancestors(self) -> Iterator["Node"]:
        """Antenati seguendo anche i collegamenti (in ampiezza, senza ripetizioni)."""
        seen: set[int] = {id(self)}
        todo = self.all_parents()
        while todo:
            n = todo.pop(0)
            if id(n) in seen:
                continue
            seen.add(id(n))
            yield n
            todo += n.all_parents()

    def reachable(self) -> Iterator["Node"]:
        """Il nodo e tutto ciò che sta sotto, seguendo anche i collegamenti (senza ripetizioni)."""
        seen: set[int] = set()
        todo = [self]
        while todo:
            n = todo.pop()
            if id(n) in seen:
                continue
            seen.add(id(n))
            yield n
            todo += reversed(n.children + n.links)

    def reaches(self, other: "Node") -> bool:
        """True se 'other' è raggiungibile da qui scendendo per figli e collegamenti."""
        seen: set[int] = set()
        todo = [self]
        while todo:
            n = todo.pop()
            if n is other:
                return True
            if id(n) not in seen:
                seen.add(id(n))
                todo += n.children + n.links
        return False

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
# Concorrenza: shell da terminale e richieste web condividono lo stesso grafo
# --------------------------------------------------------------------------- #
class Busy(Exception):
    pass


class Hub:
    """Serializza l'accesso al grafo e notifica le modifiche alla pagina web."""

    def __init__(self) -> None:
        self._lock = threading.Lock()
        self._owner: int | None = None
        self.cond = threading.Condition()
        self.version = secrets.randbelow(1 << 30)
        self.cseq = 0                       # cambia quando cambia la cwd della sessione "pty"
        self.sessions: dict[str, str] = {}  # sessione (terminale) → cwd nel grafo

    @contextlib.contextmanager
    def hold(self, timeout: float = -1):
        if not self._lock.acquire(timeout=timeout):
            raise Busy
        self._owner = threading.get_ident()
        try:
            yield
        finally:
            self._owner = None
            self._lock.release()

    def bump(self) -> None:
        with self.cond:
            self.version += 1
            self.cond.notify_all()

    def wait(self, seen: str, seen_c: str, timeout: float) -> tuple[int, int]:
        with self.cond:
            self.cond.wait_for(lambda: str(self.version) != seen or str(self.cseq) != seen_c,
                               timeout)
            return self.version, self.cseq

    def get_cwd(self, session: str) -> str:
        with self.cond:
            return self.sessions.get(session, "/")

    def set_cwd(self, session: str, path: str) -> None:
        with self.cond:
            if self.sessions.get(session, "/") == path:
                return
            self.sessions.pop(session, None)
            self.sessions[session] = path
            while len(self.sessions) > 500:          # sessioni di terminali ormai chiusi
                self.sessions.pop(next(iter(self.sessions)))
            if session == "pty":
                self.cseq += 1
                self.cond.notify_all()


HUB = Hub()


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
    ver = r.get("version", "1")
    if not ver.isdigit() or int(ver) > int(FORMAT_VERSION):
        raise ValueError(f"formato {ver} più recente di quello supportato ({FORMAT_VERSION}): "
                         "aggiorna netgraph")
    root = Node(r.get("name", "Infrastruttura"), "root", id_="root", created=r.get("created"))
    pending: list[tuple[Node, str]] = []

    def rec(el: ET.Element, parent: Node) -> None:
        pending.extend((parent, le.get("ref", "")) for le in el.findall("link"))
        for ne in el.findall("node"):
            attrs = {a.get("k"): (a.text or "") for a in ne.findall("attr") if a.get("k")}
            n = parent.add(Node(ne.get("name", "?"), ne.get("type", "gruppo"), attrs,
                                ne.get("id"), ne.get("created")))
            rec(ne, n)

    rec(r, root)
    by_id = {n.id: n for n in root.walk()}
    for parent, ref in pending:                  # i collegamenti si risolvono a grafo completo
        t = by_id.get(ref)
        if t is None or t is parent or t.type == "root" or t.parent is parent \
                or parent in t.xparents or parent.child(t.name):
            print(f"{path}: collegamento non valido ignorato ({parent.path} → id {ref})",
                  file=sys.stderr)
            continue
        parent.link(t)
    return root


def save(root: Node, path: str) -> None:
    r = ET.Element("netgraph", name=root.name, version=FORMAT_VERSION,
                   created=root.created,
                   saved=dt.datetime.now().isoformat(timespec="seconds"))

    def rec(n: Node, el: ET.Element) -> None:
        for t in n.links:
            ET.SubElement(el, "link", ref=t.id, name=t.name)   # name: solo leggibilità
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
    os.replace(tmp, path)                    # scrittura atomica: il file è sempre integro


# --------------------------------------------------------------------------- #
# Rendering: etichette, albero, ego-graph
# --------------------------------------------------------------------------- #
def short_info(n: Node) -> str:
    a = n.attrs
    if n.type == "ip":
        parts = [f"/{a['prefisso']}" if a.get("prefisso") else "",
                 a.get("assegnazione", ""), f"vlan {a['vlan']}" if a.get("vlan") else "",
                 a.get("organizzazione", "")]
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
    if n.type == "social":
        st = a.get("stato", "")
        if st == "dismesso":
            return st
        mfa = {"si": "mfa", "no": "senza mfa"}.get(a.get("mfa", ""), "mfa ?")
        return " · ".join(x for x in (st, mfa, a.get("responsabile", "")) if x)
    if n.type == "porta":
        app = " ".join(x for x in (a.get("applicazione", ""), a.get("versione", "")) if x)
        parts = [a.get("servizio", "?"), f"({app})" if app else "",
                 "tls" if a.get("tls") == "si" else "",
                 f"[{a['esposizione']}]" if a.get("esposizione") else ""]
        return " ".join(x for x in parts if x)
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
        items = [(ch, False) for ch in n.children] + [(t, True) for t in n.links]
        for i, (ch, linked) in enumerate(items):
            last = i == len(items) - 1
            head = prefix + ("└─" if last else "├─") + link(n, ch)
            if linked:                           # foglia: il sottoalbero sta sotto il genitore principale
                out.append(head + c("↪ ", "35") + label(ch) + c(f"  → {ch.path}", "2"))
                continue
            out.append(head + label(ch))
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
    if node.xparents:
        out.append("")
        out.append(c("↪ collegato anche sotto:", "35"))
        out += [f"   {p.path}  " + c(f"({edge_label(p.type, node.type) or '-'})", "2;3")
                for p in node.xparents]

    # stesso oggetto presente altrove nel grafo (es. IP sotto host e sotto dominio)
    if node.type not in NO_TWINS:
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


def nearest(n: Node, types: tuple[str, ...], links: bool = False) -> Node | None:
    """Primo antenato di uno dei tipi dati; con links=True segue anche i genitori aggiuntivi."""
    return next((a for a in (n.all_ancestors() if links else n.ancestors())
                 if a.type in types), None)


def analyze(root: Node) -> dict:
    nodes = [n for n in root.walk() if n.type != "root"]
    by_type = Counter(n.type for n in nodes)

    # proprietari di un IP: l'host/server/apparato più vicino lungo ciascun genitore
    # (un IP collegato sotto due host diversi è un conflitto come due nodi omonimi)
    ip_owners: dict[str, dict[str, Node]] = defaultdict(dict)
    for n in nodes:
        if n.type == "ip":
            for p in n.all_parents():
                if o := (p if p.type in HOSTLIKE else nearest(p, HOSTLIKE)):
                    ip_owners[n.name][o.id] = o
    conflicts = {ip: list(o.values()) for ip, o in ip_owners.items() if len(o) > 1}

    sw: dict[str, list[str]] = defaultdict(list)
    for n in nodes:
        if n.type == "software":
            sw[n.name].append(n.attrs.get("versione", "?"))

    return {
        "nodes": nodes,
        "by_type": by_type,
        "net": Counter(n.attrs.get("tipo", "?") for n in nodes if n.type == "rete"),
        "services": Counter(n.attrs.get("servizio", "?") for n in nodes if n.type == "server"),
        "software": sw,
        "conflicts": conflicts,
        "host_no_ip": [n for n in nodes if n.type in ("host", "server")
                       and not any(x.type == "ip" for d in n.walk() for x in (d, *d.links))],
        "host_unassigned": [n for n in nodes if n.type == "host"
                            and not nearest(n, ("dipendente",), links=True)],
        "emp_no_asset": [n for n in nodes if n.type == "dipendente"
                         and not n.children and not n.links],
        "sw_multi": [k for k, v in sw.items() if len(set(v)) > 1],
        "mail_weak": [n for n in nodes if n.type == "posta"
                      and n.attrs.get("dmarc") not in ("quarantine", "reject")],
        "ports": Counter(n.attrs.get("servizio") or "?" for n in nodes if n.type == "porta"),
        "ports_ext": Counter(n.attrs.get("servizio") or "?" for n in nodes
                             if n.type == "porta" and n.attrs.get("esposizione") == "internet"),
        "port_exposed": [n for n in nodes if n.type == "porta"
                         and n.attrs.get("esposizione") == "internet"
                         and n.attrs.get("servizio") in SENSITIVE],
        "social_nomfa": [n for n in nodes if n.type == "social"
                         and n.attrs.get("stato") != "dismesso" and n.attrs.get("mfa") != "si"],
        "social_noowner": [n for n in nodes if n.type == "social"
                           and n.attrs.get("stato") != "dismesso"
                           and not n.attrs.get("responsabile")
                           and not nearest(n, ("dipendente",), links=True)],
        "port_clear": [n for n in nodes if n.type == "porta"
                       and n.attrs.get("servizio") in CLEARTEXT and n.attrs.get("tls") != "si"],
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
        chk("Host/server senza IP", len(st["host_no_ip"])),
        chk("Host non assegnati", len(st["host_unassigned"])),
        chk("Dipendenti senza asset", len(st["emp_no_asset"])),
        chk("Software multi-versione", len(st["sw_multi"])),
        chk("Sensibili su internet", len(st["port_exposed"]), True),
        chk("Protocolli in chiaro", len(st["port_clear"])),
        chk("Posta senza DMARC attivo", len(st["mail_weak"])),
        chk("Social senza MFA", len(st["social_nomfa"]), True),
        chk("Social senza responsabile", len(st["social_noowner"])),
    ]
    porte = [f"{name[:16]:<16}{n:>4}" + (c(f"  {st['ports_ext'][name]} ext", "33")
                                          if st["ports_ext"].get(name) else "")
             for name, n in st["ports"].most_common(6)]
    return [("Asset", asset), ("Rete", rete), ("Servizi", servizi),
            ("Software", software), ("Porte", porte), ("Controlli", controlli)]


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
    width = term_cols()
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
    elif type_key in ("dominio", "posta"):
        name = v_fqdn(name)
    elif type_key == "porta":
        name = v_portname(name)
    elif type_key == "social":
        name = v_socialname(name)
    if not name or name in (".", "..") or "/" in name:
        raise ShellError(f"nome non valido: '{name}'")
    return name


def split_chain(line: str) -> list[tuple[str, str]]:
    """Divide una riga in comandi separati da ;, && e || fuori dalle virgolette.
    Restituisce [(operatore_precedente, comando)], col primo operatore vuoto.
    Stesse regole di splitChain() nella pagina: tenerle allineate."""
    out: list[tuple[str, str]] = []
    cur: list[str] = []
    op, q, i = "", None, 0
    while i < len(line):
        ch = line[i]
        if q:
            cur.append(ch)
            if ch == q:
                q = None
            elif ch == "\\" and q == '"' and i + 1 < len(line):
                i += 1
                cur.append(line[i])
        elif ch in "'\"":
            q = ch
            cur.append(ch)
        elif ch == "\\" and i + 1 < len(line):
            cur.append(line[i:i + 2])
            i += 1
        elif ch == ";" or line.startswith(("&&", "||"), i):
            out.append((op, "".join(cur)))
            op = ";" if ch == ";" else line[i:i + 2]
            cur = []
            i += len(op) - 1
        else:
            cur.append(ch)
        i += 1
    out.append((op, "".join(cur)))
    return out


def split_args(tokens: list[str]) -> tuple[list[str], dict[str, str]]:
    pos, kv = [], {}
    for t in tokens:
        if "=" in t and not t.startswith("="):
            k, v = t.split("=", 1)
            kv[k.strip()] = v
        else:
            pos.append(t)
    return pos, kv


HELP_GROUPS = (
    ("Navigazione", ("ls", "cd", "pwd", "tree", "ego", "find")),
    ("Consultazione", ("show", "get", "types", "summary")),
    ("Modifica", ("mk", "porte", "edit", "rename", "mv", "ln", "unlink", "chtype", "rm", "save")),
)


class Shell(cmd.Cmd):
    """Shell sul grafo usata dal terminale della pagina web: esegue un comando per
    richiesta e scrive l'output su `stdout`."""

    def __init__(self, root: Node, path: str,
                 stdout: io.TextIOBase | None = None, start_path: str | None = None,
                 stderr: io.TextIOBase | None = None):
        super().__init__(stdout=stdout)
        self.errout = stderr or sys.stderr     # errori a parte: $(ng get …) riceve solo i valori
        self.root, self.path, self.cwd = root, path, root
        self.start_path = start_path
        self.want_exit = False      # solo shell da terminale: exit / Ctrl-D

    def out(self, *parts: object, end: str = "\n") -> None:
        print(*parts, file=self.stdout, end=end)

    def err(self, msg: str) -> None:
        print(msg, file=self.errout)

    # --- infrastruttura cmd ------------------------------------------------
    def onecmd(self, line: str) -> bool:
        """Esegue una riga, anche con più comandi concatenati (;  &&  ||) come in bash.
        Tutta la riga gira con il grafo bloccato, senza modifiche altrui nel mezzo."""
        self.ok = False
        try:
            with HUB.hold(timeout=5):
                if self.start_path is not None:
                    try:
                        self.cwd = self.resolve(self.start_path)
                    except ShellError:
                        self.cwd = self.root
                    self.start_path = None
                if self.cwd.root() is not self.root:   # eliminato nel frattempo
                    self.cwd = self.root
                ok = True
                for op, part in split_chain(line):
                    if (op == "&&" and not ok) or (op == "||" and ok):
                        continue                      # saltato: lo stato resta quello di prima
                    ok = self._run1(part)
                self.ok = ok
        except Busy:
            self.err(c("il grafo è occupato, riprova", "33"))
        return self.want_exit

    def _run1(self, line: str) -> bool:
        """Esegue un singolo comando; True se è andato a buon fine."""
        if not line.strip():
            return True
        try:
            if super().onecmd(line):
                self.want_exit = True
            return True
        except (ShellError, ValueError) as e:
            self.err(c(f"errore: {e}", "31"))
        except Exception as e:                      # bug: non far cadere la richiesta
            traceback.print_exc()                   # a video, nel terminale di netgraph
            self.err(c(f"errore interno: {e!r}", "31"))
        return False

    def emptyline(self) -> bool:
        return False

    def default(self, line: str) -> None:
        raise ShellError(f"comando sconosciuto: {line.split()[0]} — 'help' per l'elenco")

    # --- helper -------------------------------------------------------------
    def locate(self, p: str | None) -> tuple[Node, Node | None]:
        """Risolve un percorso. Restituisce (nodo, genitore) dove genitore è il nodo da cui
        si è arrivati tramite un collegamento nell'ultimo passo, altrimenti None.
        I collegamenti si attraversano come directory; '..' torna sempre al genitore
        principale (come 'cd -P' sui symlink)."""
        if not p:
            return self.cwd, None
        node = self.root if p.startswith("/") else self.cwd
        via: Node | None = None
        for part in p.split("/"):
            if part in ("", "."):
                continue
            if part == "..":
                node, via = node.parent or node, None
                continue
            nxt = node.child(part)
            if nxt is None:
                raise ShellError(f"nodo non trovato: {p}")
            via = node if nxt.parent is not node else None
            node = nxt
        return node, via

    def resolve(self, p: str | None) -> Node:
        return self.locate(p)[0]

    def check_name_free(self, node: Node, name: str) -> None:
        """Il nome deve restare unico sotto ogni genitore (principale e collegati)."""
        for p in node.all_parents():
            if p.child(name) not in (None, node):
                raise ShellError(f"esiste già '{name}' in {p.path}")

    def commit(self) -> None:
        save(self.root, self.path)
        HUB.bump()

    def fill(self, t: NodeType, kv: dict[str, str],
             current: dict[str, str] | None) -> dict[str, str]:
        known = {f.key for f in t.fields}
        attrs = dict(current or {})
        # 'campo=' vuoto su un campo fuori schema già presente lo elimina
        for k in [k for k in kv if k not in known and not kv[k].strip() and k in attrs]:
            del attrs[k], kv[k]
        if unknown := set(kv) - known:
            raise ShellError(f"campi non previsti per '{t.key}': {', '.join(sorted(unknown))}"
                             f" (validi: {', '.join(f.key for f in t.fields)})")
        for f in t.fields:
            if f.key in kv:
                try:
                    attrs[f.key] = f.check(kv[f.key])
                except ValueError as e:
                    raise ShellError(str(e)) from None
        missing = [f.key for f in t.fields if f.required and not attrs.get(f.key)]
        if missing:
            raise ShellError(f"campi obbligatori mancanti: {', '.join(missing)} "
                             f"(es. {missing[0]}=…)")
        return {k: v for k, v in attrs.items() if v}

    # --- comandi: navigazione -----------------------------------------------
    def do_ls(self, line: str) -> None:
        """ls [-l] [percorso] — elenca i figli del nodo."""
        pos = shlex.split(line)
        long = "-l" in pos
        pos = [p for p in pos if p != "-l"]
        node = self.resolve(pos[0] if pos else None)
        if not node.children and not node.links:
            self.out(c("(nessun figlio)", "2"))
            return
        for ch in (*node.children, *node.links):
            n = ch.descendants_count()
            extra = c(f"  [{n}]", "2") if n else ""
            linked = ch.parent is not node
            mark = c("↪ ", "35") if linked else ""
            where = c(f"  → {ch.path}", "2") if linked else ""
            if long:
                e = edge_label(node.type, ch.type) or "-"
                self.out(f"{c(ch.id, '2')} {c(f'{e:<10}', '2;3')} {mark}{label(ch)}{extra}"
                         f"  {c(ch.created, '2')}{where}")
            else:
                self.out(mark + label(ch) + extra + where)

    def do_cd(self, line: str) -> None:
        """cd [percorso] — seleziona un nodo (senza argomenti: radice). Supporta .. e /."""
        pos = shlex.split(line)
        self.cwd = self.resolve(pos[0]) if pos else self.root

    def do_pwd(self, line: str) -> None:
        """pwd — percorso del nodo selezionato."""
        self.out(self.cwd.path)

    # --- comandi: creazione / modifica --------------------------------------
    def do_mk(self, line: str) -> None:
        """mk <nome> <tipo> [campo=valore ...] — crea un figlio del nodo selezionato.
        Tipi: sede gruppo dipendente host server software rete ip dominio posta porta social
        (scorciatoie: router, switch, ap). 'types' elenca i campi di ogni tipo.
        Es.: mk Milano sede indirizzo="Via Roma 1" cap=20121 citta=Milano provincia=MI
             mk m.rossi dipendente nome=Mario cognome=Rossi
             mk SW-CORE-01 switch modello=C9300
             mk 10.0.10.14/24 ip assegnazione=statico
             mk web01 server servizio=nginx porta=443
             mk linkedin:consorzio-metis social mfa=si responsabile="M. Rossi" """
        pos, kv = split_args(shlex.split(line))
        if len(pos) < 2:
            raise ShellError(f"uso: mk <nome> <tipo> [campo=valore …] — "
                             f"tipi: {', '.join(TYPES)}, {', '.join(NETWORK_KINDS)}")
        type_key, preset = resolve_type(pos[1])
        for k, v in preset.items():
            kv.setdefault(k, v)
        t = TYPES[type_key]
        name = normalize_name(type_key, pos[0], kv)
        parent = self.cwd
        if parent.child(name):
            raise ShellError(f"esiste già '{name}' in {parent.path}")
        attrs = self.fill(t, kv, None)
        node = parent.add(Node(name, type_key, attrs))
        self.commit()
        self.out(c("✓ creato ", "32") + label(node) + c(f"  in {parent.path}", "2"))

    do_add = do_mkdir = do_touch = do_mk

    def do_porte(self, line: str) -> None:
        """porte [percorso] <porta> [<porta> ...] [campo=valore ...] — documenta più porte in una volta.
        Il percorso (di solito un IP) si può omettere: vale il nodo selezionato.
        Porta: 443 (tcp), 53/udp, udp/53, 8000-8010; il nodo si chiama tcp:443, udp:53 …
        I campi indicati (servizio=, esposizione= …) valgono per tutte; le porte già presenti
        sono saltate.
        Es.: porte 10.0.10.14 22 servizio=ssh esposizione=interna verificata=2026-12-11
             porte . 53 53/udp servizio=dns
             porte /DMZ/web01/203.0.113.10 443 tls=si applicazione=nginx esposizione=internet"""
        pos, kv = split_args(shlex.split(line))
        parent = self.cwd
        if pos and not _PORT.fullmatch(pos[0].lower()):
            parent = self.resolve(pos.pop(0))
        if not pos:
            raise ShellError("uso: porte [percorso] <porta> [<porta> …] [campo=valore …]")
        t = TYPES["porta"]
        new: list[Node] = []
        skipped: list[str] = []
        for p in pos:                       # prima valida tutto, poi aggiunge: tutto o niente
            kvp = dict(kv)
            name = normalize_name("porta", p, kvp)
            if parent.child(name) or any(n.name == name for n in new):
                skipped.append(name)
                continue
            new.append(Node(name, "porta", self.fill(t, kvp, None)))
        for n in new:
            parent.add(n)
        if new:
            self.commit()
        for n in new:
            self.out(c("✓ ", "32") + label(n))
        if skipped:
            self.out(c(f"già presenti, saltate: {', '.join(skipped)}", "33"))
        self.out(c(f"{len(new)} porte aggiunte in {parent.path}", "2"))
        if parent.type not in ("ip", "host", "server", "rete"):
            self.out(c(f"nota: '{parent.name}' è di tipo {parent.type}; di solito le porte "
                       "stanno sotto un ip", "33"))

    def do_edit(self, line: str) -> None:
        """edit [percorso] campo=valore ... — modifica i campi di un nodo ('campo=' lo svuota).
        Senza percorso agisce sul nodo selezionato. 'types' elenca i campi di ogni tipo.
        Es.: edit web01 versione=1.27
             edit /Domini/metis.it login=si registrar=Aruba
             edit . descrizione="Sede principale" """
        pos, kv = split_args(shlex.split(line))
        node = self.resolve(pos[0] if pos else None)
        if node.type == "root":
            raise ShellError("la radice non ha campi (usa 'rename / <nome>')")
        t = TYPES.get(node.type)
        if not t:
            raise ShellError(f"tipo '{node.type}' non gestito")
        if not kv:
            raise ShellError(f"uso: edit [percorso] campo=valore … — campi di '{t.key}': "
                             f"{', '.join(f.key for f in t.fields)}")
        node.attrs = self.fill(t, kv, node.attrs)
        self.commit()
        self.out(c("✓ aggiornato ", "32") + label(node))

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
            self.check_name_free(node, new)
            node.name = new
            if "prefisso" in kv:
                node.attrs["prefisso"] = TYPES["ip"].fields[0].check(kv["prefisso"])
        self.commit()
        self.out(c("✓ rinominato ", "32") + node.path)

    def do_mv(self, line: str) -> None:
        """mv <percorso> <nuovo_padre> — sposta un nodo (con tutto il sottoalbero) sotto un altro.
        Il secondo argomento è il padre di destinazione, non un nuovo nome (per quello: rename).
        Se la destinazione era già collegata al nodo, diventa il suo genitore principale
        (il vecchio genitore principale non resta collegato: usa ln per tenerlo).
        Es.: mv /Domini/metis.it /Sede-Milano/web01
             mv web01/www.metis.it ../Domini"""
        pos = shlex.split(line)
        if len(pos) != 2:
            raise ShellError("uso: mv <percorso> <nuovo_padre>")
        src, dst = self.resolve(pos[0]), self.resolve(pos[1])
        if src.type == "root":
            raise ShellError("impossibile spostare la radice")
        if src.reaches(dst):
            raise ShellError("destinazione interna al nodo da spostare (o raggiungibile da "
                             "esso tramite collegamenti): si creerebbe un ciclo")
        if dst.child(src.name) not in (None, src):
            raise ShellError(f"esiste già '{src.name}' in {dst.path}")
        if src.parent is dst:
            raise ShellError(f"'{src.name}' è già sotto {dst.path}")
        promoted = src in dst.links
        if promoted:
            dst.unlink(src)
        src.detach()
        dst.add(src)
        self.commit()
        self.out(c("✓ spostato ", "32") + src.path
                 + (c("  (era collegato: ora è il genitore principale)", "2") if promoted else ""))

    def do_ln(self, line: str) -> None:
        """ln <percorso> [genitore] — collega un nodo esistente anche sotto un altro genitore.
        Il nodo resta uno solo (stessi campi, stesso sottoalbero), raggiungibile da tutti i
        suoi genitori; il percorso mostrato resta quello del genitore principale.
        Senza genitore vale il nodo selezionato. Tolto con unlink (o rm sul collegamento).
        Es.: ln /Sede-Milano/web01/10.0.10.14 /Domini/www.metis.it    (record A)
             ln /Rack-A/SW-ACC-02 /Rack-A/SW-CORE-02                    (uplink ridondato)
             cd /Persone/m.rossi ; ln /Sede-Milano/pc-042               (host condiviso)"""
        pos = shlex.split(line)
        if len(pos) not in (1, 2):
            raise ShellError("uso: ln <percorso> [genitore]")
        node = self.resolve(pos[0])
        parent = self.resolve(pos[1]) if len(pos) == 2 else self.cwd
        if node.type == "root":
            raise ShellError("la radice non può avere genitori")
        if node.parent is parent or node in parent.links:
            raise ShellError(f"'{node.name}' è già sotto {parent.path}")
        if node.reaches(parent):
            raise ShellError(f"{parent.path} è dentro (o raggiungibile da) '{node.name}': "
                             "si creerebbe un ciclo")
        if parent.child(node.name):
            raise ShellError(f"esiste già '{node.name}' in {parent.path}")
        parent.link(node)
        self.commit()
        e = edge_label(parent.type, node.type)
        self.out(c("✓ collegato ", "32") + label(node) + c(f"  sotto {parent.path}"
                 + (f" ({e})" if e else ""), "2"))
        if parent.type in ("porta",) or node.type in CONTAINERS:
            self.out(c(f"nota: collegare un {node.type} sotto un {parent.type} è insolito", "33"))

    def do_unlink(self, line: str) -> None:
        """unlink <genitore>/<nome> — toglie un collegamento creato con ln; il nodo resta.
        Il percorso deve passare per il collegamento, es. unlink /Domini/www.metis.it/10.0.10.14"""
        pos = shlex.split(line)
        if len(pos) != 1:
            raise ShellError("uso: unlink <genitore>/<nome>")
        node, via = self.locate(pos[0])
        if via is None:
            raise ShellError(f"{pos[0]} non è un collegamento ma il percorso principale "
                             f"di '{node.name}' (per eliminarlo: rm)")
        self._unlink(via, node)

    def _unlink(self, parent: Node, node: Node) -> None:
        parent.unlink(node)                      # il nodo esiste ancora: cwd resta valida
        self.commit()
        self.out(c("✓ collegamento rimosso ", "32") + c(f"{parent.path} ↛ ", "2") + node.path)

    def do_chtype(self, line: str) -> None:
        """chtype <percorso> <tipo> [campo=valore ...] — cambia il tipo di un nodo (es. gruppo → sede).
        Figli, id e data di creazione restano invariati; i campi che il nuovo tipo non prevede
        restano come 'fuori schema' (visibili con show, eliminabili con edit campo=).
        Es.: chtype /Sede-Milano sede citta=Milano provincia=MI"""
        pos, kv = split_args(shlex.split(line))
        if len(pos) != 2:
            raise ShellError("uso: chtype <percorso> <tipo> [campo=valore …]")
        node = self.resolve(pos[0])
        if node.type == "root":
            raise ShellError("la radice non ha tipo")
        type_key, preset = resolve_type(pos[1])
        for k, v in preset.items():
            kv.setdefault(k, v)
        if type_key == node.type and not kv:
            raise ShellError(f"'{node.name}' è già di tipo {type_key}")
        name = normalize_name(type_key, node.name, kv)
        self.check_name_free(node, name)
        t = TYPES[type_key]
        known = {f.key for f in t.fields}
        attrs = self.fill(t, kv, node.attrs)
        old = node.type
        node.type, node.name, node.attrs = type_key, name, attrs
        self.commit()
        self.out(c(f"✓ {old} → {type_key} ", "32") + label(node))
        extra = sorted(set(attrs) - known)
        if extra:
            self.out(c(f"  campi fuori schema mantenuti: {', '.join(extra)}", "2"))

    def do_rm(self, line: str) -> None:
        """rm [-r] <percorso> — elimina un nodo; -r per nodi con figli (la pagina chiede conferma).
        Sul percorso principale elimina il nodo ovunque (anche dai genitori collegati);
        su un percorso che passa per un collegamento toglie solo il collegamento (= unlink)."""
        tokens = shlex.split(line)
        rec = "-r" in tokens or "-rf" in tokens
        pos = [t for t in tokens if t not in ("-r", "-f", "-rf")]
        if len(pos) != 1:
            raise ShellError("uso: rm [-r] [-f] <percorso>")
        node, via = self.locate(pos[0])
        if via is not None:
            self._unlink(via, node)
            return
        if node.type == "root":
            raise ShellError("impossibile eliminare la radice")
        n = node.descendants_count()
        if n and not rec:
            raise ShellError(f"'{node.name}' ha {n} discendenti: usa rm -r")
        if self.cwd is node or node in self.cwd.ancestors():
            self.cwd = node.parent  # type: ignore[assignment]
        lost = node.purge_links()
        node.detach()
        self.commit()
        self.out(c(f"✓ eliminati {n + 1} nodi", "32"))
        if lost:
            self.out(c("  rimossi anche i collegamenti da: "
                       + ", ".join(dict.fromkeys(p.path for p in lost)), "2"))

    # --- comandi: visualizzazione -------------------------------------------
    def do_show(self, line: str) -> None:
        """show [percorso] — campi del nodo (anche vuoti e riservati) e metadati. Alias: cat, info."""
        pos = shlex.split(line)
        node = self.resolve(pos[0] if pos else None)
        self.out(label(node))
        meta = [("percorso", node.path), ("id", node.id), ("tipo", node.type),
                ("creato", node.created), ("discendenti", str(node.descendants_count()))]
        meta += [("collegato sotto", p.path) for p in node.xparents]
        if node.links:
            meta.append(("collegati qui", ", ".join(t.path for t in node.links)))
        t = TYPES.get(node.type)
        fields = list(t.fields) if t else []
        w = max([24] + [len(f.label) + 2 for f in fields] + [len(k) + 2 for k in node.attrs])
        for k, v in meta:
            self.out(f"  {c(f'{k:<{w}}', '2')}{v}")
        if fields:
            self.out(c("  " + "─" * 40, "2"))
        for f in fields:
            v = node.attrs.get(f.key, "")
            tag = c(" (riservato)", "2;33") if f.private else ""
            self.out(f"  {f.label:<{w}}{v or c('—', '2')}{tag if v else ''}")
        for k, v in node.attrs.items():
            if k not in {f.key for f in fields}:
                self.out(f"  {k:<{w}}{v} " + c("(campo non da schema)", "2"))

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
        self.out("\n".join(render_tree(node, depth)))

    def do_ego(self, line: str) -> None:
        """ego [percorso] [-d N] — ego-graph: padre, nodo, figli fino a N livelli (default 2)
        e occorrenze dello stesso oggetto altrove nel grafo."""
        tokens = shlex.split(line)
        depth = 2
        if "-d" in tokens:
            i = tokens.index("-d")
            try:
                depth = int(tokens[i + 1])
            except (IndexError, ValueError):
                raise ShellError("uso: ego [percorso] [-d N]") from None
            del tokens[i:i + 2]
        self.out("\n".join(render_ego(self.resolve(tokens[0] if tokens else None), depth)))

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
            self.out(f"{label(n)}  {c(n.path, '2')}")
        self.out(c(f"{len(hits)} risultati", "2"))

    def do_get(self, line: str) -> None:
        """get <nodo> [campo ...] — valori nudi, uno per riga, da usare nella shell.
        <nodo>: percorso, oppure nome univoco in tutto il grafo (es. web01).
        Campi: quelli del tipo ('types'), name, path, id, type e, cercando nel sottoalbero
        compresi i collegamenti: ip, domini, porte (tcp:443 …), nmap (formato -p: 22,443,U:53).
        Senza campi: il nome.
        Es.: ssh $(ng get web01 ip | head -1)
             nmap -p $(ng get web01 nmap) $(ng get web01 ip)
             ng get /Domini/metis.it registrar login_url"""
        pos = shlex.split(line)
        if not pos:
            raise ShellError("uso: get <nodo> [campo …]")
        try:
            node = self.resolve(pos[0])
        except ShellError:
            hits = [n for n in self.root.walk() if n.name == pos[0] and n.type != "root"]
            if len(hits) != 1:
                raise ShellError(f"nodo non trovato: {pos[0]}" if not hits else
                                 f"'{pos[0]}' è ambiguo: " + ", ".join(n.path for n in hits)) from None
            node = hits[0]
        t = TYPES.get(node.type)
        schema = {f.key for f in t.fields} if t else set()

        def under(kind: str) -> list[str]:
            return list(dict.fromkeys(n.name for n in node.reachable() if n.type == kind))

        out: list[str] = []
        for f in pos[1:] or ["name"]:
            if f in schema or f in node.attrs:          # i campi del tipo hanno la precedenza
                if not node.attrs.get(f):
                    raise ShellError(f"{node.path}: campo '{f}' vuoto")
                out.append(node.attrs[f])
            elif f in ("name", "path", "id", "type"):
                out.append({"name": node.name, "path": node.path, "id": node.id,
                            "type": node.type}[f])
            elif f in ("ip", "domini", "porte", "nmap"):
                vals = under({"ip": "ip", "domini": "dominio"}.get(f, "porta"))
                if not vals:
                    raise ShellError(f"{node.path}: nessun {f} nel sottoalbero")
                if f == "nmap":
                    by: dict[str, list[str]] = defaultdict(list)
                    for v in vals:
                        proto, _, num = v.partition(":")
                        by[proto].append(num)
                    if set(by) == {"tcp"}:
                        out.append(",".join(by["tcp"]))
                    else:
                        out.append(",".join(f"{p[0].upper()}:{','.join(by[p])}"
                                            for p in ("tcp", "udp", "sctp") if p in by))
                else:
                    out += vals
            else:
                raise ShellError(f"campo sconosciuto '{f}' (campi di {node.type}: "
                                 f"{', '.join(sorted(schema)) or '-'}; "
                                 "oppure name path id type ip domini porte nmap)")
        self.out("\n".join(out))

    def do_summary(self, line: str) -> None:
        """summary [-d N] — dashboard e grafo completo."""
        tokens = shlex.split(line)
        depth = int(tokens[1]) if len(tokens) == 2 and tokens[0] == "-d" else None
        self.out("\n".join(summary(self.root, self.path, depth)))

    def do_types(self, line: str) -> None:
        """types — tipi di nodo e relativi campi."""
        for k, t in TYPES.items():
            self.out(c(f"{t.icon} {k}", f"1;{t.color}")
                     + c(f"  {t.label} — nome: {t.name_hint}", "2"))
            for f in t.fields:
                extra = []
                if f.required:
                    extra.append("obbligatorio")
                if f.choices:
                    extra.append("/".join(f.choices))
                if f.private:
                    extra.append("riservato")
                self.out(f"    {f.key:<17}{c(', '.join(extra), '2')}")

    # --- comandi: sessione --------------------------------------------------
    def do_clear(self, line: str) -> None:
        """clear — pulisce il terminale (anche cls, Ctrl+L)."""
        self.out("\x1bc", end="")

    do_cls = do_clear

    def do_save(self, line: str) -> None:
        """save — salva subito (il salvataggio è comunque automatico a ogni modifica)."""
        self.commit()
        self.out(c(f"✓ salvato in {self.path}", "32"))

    def do_help(self, arg: str) -> None:
        if arg:
            fn = getattr(self, f"do_{arg}", None)
            self.out(fn.__doc__ if fn and fn.__doc__ else f"nessun aiuto per '{arg}'")
            return
        for title, names in HELP_GROUPS:
            self.out(c(title, "1"))
            for name in names:
                self.out("  " + getattr(self, f"do_{name}").__doc__.splitlines()[0])
        self.out(c("Concatenazione: a ; b  (sempre)  ·  a && b  (se a riesce)  ·  a || b  (se a fallisce)",
                   "2"))
        self.out(c("help <comando> per dettagli ed esempi · clear pulisce il terminale"
                   + (" · exit o Ctrl-D esce" if hasattr(self, "do_exit") else ""), "2"))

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
        return [head + ch.name for ch in (*node.children, *node.links) if ch.name.startswith(base)]

    complete_cd = complete_ls = complete_show = complete_cat = complete_info = _complete_path
    complete_edit = complete_rename = complete_mv = complete_rm = _complete_path
    complete_ln = complete_unlink = complete_get = _complete_path
    complete_tree = complete_ego = complete_porte = _complete_path

    def complete_chtype(self, text: str, line: str, begidx: int, endidx: int) -> list[str]:
        pos = [t for t in line[:begidx].split()[1:] if "=" not in t]
        if len(pos) == 1:
            return [k for k in (*TYPES, *NETWORK_KINDS) if k.startswith(text)]
        return self._complete_path(text, line, begidx, endidx) if not pos else []

    def complete_mk(self, text: str, line: str, begidx: int, endidx: int) -> list[str]:
        pos = [t for t in line[:begidx].split()[1:] if t != "-q" and "=" not in t]
        if len(pos) == 1:
            return [k for k in (*TYPES, *NETWORK_KINDS) if k.startswith(text)]
        return []

    complete_add = complete_mkdir = complete_touch = complete_mk


class CliShell(Shell):
    """Shell del grafo nel terminale (--shell). Con input da pipe esegue i comandi
    senza prompt né intro, così si può usare da script."""

    def __init__(self, root: Node, path: str):
        super().__init__(root, path)
        self.interactive = sys.stdin.isatty()
        self.use_rawinput = self.interactive
        new = "nuovo file" if not os.path.exists(path) else f"{root.descendants_count()} nodi"
        self.intro = (c(f"netgraph — {path} ({new})", "1") + "\n"
                      + c("'help' per i comandi · Tab completa · exit o Ctrl-D esce", "2")
                      ) if self.interactive else None

    @property
    def prompt(self) -> str:  # type: ignore[override]
        if not self.interactive:
            return ""
        p = f"{self.root.name}:{self.cwd.path}"
        if color_on() and readline:
            return f"\001\x1b[1;34m\002{p}\001\x1b[0m\002$ "
        return f"{p}$ "

    def preloop(self) -> None:
        if readline and self.interactive:
            readline.set_completer_delims(" \t\n;&|")
            with contextlib.suppress(OSError):
                readline.read_history_file(HISTORY_FILE)

    def postloop(self) -> None:
        if readline and self.interactive:
            with contextlib.suppress(OSError):
                readline.set_history_length(2000)
                readline.write_history_file(HISTORY_FILE)

    def do_exit(self, line: str) -> bool:
        """exit — esce dalla shell (anche quit o Ctrl-D)."""
        return True

    def do_shell(self, line: str) -> None:
        """!comando — esegue un comando di sistema senza uscire (es. !ping 10.0.10.14)."""
        import subprocess
        subprocess.call(line, shell=True)

    do_quit = do_exit

    def do_EOF(self, line: str) -> bool:
        if self.interactive:
            self.out()
        return True


# --------------------------------------------------------------------------- #
# Vista web: serializzazione
# --------------------------------------------------------------------------- #
def node_json(n: Node, parent: Node | None = None) -> dict:
    t = TYPES.get(n.type)
    fields = []
    known = set()
    if t:
        for f in t.fields:
            known.add(f.key)
            if n.attrs.get(f.key):
                fields.append({"k": f.key, "l": f.label, "v": n.attrs[f.key], "p": f.private})
    for k, v in n.attrs.items():
        if k not in known and v:
            fields.append({"k": k, "l": k, "v": v, "p": False, "x": True})
    return {
        "id": n.id, "name": n.name, "type": n.type, "path": n.path,
        "info": short_info(n) if n.type != "root" else "",
        "edge": edge_label(parent.type, n.type) if parent else "",
        "created": n.created, "fields": fields,
        "links": [{"id": t.id, "edge": edge_label(n.type, t.type)} for t in n.links],
        "children": [node_json(ch, n) for ch in n.children],
    }


def stats_json(root: Node) -> dict:
    st = analyze(root)
    ids = lambda lst: [n.id for n in lst]  # noqa: E731
    checks = [
        ("IP in conflitto", True, len(st["conflicts"]),
         [n.id for n in st["nodes"] if n.type == "ip" and n.name in st["conflicts"]]),
        ("Host/server senza IP", False, len(st["host_no_ip"]), ids(st["host_no_ip"])),
        ("Host non assegnati", False, len(st["host_unassigned"]), ids(st["host_unassigned"])),
        ("Dipendenti senza asset", False, len(st["emp_no_asset"]), ids(st["emp_no_asset"])),
        ("Software multi-versione", False, len(st["sw_multi"]),
         [n.id for n in st["nodes"] if n.type == "software" and n.name in st["sw_multi"]]),
        ("Sensibili su internet", True, len(st["port_exposed"]), ids(st["port_exposed"])),
        ("Protocolli in chiaro", False, len(st["port_clear"]), ids(st["port_clear"])),
        ("Social senza MFA", True, len(st["social_nomfa"]), ids(st["social_nomfa"])),
        ("Social senza responsabile", False, len(st["social_noowner"]), ids(st["social_noowner"])),
        ("Posta senza DMARC attivo", False, len(st["mail_weak"]), ids(st["mail_weak"])),
    ]
    return {
        "total": len(st["nodes"]),
        "by_type": [{"key": k, "plural": t.plural, "icon": t.icon,
                     "count": st["by_type"].get(k, 0)} for k, t in TYPES.items()],
        "net": [{"k": k, "n": st["net"].get(k, 0)} for k in NETWORK_KINDS],
        "services": [{"k": k, "n": v} for k, v in st["services"].most_common(8)],
        "software": [{"k": k, "n": len(v), "versions": sorted(set(v))}
                     for k, v in sorted(st["software"].items(), key=lambda kv: -len(kv[1]))[:8]],
        "ports": [{"k": k, "n": v, "ext": st["ports_ext"].get(k, 0)}
                  for k, v in st["ports"].most_common(10)],
        "checks": [{"label": a, "severe": b, "count": cnt, "ids": i}
                   for a, b, cnt, i in checks],
        "conflicts": [{"ip": ip, "owners": [o.path for o in owners]}
                      for ip, owners in st["conflicts"].items()],
    }


def types_json() -> dict:
    return {k: {"label": t.label, "plural": t.plural, "icon": t.icon, "hint": t.name_hint,
                "fields": [{"k": f.key, "req": f.required, "choices": list(f.choices),
                            "priv": f.private} for f in t.fields]}
            for k, t in TYPES.items()}


# --------------------------------------------------------------------------- #
# Vista web: pagina
# --------------------------------------------------------------------------- #
PAGE = r"""<!doctype html>
<html lang="it">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>netgraph</title>
<style>
:root{
  --sans: Inter, "Segoe UI", system-ui, -apple-system, Roboto, "Helvetica Neue", sans-serif;
  --mono: "JetBrains Mono", "Fira Code", ui-monospace, "SFMono-Regular", Menlo, Consolas, monospace;
  --bg:#f3f5fa; --bg2:#e8ecf5; --panel:#ffffff; --line:#dce2ee; --fg:#17203a; --mut:#65708f;
  --card:#ffffff; --card-b:#d2d9e8; --acc:#4f6bed; --link:#b3bdd4; --xlink:#9333ea; --twin:#e6ff00;
  --warn:#e11d48; --ok:#16a34a; --amber:#d97706; --dot:#d6dceb; --shadow:0 1px 2px rgba(20,30,60,.08);
  --t-root:#17203a; --t-gruppo:#64748b; --t-sede:#0369a1; --t-porta:#ca8a04; --t-social:#c026d3; --t-dipendente:#d97706; --t-host:#2563eb; --t-server:#9333ea;
  --t-software:#16a34a; --t-rete:#db2777; --t-ip:#0d9488; --t-dominio:#e11d48; --t-posta:#65a30d;
  --th:260px; color-scheme:light;
}
@media (prefers-color-scheme: dark){
  :root:not([data-theme="light"]){
    --bg:#0a0f1e; --bg2:#121a31; --panel:#0e1528; --line:#1c2540; --fg:#e3e8fa; --mut:#8691b5;
    --card:#121a32; --card-b:#25304f; --acc:#7c96ff; --link:#313e68; --xlink:#c084fc;
    --warn:#fb7185; --ok:#4ade80; --amber:#fbbf24; --dot:#18213b; --shadow:0 1px 3px rgba(0,0,0,.4);
    --t-root:#e3e8fa; --t-gruppo:#94a3b8; --t-sede:#38bdf8; --t-porta:#facc15; --t-social:#e879f9; --t-dipendente:#fbbf24; --t-host:#60a5fa; --t-server:#c084fc;
    --t-software:#4ade80; --t-rete:#f472b6; --t-ip:#2dd4bf; --t-dominio:#fb7185; --t-posta:#a3e635; color-scheme:dark;
  }
}
:root[data-theme="dark"]{
  --bg:#0a0f1e; --bg2:#121a31; --panel:#0e1528; --line:#1c2540; --fg:#e3e8fa; --mut:#8691b5;
  --card:#121a32; --card-b:#25304f; --acc:#7c96ff; --link:#313e68; --xlink:#c084fc;
  --warn:#fb7185; --ok:#4ade80; --amber:#fbbf24; --dot:#18213b; --shadow:0 1px 3px rgba(0,0,0,.4);
  --t-root:#e3e8fa; --t-gruppo:#94a3b8; --t-sede:#38bdf8; --t-porta:#facc15; --t-social:#e879f9; --t-dipendente:#fbbf24; --t-host:#60a5fa; --t-server:#c084fc;
  --t-software:#4ade80; --t-rete:#f472b6; --t-ip:#2dd4bf; --t-dominio:#fb7185; --t-posta:#a3e635; color-scheme:dark;
}
*{box-sizing:border-box}
html,body{height:100%;margin:0}
body{display:grid;grid-template-columns:minmax(0,1fr) 360px;grid-template-rows:auto minmax(0,1fr) auto;
  grid-template-areas:"hdr hdr" "stage side" "term term";background:var(--bg);color:var(--fg);
  font:13px/1.45 var(--sans);overflow:hidden}
body.noside{grid-template-columns:minmax(0,1fr) 0}
body.noside #side{display:none}
button{font:inherit;color:inherit;background:none;border:1px solid transparent;border-radius:7px;cursor:pointer;padding:4px 8px}
button:disabled{cursor:default}
code{font-family:var(--mono)}

header{grid-area:hdr;display:flex;align-items:center;gap:16px;padding:8px 14px;border-bottom:1px solid var(--line);background:var(--panel);min-width:0}
.brand{display:flex;align-items:center;gap:10px;min-width:0}
.logo{flex:none;width:30px;height:30px;border-radius:9px;display:grid;place-items:center;background:var(--acc);color:#fff;font-size:15px}
#title{font-weight:700;font-size:14px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.mut{color:var(--mut)}
#meta{font-size:11.5px;font-family:var(--mono);white-space:nowrap}
.search{flex:1;max-width:440px;margin-left:auto;position:relative;min-width:120px}
.search input{width:100%;padding:7px 64px 7px 12px;border-radius:9px;border:1px solid var(--line);background:var(--bg);color:var(--fg);font:inherit;outline:none}
.search input:focus{border-color:var(--acc)}
#qn{position:absolute;right:10px;top:50%;transform:translateY(-50%);font-size:11px;font-family:var(--mono)}
.tools{display:flex;align-items:center;gap:2px}
.tools button{min-width:30px;height:30px;color:var(--mut);padding:0 7px}
.tools button:hover{background:var(--bg2);color:var(--fg)}
.tools button.on{color:var(--acc)}
.live{font-size:11px;margin-left:8px;color:var(--ok);white-space:nowrap}
.live.off{color:var(--warn)}

#stage{grid-area:stage;position:relative;overflow:hidden;background-color:var(--bg);
  background-image:radial-gradient(var(--dot) 1.1px,transparent 1.3px);background-size:22px 22px}
#graph{width:100%;height:100%;display:block;cursor:grab;user-select:none;touch-action:none}
#graph.drag{cursor:grabbing}
#graph text{font-family:var(--sans)}
.node{cursor:pointer}
.node .card{fill:var(--card);stroke:var(--card-b);stroke-width:1;filter:drop-shadow(var(--shadow))}
.node .acc{fill:var(--c)}
.node .ic-bg{fill:var(--c);opacity:.15}
.node .ic{fill:var(--c);font-size:13px;text-anchor:middle;dominant-baseline:central}
.node .nm{fill:var(--fg);font-weight:600;font-size:13px}
.node .sub{fill:var(--mut);font-size:11px;font-family:var(--mono) !important}
.node:hover .card{stroke:var(--c)}
.node.sel .card{stroke:var(--c);stroke-width:2.2}
.node.twin .card{stroke:var(--twin);stroke-width:3;filter:drop-shadow(0 0 4px var(--twin)) drop-shadow(0 0 9px var(--twin))}
.node.twin.sel .card,.node.twin:hover .card{stroke:var(--c)}
.node.hit .card{stroke:var(--amber);stroke-width:2.2}
.node.warn .card{stroke:var(--warn);stroke-width:1.8;stroke-dasharray:5 3}
.node .cwdm{fill:var(--acc);font-size:13px;font-weight:700;dominant-baseline:central;display:none}
.node.cwd .cwdm{display:block}
.node.dim{opacity:.2}
.node.flash .card{animation:flash 1.8s ease-out}
@keyframes flash{0%,25%{fill:color-mix(in srgb,var(--c) 40%,var(--card));stroke:var(--c);stroke-width:3}100%{fill:var(--card)}}
.knob circle{fill:var(--bg2);stroke:var(--card-b)}
.knob:hover circle{stroke:var(--c)}
.knob text{fill:var(--mut);font-size:12px;font-weight:700;text-anchor:middle;dominant-baseline:central}
.badge rect{fill:color-mix(in srgb,var(--c) 14%,var(--card));stroke:color-mix(in srgb,var(--c) 45%,transparent)}
.badge text{fill:var(--c);font-size:11px;font-weight:600;text-anchor:middle;dominant-baseline:central}
.link{fill:none;stroke:var(--link);stroke-width:1.4}
.link.hl{stroke:var(--acc);stroke-width:2.2}
.link.dim,.elbl.dim{opacity:.15}
.elbl{fill:var(--mut);font-size:10.5px;font-style:italic;paint-order:stroke;stroke:var(--bg);stroke-width:4px;stroke-linejoin:round}
.nolabels .elbl{display:none}
.plink{fill:none;stroke:var(--acc);stroke-width:1.4;stroke-dasharray:7 3;opacity:.55}
.plink.hl{opacity:1;stroke-width:2.2}
.plink.dim,.plbl.dim{opacity:.12}
.plbl{fill:var(--acc);font-size:10.5px;font-style:italic;text-anchor:middle;paint-order:stroke;stroke:var(--bg);stroke-width:4px;stroke-linejoin:round}
.nolabels .plbl{display:none}
.nolinks .plink,.nolinks .plbl{display:none}
.kid.lnk{border-style:dashed}
.par{display:flex;align-items:center;gap:6px}
.par .twinp{flex:1;color:var(--acc)}
.par .twinp.main{color:var(--fg)}
.par button.ux{color:var(--mut);padding:2px 7px}
.par button.ux:hover{color:var(--warn)}

.overlay{position:absolute;z-index:2}
#markbar{top:12px;left:50%;transform:translateX(-50%);display:flex;align-items:center;gap:8px;padding:5px 6px 5px 14px;border-radius:99px;background:var(--panel);border:1px solid var(--amber);box-shadow:0 4px 16px rgba(0,0,0,.12);font-size:12px}
#markbar[hidden]{display:none}
#markbar button{padding:2px 8px;border-radius:99px;color:var(--mut)}
#markbar button:hover{background:var(--bg2);color:var(--fg)}
#legend{left:12px;bottom:12px;display:flex;flex-wrap:wrap;gap:4px;max-width:calc(100% - 120px)}
#legend button{display:flex;align-items:center;gap:5px;padding:3px 9px;border-radius:99px;background:var(--panel);border:1px solid var(--line);font-size:11.5px;color:var(--mut)}
#legend button span{color:var(--c)}
#legend button:hover{color:var(--fg);border-color:var(--c)}
#zoom{right:12px;bottom:12px;display:flex;flex-direction:column;border:1px solid var(--line);border-radius:9px;background:var(--panel);overflow:hidden}
#zoom button{width:32px;height:30px;border-radius:0;color:var(--mut);font-size:15px;padding:0}
#zoom button:hover{background:var(--bg2);color:var(--fg)}
#empty{inset:0;display:grid;place-items:center;pointer-events:none}
#empty[hidden]{display:none}
#empty div{pointer-events:auto;max-width:430px;padding:20px 22px;border-radius:14px;background:var(--panel);border:1px solid var(--line);text-align:center;color:var(--mut)}
#empty b{color:var(--fg);display:block;font-size:15px;margin-bottom:6px}
#empty code{display:block;margin-top:10px;padding:8px;border-radius:8px;background:var(--bg2);color:var(--fg);font-size:12px;text-align:left}

#side{grid-area:side;border-left:1px solid var(--line);background:var(--panel);display:flex;flex-direction:column;min-height:0;min-width:0}
.tabs{display:flex;gap:2px;padding:8px 12px 0;border-bottom:1px solid var(--line)}
.tabs button{padding:7px 12px 8px;border-radius:0;color:var(--mut);border-bottom:2px solid transparent;margin-bottom:-1px}
.tabs button.on{color:var(--fg);border-bottom-color:var(--acc);font-weight:600}
.pane{overflow:auto;padding:16px 16px 28px;flex:1;min-height:0}
.pane[hidden]{display:none}
.nd-head{display:flex;align-items:center;gap:12px}
.nd-ic{flex:none;width:42px;height:42px;border-radius:12px;display:grid;place-items:center;font-size:20px;color:var(--c);background:color-mix(in srgb,var(--c) 14%,transparent)}
.nd-name{font-size:16px;font-weight:700;word-break:break-all}
.nd-type{color:var(--mut);font-size:12px}
.nd-path{margin-top:10px;font-family:var(--mono);font-size:11.5px;color:var(--mut);word-break:break-all;padding:6px 8px;border-radius:7px;background:var(--bg)}
.nd-info{margin-top:8px;font-family:var(--mono);font-size:12px;color:var(--c)}
.acts{display:flex;flex-wrap:wrap;gap:6px;margin-top:12px}
.act{border:1px solid var(--line);padding:4px 10px;font-size:12px;border-radius:8px;background:var(--bg)}
.act:hover{border-color:var(--acc);color:var(--acc)}
.act.danger:hover{border-color:var(--warn);color:var(--warn)}
.pane section{margin-top:20px}
.pane h3{display:flex;align-items:center;gap:8px;margin:0 0 8px;font-size:11px;font-weight:700;letter-spacing:.06em;text-transform:uppercase;color:var(--mut)}
.pane h3 .mut{font-weight:400;text-transform:none;letter-spacing:0}
.pane h3 button{margin-left:auto;font-size:11px;text-transform:none;letter-spacing:0;font-weight:500;color:var(--acc);padding:1px 6px}
dl{display:grid;grid-template-columns:auto 1fr;gap:6px 14px;margin:0;font-size:12.5px}
dt{color:var(--mut)}
dd{margin:0;word-break:break-word;display:flex;gap:6px;align-items:baseline;flex-wrap:wrap}
dd.extra .fv{font-style:italic}
.tag{font-size:10px;padding:0 6px;border-radius:99px;color:var(--amber);border:1px solid color-mix(in srgb,var(--amber) 45%,transparent)}
.keys{margin:10px 0 0;font-size:12px;line-height:1.9}
.keys code{font-size:11px;padding:1px 6px;border-radius:6px;background:var(--bg2);cursor:pointer;white-space:nowrap}
.keys code.req{color:var(--acc)}
.keys code:hover{outline:1px solid var(--acc)}
.kids{display:flex;flex-wrap:wrap;gap:5px}
.kid{display:inline-flex;align-items:center;gap:5px;padding:3px 9px;border-radius:8px;border:1px solid var(--line);font-size:12px;background:var(--bg);max-width:100%}
.kid span{color:var(--c)}
.kid i{color:var(--mut);font-size:10.5px}
.kid:hover{border-color:var(--c)}
.twinp{display:block;width:100%;text-align:left;font-family:var(--mono);font-size:11.5px;padding:5px 8px;border-radius:7px;color:var(--xlink);word-break:break-all}
.twinp:hover{background:var(--bg2)}
.help{font-size:12px;color:var(--mut);line-height:1.6}
.help code{color:var(--fg);background:var(--bg2);padding:1px 5px;border-radius:5px;font-size:11.5px}

.kpis{display:grid;grid-template-columns:repeat(4,1fr);gap:6px}
.kpis div{padding:10px 8px;border-radius:10px;background:var(--bg);border:1px solid var(--line);text-align:center}
.kpis b{display:block;font-size:19px;line-height:1.1}
.kpis span{font-size:10.5px;color:var(--mut)}
.kpis .bad b{color:var(--warn)} .kpis .good b{color:var(--ok)}
.row{display:flex;align-items:center;gap:8px;width:100%;padding:5px 6px;border-radius:7px;text-align:left;font-size:12.5px}
.row:not(:disabled):hover{background:var(--bg2)}
.row .m{width:18px;text-align:center;color:var(--c,var(--mut))}
.row .l{flex:1;min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.row b{font-variant-numeric:tabular-nums;min-width:26px;text-align:right}
.row .bar{width:80px;height:6px;border-radius:9px;background:var(--bg2);overflow:hidden}
.row .bar i{display:block;height:100%;background:var(--c,var(--acc));border-radius:9px}
.chk.ok .m{color:var(--ok)} .chk.ok{color:var(--mut)}
.chk.wrn .m{color:var(--amber)} .chk.sev .m,.chk.sev b{color:var(--warn)}
.vers{display:flex;gap:4px;flex-wrap:wrap}
.vers code{font-size:10.5px;padding:0 5px;border-radius:5px;background:var(--bg2)}
.vers.multi code{color:var(--amber)}
.conf{font-size:12px;font-family:var(--mono);padding:4px 6px;color:var(--warn);word-break:break-all}

#term{grid-area:term;height:var(--th);display:flex;flex-direction:column;background:#090d19;color:#d5dbef;
  border-top:1px solid #1c2540;position:relative;font:12.5px/1.5 var(--mono);color-scheme:dark}
#term.min{height:34px}
#term.min .tpanes{display:none}
.tpanes{flex:1;min-height:0;display:grid;grid-template-columns:minmax(0,1fr)}
.tpane{display:flex;flex-direction:column;min-width:0;min-height:0}
.ptitle{flex:none;display:flex;align-items:center;gap:8px;height:26px;padding:0 8px 0 14px;font:11px var(--sans);color:#6b76a0;text-transform:uppercase;letter-spacing:.06em}
.ptitle .sp{flex:1}
.ptitle button{color:#6b76a0;padding:1px 7px;font-size:11px;text-transform:none;letter-spacing:0}
.ptitle button:hover{color:#fff;background:#151d35}
.ptitle .run{color:#f2cc60;text-transform:none;letter-spacing:0}
#xterm{flex:1;min-height:0;padding:2px 4px 6px 12px;overflow:hidden}
#xterm .xterm{height:100%}
#tip{position:absolute;z-index:4;pointer-events:none;max-width:360px;padding:10px 12px;border-radius:10px;background:var(--panel);border:1px solid var(--line);box-shadow:0 8px 24px rgba(0,0,0,.18);font-size:12px}
#tip[hidden]{display:none}
#tip .th{display:flex;align-items:baseline;gap:7px;font-weight:700;margin-bottom:7px;word-break:break-all}
#tip .th .ic{color:var(--c)}
#tip .th .tt{color:var(--mut);font-weight:400;font-size:11px;white-space:nowrap}
#tip dl{font-size:11.5px;gap:3px 12px}
#tip .ft{margin-top:7px;color:var(--mut);font-size:11px}
#grip{position:absolute;top:-4px;left:0;right:0;height:8px;cursor:ns-resize;z-index:3}
.thead{flex:none;display:flex;align-items:center;gap:10px;padding:0 10px 0 14px;height:34px;border-bottom:1px solid #182038;color:#8691b5;font:12px var(--sans)}
.thead b{color:#c9d1ec;font-weight:600}
.thead .sp{flex:1}
.thead button{color:#8691b5;padding:2px 8px}
.thead button:hover{color:#fff;background:#151d35}
#tout{flex:1;overflow:auto;padding:4px 14px 2px}
.tl{white-space:pre;min-height:1.5em}
.tl.echo{color:#e3e8fa;margin-top:6px}
.tl.err{color:#ff7b8a} .tl.warn{color:#f2cc60} .tl.dim,.tl.intro{color:#8691b5;white-space:pre-wrap}
.pr{color:#7c96ff;font-weight:600}
.tin{flex:none;display:flex;align-items:center;gap:8px;padding:4px 14px 10px}
#tprompt{color:#7c96ff;font-weight:600;white-space:nowrap;max-width:45%;overflow:hidden;text-overflow:ellipsis}
#tin{flex:1;min-width:0;background:none;border:none;outline:none;color:#fff;font:inherit;caret-color:#7c96ff}
#tin::placeholder{color:#4b5578}
#term.busy #tprompt{opacity:.5}
.b{font-weight:700} .d{opacity:.62} .i{font-style:italic} .v{background:#c9d1ec;color:#090d19}
.c31{color:#ff7b8a} .c32{color:#7ee787} .c33{color:#f2cc60} .c34{color:#7fa8ff}
.c35{color:#d2a8ff} .c36{color:#76e3ea} .c37{color:#c9d1d9}

@media (max-width:860px){
  body,body.noside{grid-template-columns:minmax(0,1fr) 0}
  #side{display:none;position:fixed;right:0;top:47px;bottom:var(--th);width:min(360px,92vw);z-index:5;box-shadow:-8px 0 24px rgba(0,0,0,.2)}
  body.sideopen #side{display:flex}
  #meta,.live span{display:none}
  .search{max-width:none}
  header{gap:8px;padding:8px 10px}
}
</style>
</head>
<body>
<header>
  <div class="brand"><div class="logo">◉</div><div style="min-width:0"><div id="title">netgraph</div><div id="meta" class="mut">caricamento…</div></div></div>
  <div class="search"><input id="q" placeholder="Cerca nodi, IP, campi…" autocomplete="off" spellcheck="false"><span id="qn" class="mut"></span></div>
  <div class="tools">
    <button id="b-fit" title="Adatta alla vista (F)">⤢</button>
    <button id="b-exp" title="Espandi tutto">⊞</button>
    <button id="b-col" title="Comprimi al primo livello">⊟</button>
    <button id="b-lbl" class="on" title="Etichette degli archi">ab</button>
    <button id="b-ln" class="on" title="Genitori aggiuntivi (ln)">↪</button>
    <button id="b-theme" title="Tema chiaro/scuro">◐</button>
    <button id="b-side" title="Pannello laterale">☰</button>
    <span id="live" class="live off" title="Aggiornamento in tempo reale">● <span>offline</span></span>
  </div>
</header>
<main id="stage">
  <svg id="graph" aria-label="Grafo dell'infrastruttura"><g id="vp"><g id="l-links"></g><g id="l-p"></g><g id="l-lbl"></g><g id="l-nodes"></g></g></svg>
  <div id="markbar" class="overlay" hidden><span id="marktxt"></span><button id="markx" title="Rimuovi evidenziazione">✕</button></div>
  <div id="legend" class="overlay"></div>
  <div id="zoom" class="overlay"><button id="z-in" title="Zoom avanti">+</button><button id="z-out" title="Zoom indietro">−</button></div>
  <div id="tip" hidden></div>
  <div id="empty" class="overlay" hidden><div><b>Il grafo è vuoto</b>Crea il primo nodo dal terminale qui sotto, ad esempio:<code>ng mk Milano sede citta=Milano provincia=MI</code></div></div>
</main>
<aside id="side">
  <nav class="tabs"><button data-tab="node" class="on">Nodo</button><button data-tab="dash">Dashboard</button></nav>
  <div id="p-node" class="pane"></div>
  <div id="p-dash" class="pane" hidden></div>
</aside>
<section id="term">
  <div id="grip" title="Trascina per ridimensionare"></div>
  <div class="thead"><b>Terminale</b><span id="tmini"></span><span class="sp"></span><button id="tmin" title="Mostra/nascondi (Ctrl+`)">▾</button></div>
  <div class="tpanes">
    <div class="tpane" id="pane-s">
      <div class="ptitle">shell · <code>ng</code> per il grafo <span id="srun" class="run"></span><span class="sp"></span><button id="sreconnect" title="Nuova connessione al terminale">riconnetti</button></div>
      <div id="xterm"></div>
    </div>
  </div>
</section>
<script>
"use strict";
(() => {
const TOKEN = "__TOKEN__";
const NS = "http://www.w3.org/2000/svg";
const $ = (s) => document.querySelector(s);
const esc = (s) => String(s ?? "").replace(/[&<>"']/g, (ch) => ({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"}[ch]));
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const clamp = (v, a, b) => Math.max(a, Math.min(b, v));
const store = {
  get(k, d) { try { const v = localStorage.getItem(k); return v === null ? d : JSON.parse(v); } catch (e) { return d; } },
  set(k, v) { try { localStorage.setItem(k, JSON.stringify(v)); } catch (e) { /* storage non disponibile */ } },
};
async function api(path, body) {
  const opt = { headers: { "X-Netgraph-Token": TOKEN }, cache: "no-store" };
  if (body !== undefined) {
    opt.method = "POST";
    opt.headers["Content-Type"] = "application/json";
    opt.body = JSON.stringify(body);
  }
  const r = await fetch(path, opt);
  if (!r.ok) throw new Error("HTTP " + r.status);
  return r.json();
}
const KNOWN = new Set(["root","gruppo","sede","dipendente","host","server","software","rete","ip","dominio","posta","porta","social"]);
const tk = (t) => (KNOWN.has(t) ? t : "gruppo");
const shq = (s) => (/^[\w.\/:@%+=,-]+$/.test(s) ? s : "'" + s.replace(/'/g, "'\\''") + "'");

/* ---------------- misure testo ---------------- */
const cs = getComputedStyle(document.documentElement);
const SANS = cs.getPropertyValue("--sans").trim() || "sans-serif";
const MONO = cs.getPropertyValue("--mono").trim() || "monospace";
const FN = `600 13px ${SANS}`, FS = `11px ${MONO}`, FB = `600 11px ${SANS}`;
const ctx2 = document.createElement("canvas").getContext("2d");
function tw(t, f) { ctx2.font = f; return ctx2.measureText(t).width; }
function clipText(t, f, max) {
  if (tw(t, f) <= max) return t;
  let lo = 0, hi = t.length;
  while (lo < hi) { const m = (lo + hi + 1) >> 1; if (tw(t.slice(0, m) + "…", f) <= max) lo = m; else hi = m - 1; }
  return t.slice(0, lo) + "…";
}

/* ---------------- stato ---------------- */
let G = null, version = null, rootN = null, cseq = "";
let nodes = new Map(), byPath = new Map(), twinGroups = [], warnIds = new Set();
let collapsed = new Set();
let selected = null, hovered = null, cwd = "/";
let mark = null;
const search = { q: "", hits: [], i: -1 };
const T = { x: 40, y: 40, k: 1 };
let vis = [], visSet = new Set(), pPairs = [];
const els = new Map();
const ROW = 46, GAPG = 12, GAPX = 92, MAXT = 230;

const svg = $("#graph"), vp = $("#vp"), stage = $("#stage");
const L = { links: $("#l-links"), p: $("#l-p"), lbl: $("#l-lbl"), nodes: $("#l-nodes") };
const icon = (n) => (n.type === "root" ? "◉" : (G.types[n.type] || {}).icon || "?");
const ckey = () => "netgraph:collapsed:" + (G ? G.file : "");

/* ---------------- modello ---------------- */
function ingest(data) {
  const old = nodes, first = old.size === 0;
  const fresh = new Map();
  byPath = new Map();
  const walk = (o, parent, depth) => {
    const p = old.get(o.id);
    const n = { id: o.id, name: o.name, type: o.type, path: o.path, info: o.info, edge: o.edge,
      created: o.created, fields: o.fields, raw: o.links || [], parent, depth, kids: [],
      x: p ? p.x : undefined, y: p ? p.y : undefined };
    fresh.set(n.id, n); byPath.set(n.path, n);
    if (parent) parent.kids.push(n);
    for (const ch of o.children) walk(ch, n, depth + 1);
    n.desc = n.kids.reduce((a, k) => a + 1 + k.desc, 0);
    return n;
  };
  rootN = walk(data.tree, null, 0);
  nodes = fresh;
  for (const n of nodes.values()) { n.links = []; n.xpar = []; }
  for (const n of nodes.values()) for (const l of n.raw) {      // genitori aggiuntivi (ln)
    const t = nodes.get(l.id);
    if (t) { n.links.push({ t, edge: l.edge }); t.xpar.push(n); }
  }
  const groups = new Map();
  for (const n of nodes.values()) {
    n.twins = [];
    if (["root", "gruppo", "sede", "porta"].includes(n.type)) continue;
    const k = n.type + "\u0000" + n.name;
    if (!groups.has(k)) groups.set(k, []);
    groups.get(k).push(n);
  }
  twinGroups = [...groups.values()].filter((g) => g.length > 1);
  twinGroups.forEach((g) => g.forEach((n) => { n.twins = g.filter((m) => m !== n); }));
  warnIds = new Set(data.stats.checks[0].ids);
  for (const n of nodes.values()) prep(n);
  return first ? [] : [...nodes.keys()].filter((id) => !old.has(id));
}
function prep(n) {
  n.sub = n.type === "root" ? `${G.stats.total} nodi` : n.type + (n.info ? " · " + n.info : "");
  n.nmT = clipText(n.name, FN, MAXT);
  n.subT = clipText(n.sub, FS, MAXT);
  n.w = Math.ceil(Math.max(tw(n.nmT, FN), tw(n.subT, FS))) + 54 + (n.kids.length ? 22 : 0);
}
function expandTo(n) {
  let p = n && n.parent, ch = false;
  while (p) { if (collapsed.delete(p.id)) ch = true; p = p.parent; }
  return ch;
}
const saveCollapsed = () => store.set(ckey(), [...collapsed]);

/* ---------------- layout ---------------- */
function layout() {
  const out = [], colW = [];
  let cur = 0, lastP;
  const lay = (n) => {
    out.push(n);
    colW[n.depth] = Math.max(colW[n.depth] || 0, n.w);
    const ks = collapsed.has(n.id) ? [] : n.kids;
    if (!ks.length) {
      if (lastP !== undefined && lastP !== n.parent) cur += GAPG;
      n.ty = cur; cur += ROW; lastP = n.parent;
    } else {
      ks.forEach(lay);
      n.ty = (ks[0].ty + ks[ks.length - 1].ty) / 2;
    }
  };
  lay(rootN);
  const colX = [0];
  for (let d = 1; d < colW.length; d++) colX[d] = colX[d - 1] + colW[d - 1] + GAPX;
  out.forEach((n) => { n.tx = colX[n.depth]; });
  return out;
}

/* ---------------- rendering SVG ---------------- */
function mk(tag, attrs, parent) {
  const e = document.createElementNS(NS, tag);
  for (const k in attrs) e.setAttribute(k, attrs[k]);
  if (parent) parent.appendChild(e);
  return e;
}
const sig = (n) => [n.nmT, n.subT, n.w, n.kids.length, collapsed.has(n.id), n.desc, n.edge, n.type].join("|");
function buildNode(n) {
  const g = mk("g", { class: "node" }, L.nodes);
  g.dataset.id = n.id;
  g.style.setProperty("--c", `var(--t-${tk(n.type)})`);
  mk("text", { class: "cwdm", x: -17, y: 0 }, g).textContent = "❯";
  mk("rect", { class: "card", x: 0, y: -18, width: n.w, height: 36, rx: 10 }, g);
  mk("rect", { class: "acc", x: 3, y: -10, width: 3, height: 20, rx: 1.5 }, g);
  mk("circle", { class: "ic-bg", cx: 22, cy: 0, r: 11 }, g);
  mk("text", { class: "ic", x: 22, y: 0.5 }, g).textContent = icon(n);
  mk("text", { class: "nm", x: 40, y: -3 }, g).textContent = n.nmT;
  mk("text", { class: "sub", x: 40, y: 11.5 }, g).textContent = n.subT;
  if (n.kids.length) {
    const col = collapsed.has(n.id);
    const k = mk("g", { class: "knob", transform: `translate(${n.w - 15},0)` }, g);
    mk("circle", { r: 8 }, k);
    mk("text", { y: 0.5 }, k).textContent = col ? "+" : "−";
    k.addEventListener("click", (ev) => { ev.stopPropagation(); toggle(n.id); });
    k.addEventListener("dblclick", (ev) => ev.stopPropagation());
    if (col) {
      const t = "+" + n.desc, bw = tw(t, FB) + 14;
      const b = mk("g", { class: "badge", transform: `translate(${n.w + 8},0)` }, g);
      mk("rect", { x: 0, y: -9, width: bw, height: 18, rx: 9 }, b);
      mk("text", { x: bw / 2, y: 0.5 }, b).textContent = t;
    }
  }
  g.addEventListener("click", (ev) => {
    if (ev.altKey || ev.ctrlKey || ev.metaKey) { ev.preventDefault(); insertValue(g.dataset.id); return; }   // Alt spesso preso dal window manager
    select(g.dataset.id, { panel: true });
  });
  g.addEventListener("mousedown", (ev) => { if (ev.button === 1) ev.preventDefault(); });   // niente autoscroll
  g.addEventListener("auxclick", (ev) => { if (ev.button === 1) { ev.preventDefault(); insertValue(g.dataset.id); } });
  g.addEventListener("dblclick", (ev) => { ev.preventDefault(); toggle(g.dataset.id); });
  g.addEventListener("mouseenter", (ev) => { hover(g.dataset.id); showTip(g.dataset.id, ev); });
  g.addEventListener("mousemove", moveTip);
  g.addEventListener("mouseleave", () => { hover(null); hideTip(); });
  const e = { g, sig: sig(n) };
  if (n.parent) {
    e.link = mk("path", { class: "link" }, L.links);
    if (n.edge) { e.lbl = mk("text", { class: "elbl", "text-anchor": "end" }, L.lbl); e.lbl.textContent = n.edge; }
  }
  return e;
}
function kill(e) { if (tipId === e.g.dataset.id) hideTip(); e.g.remove(); if (e.link) e.link.remove(); if (e.lbl) e.lbl.remove(); }

/* tooltip: tutti i campi del nodo (i riservati restano nascosti finché non si sceglie "mostra riservati") */
const tip = $("#tip");
let tipId = null;
function showTip(id, ev) {
  const n = nodes.get(id);
  if (!n || drag) return;
  tipId = id;
  const ty = G.types[n.type];
  let h = `<div class="th" style="--c:var(--t-${tk(n.type)})"><span class="ic">${esc(icon(n))}</span><span>${esc(n.name)}</span><span class="tt">${esc(ty ? ty.label : "radice")}</span></div>`;
  if (n.type === "root") h += `<div class="mut">${G.stats.total} nodi</div>`;
  else if (n.fields.length) {
    h += `<dl>` + n.fields.map((f) => `<dt>${esc(f.l)}</dt><dd><span${f.x ? ' class="i"' : ""}>${esc(f.v)}</span></dd>`).join("") + `</dl>`;
  } else h += `<div class="mut">nessun campo compilato</div>`;
  if (n.kids.length) h += `<div class="ft">${n.kids.length} figli diretti · ${n.desc} in totale</div>`;
  if (n.xpar.length) h += `<div class="ft">↪ collegato anche sotto ${n.xpar.length} ${n.xpar.length > 1 ? "nodi" : "nodo"}</div>`;
  tip.innerHTML = h;
  tip.hidden = false;
  moveTip(ev);
}
function moveTip(ev) {
  if (tip.hidden) return;
  const r = stage.getBoundingClientRect();
  let x = ev.clientX - r.left + 16, y = ev.clientY - r.top + 16;
  if (x + tip.offsetWidth > r.width - 8) x = ev.clientX - r.left - tip.offsetWidth - 12;
  if (y + tip.offsetHeight > r.height - 8) y = Math.max(8, r.height - tip.offsetHeight - 8);
  tip.style.left = Math.max(8, x) + "px";
  tip.style.top = y + "px";
}
function hideTip() { tipId = null; tip.hidden = true; }

function render(animate = true) {
  vis = layout();
  visSet = new Set(vis);
  for (const [id, e] of els) {
    const n = nodes.get(id);
    if (!n || !visSet.has(n) || e.sig !== sig(n)) { kill(e); els.delete(id); }
  }
  for (const n of vis) {
    if (!els.has(n.id)) els.set(n.id, buildNode(n));
    if (n.x === undefined) {
      const p = n.parent;
      if (p && p.x !== undefined) { n.x = p.x + p.w * 0.5; n.y = p.y; } else { n.x = n.tx; n.y = n.ty; }
    }
  }
  L.p.replaceChildren();
  pPairs = [];
  for (const a of vis) for (const { t: b, edge } of a.links) {
    if (!visSet.has(b)) continue;
    const pp = { a, b, el: mk("path", { class: "plink" }, L.p) };
    if (edge) { pp.lbl = mk("text", { class: "plbl" }, L.p); pp.lbl.textContent = "↪ " + edge; }
    pPairs.push(pp);
  }
  classes();
  tween(animate);
  $("#empty").hidden = rootN.kids.length > 0;
}
let anim = 0;
function tween(animate) {
  const from = vis.map((n) => [n.x, n.y]);
  const t0 = performance.now(), D = animate ? 380 : 0;
  cancelAnimationFrame(anim);
  const step = (now) => {
    const t = D ? Math.min(1, (now - t0) / D) : 1, e = 1 - Math.pow(1 - t, 3);
    vis.forEach((n, i) => { n.x = from[i][0] + (n.tx - from[i][0]) * e; n.y = from[i][1] + (n.ty - from[i][1]) * e; });
    paint();
    if (t < 1) anim = requestAnimationFrame(step);
  };
  if (D) anim = requestAnimationFrame(step); else step(t0);
}
function paint() {
  for (const n of vis) {
    const e = els.get(n.id);
    e.g.setAttribute("transform", `translate(${n.x.toFixed(1)},${n.y.toFixed(1)})`);
    if (e.link) {
      const p = n.parent, x1 = p.x + p.w, y1 = p.y, x2 = n.x, y2 = n.y, m = (x1 + x2) / 2;
      e.link.setAttribute("d", `M${x1.toFixed(1)},${y1.toFixed(1)}C${m.toFixed(1)},${y1.toFixed(1)} ${m.toFixed(1)},${y2.toFixed(1)} ${x2.toFixed(1)},${y2.toFixed(1)}`);
      if (e.lbl) { e.lbl.setAttribute("x", (x2 - 8).toFixed(1)); e.lbl.setAttribute("y", (y2 - 6).toFixed(1)); }
    }
  }
  for (const { a, b, el, lbl } of pPairs) {           // genitore aggiuntivo → figlio collegato
    const x1 = a.x + a.w, y1 = a.y, x2 = b.x, y2 = b.y;
    const d = x2 > x1 + 40 ? Math.max(40, (x2 - x1) / 2) : 90;
    const c1 = x1 + d, c2 = x2 - d;
    el.setAttribute("d", `M${x1.toFixed(1)},${y1.toFixed(1)}C${c1.toFixed(1)},${y1.toFixed(1)} ${c2.toFixed(1)},${y2.toFixed(1)} ${x2.toFixed(1)},${y2.toFixed(1)}`);
    if (lbl) {                                       // punto a metà della curva
      lbl.setAttribute("x", ((x1 + 3 * c1 + 3 * c2 + x2) / 8).toFixed(1));
      lbl.setAttribute("y", ((y1 + y2) / 2 - 5).toFixed(1));
    }
  }
}
function classes() {
  const hl = mark ? mark.ids : (search.q ? new Set(search.hits.map((n) => n.id)) : null);
  const cwdN = byPath.get(cwd);
  const focus = (hovered && nodes.get(hovered)) || nodes.get(selected);
  const path = new Set();
  for (let p = focus; p; p = p.parent) path.add(p.id);
  for (const n of vis) {
    const e = els.get(n.id), cl = e.g.classList, out = !!hl && !hl.has(n.id);
    cl.toggle("sel", n.id === selected);
    cl.toggle("cwd", n === cwdN);
    cl.toggle("dim", out);
    cl.toggle("hit", !!hl && hl.has(n.id));
    cl.toggle("warn", warnIds.has(n.id));
    cl.toggle("twin", n.twins.length > 0);      // glow permanente su ogni nodo presente più volte
    if (e.link) { e.link.classList.toggle("hl", path.has(n.id)); e.link.classList.toggle("dim", out); }
    if (e.lbl) e.lbl.classList.toggle("dim", out);
  }
  for (const p of pPairs) {
    const out = !!hl && !(hl.has(p.a.id) && hl.has(p.b.id));
    p.el.classList.toggle("hl", !!focus && (p.a === focus || p.b === focus));
    p.el.classList.toggle("dim", out);
    if (p.lbl) p.lbl.classList.toggle("dim", out);
  }
}
function flash(ids) {
  ids.forEach((id) => {
    const e = els.get(id);
    if (!e) return;
    e.g.classList.remove("flash");
    void e.g.getBBox;
    e.g.classList.add("flash");
    setTimeout(() => e.g.classList.remove("flash"), 1900);
  });
}

/* ---------------- interazione grafo ---------------- */
function toggle(id) {
  const n = nodes.get(id);
  if (!n || !n.kids.length) return;
  if (collapsed.has(id)) collapsed.delete(id); else collapsed.add(id);
  saveCollapsed();
  render();
}
function select(id, opts = {}) {
  const n = nodes.get(id);
  if (!n) return;
  selected = id;
  if (opts.setCwd !== false) setCwd(n.path);
  if (expandTo(n)) { saveCollapsed(); render(); }
  if (opts.center) centerOn(n);
  classes();
  renderPanel();
  if (opts.panel) showTab("node");
}
function hover(id) { hovered = id; classes(); }

function applyT() {
  vp.setAttribute("transform", `translate(${T.x},${T.y}) scale(${T.k})`);
  const s = 22 * T.k * (T.k < 0.5 ? 2 : 1);
  stage.style.backgroundSize = `${s}px ${s}px`;
  stage.style.backgroundPosition = `${T.x}px ${T.y}px`;
}
let tAnim = 0;
function animT(to, ms = 340) {
  const from = { ...T }, t0 = performance.now();
  cancelAnimationFrame(tAnim);
  const step = (now) => {
    const t = Math.min(1, (now - t0) / ms), e = 1 - Math.pow(1 - t, 3);
    T.x = from.x + (to.x - from.x) * e; T.y = from.y + (to.y - from.y) * e; T.k = from.k + (to.k - from.k) * e;
    applyT();
    if (t < 1) tAnim = requestAnimationFrame(step);
  };
  tAnim = requestAnimationFrame(step);
}
function centerOn(n, force = false) {
  if (!n || n.tx === undefined) return;
  const W = svg.clientWidth, H = svg.clientHeight;
  const sx = T.x + n.tx * T.k, sy = T.y + n.ty * T.k, sw = n.w * T.k;
  if (!force && sx > 40 && sx + sw < W - 40 && sy > 40 && sy < H - 40) return;
  animT({ k: T.k, x: W / 2 - (n.tx + n.w / 2) * T.k, y: H / 2 - n.ty * T.k });
}
function fitView(animate = true) {
  if (!vis.length) return;
  let x0 = Infinity, x1 = -Infinity, y0 = Infinity, y1 = -Infinity;
  for (const n of vis) {
    x0 = Math.min(x0, n.tx); x1 = Math.max(x1, n.tx + n.w + (collapsed.has(n.id) ? 56 : 0));
    y0 = Math.min(y0, n.ty - 20); y1 = Math.max(y1, n.ty + 20);
  }
  const W = svg.clientWidth, H = svg.clientHeight, pad = 48;
  const k = clamp(Math.min((W - pad * 2) / (x1 - x0 || 1), (H - pad * 2) / (y1 - y0 || 1)), 0.08, 1.25);
  const to = { k, x: (W - (x1 - x0) * k) / 2 - x0 * k, y: (H - (y1 - y0) * k) / 2 - y0 * k };
  if (animate) animT(to); else { Object.assign(T, to); applyT(); }
}
function zoomAt(mx, my, f) {
  cancelAnimationFrame(tAnim);
  const k = clamp(T.k * f, 0.06, 3);
  T.x = mx - (mx - T.x) * k / T.k; T.y = my - (my - T.y) * k / T.k; T.k = k;
  applyT();
}
svg.addEventListener("wheel", (e) => {
  e.preventDefault();
  const r = svg.getBoundingClientRect();
  zoomAt(e.clientX - r.left, e.clientY - r.top, Math.exp(-e.deltaY * (e.ctrlKey ? 0.01 : 0.0015)));
}, { passive: false });
let drag = null;
svg.addEventListener("pointerdown", (e) => {
  hideTip();
  if (e.button !== 0 || e.target.closest(".node")) return;
  cancelAnimationFrame(tAnim);
  drag = { x: e.clientX, y: e.clientY, tx: T.x, ty: T.y };
  svg.setPointerCapture(e.pointerId);
  svg.classList.add("drag");
});
svg.addEventListener("pointermove", (e) => {
  if (!drag) return;
  T.x = drag.tx + e.clientX - drag.x; T.y = drag.ty + e.clientY - drag.y;
  applyT();
});
const endDrag = () => { drag = null; svg.classList.remove("drag"); };
svg.addEventListener("pointerup", endDrag);
svg.addEventListener("pointercancel", endDrag);
const zoomCenter = (f) => zoomAt(svg.clientWidth / 2, svg.clientHeight / 2, f);
$("#z-in").onclick = () => zoomCenter(1.25);
$("#z-out").onclick = () => zoomCenter(0.8);
$("#b-fit").onclick = () => fitView();
$("#b-exp").onclick = () => { collapsed.clear(); saveCollapsed(); render(); setTimeout(() => fitView(), 400); };
$("#b-col").onclick = () => {
  for (const n of nodes.values()) if (n.depth >= 1 && n.kids.length) collapsed.add(n.id);
  saveCollapsed(); render(); setTimeout(() => fitView(), 400);
};
const flip = (id, cls, key) => {
  const b = $(id);
  b.onclick = () => { const on = !b.classList.toggle("on"); svg.classList.toggle(cls, on); store.set(key, on); };
  if (store.get(key, false)) { b.classList.remove("on"); svg.classList.add(cls); }
};
flip("#b-lbl", "nolabels", "netgraph:nolabels");
flip("#b-ln", "nolinks", "netgraph:nolinks");
const themes = ["auto", "light", "dark"];
function setTheme(t) {
  if (t === "auto") delete document.documentElement.dataset.theme; else document.documentElement.dataset.theme = t;
  $("#b-theme").title = "Tema: " + t;
}
let theme = store.get("netgraph:theme", "auto");
setTheme(theme);
$("#b-theme").onclick = () => { theme = themes[(themes.indexOf(theme) + 1) % 3]; setTheme(theme); store.set("netgraph:theme", theme); };
const narrow = matchMedia("(max-width:860px)");
$("#b-side").onclick = () => {
  if (narrow.matches) document.body.classList.toggle("sideopen");
  else { document.body.classList.toggle("noside"); store.set("netgraph:noside", document.body.classList.contains("noside")); }
};
if (store.get("netgraph:noside", false)) document.body.classList.add("noside");

/* ---------------- ricerca ed evidenziazioni ---------------- */
function runSearch() {
  const q = search.q;
  if (!q) { search.hits = []; search.i = -1; $("#qn").textContent = ""; return; }
  search.hits = [...nodes.values()].filter((n) => n.type !== "root" && (
    n.name.toLowerCase().includes(q) || (n.info || "").toLowerCase().includes(q) ||
    n.fields.some((f) => String(f.v).toLowerCase().includes(q))));
  search.hits.slice(0, 300).forEach(expandTo);
  if (search.i >= search.hits.length) search.i = -1;
  $("#qn").textContent = search.hits.length ? (search.i >= 0 ? `${search.i + 1}/` : "") + search.hits.length : "0";
}
let qT = 0;
const qIn = $("#q");
qIn.addEventListener("input", () => {
  clearTimeout(qT);
  qT = setTimeout(() => {
    search.q = qIn.value.trim().toLowerCase(); search.i = -1;
    if (search.q) clearMark(false);
    runSearch(); render();
  }, 120);
});
qIn.addEventListener("keydown", (e) => {
  if (e.key === "Enter" && search.hits.length) {
    e.preventDefault();
    search.i = (search.i + (e.shiftKey ? -1 + search.hits.length : 1)) % search.hits.length;
    $("#qn").textContent = `${search.i + 1}/${search.hits.length}`;
    select(search.hits[search.i].id, { center: true, panel: true });
  } else if (e.key === "Escape") {
    qIn.value = ""; search.q = ""; runSearch(); render(); qIn.blur();
  }
});
function setMark(label, fn) {
  const ids = fn();
  if (!ids.length) return;
  qIn.value = ""; search.q = ""; runSearch();
  mark = { label, fn, ids: new Set(ids) };
  ids.forEach((id) => expandTo(nodes.get(id)));
  saveCollapsed();
  render();
  showMarkbar();
  centerOn(nodes.get(ids[0]));
}
function clearMark(re = true) { mark = null; showMarkbar(); if (re) classes(); }
function showMarkbar() {
  $("#markbar").hidden = !mark;
  if (mark) $("#marktxt").innerHTML = `Evidenziati: <b>${esc(mark.label)}</b> <span class="mut">(${mark.ids.size})</span>`;
}
$("#markx").onclick = () => clearMark();
const byType = (t) => () => [...nodes.values()].filter((n) => n.type === t).map((n) => n.id);
const byField = (t, k, v) => () => [...nodes.values()].filter((n) => n.type === t && n.fields.some((f) => f.k === k && f.v === v)).map((n) => n.id);
const byName = (t, name) => () => [...nodes.values()].filter((n) => n.type === t && n.name === name).map((n) => n.id);

/* ---------------- pannello laterale ---------------- */
function showTab(t) {
  document.querySelectorAll(".tabs button").forEach((b) => b.classList.toggle("on", b.dataset.tab === t));
  $("#p-node").hidden = t !== "node";
  $("#p-dash").hidden = t !== "dash";
}
document.querySelectorAll(".tabs button").forEach((b) => { b.onclick = () => showTab(b.dataset.tab); });

function renderPanel() {
  const n = nodes.get(selected) || byPath.get(cwd) || rootN;
  if (!n) return;
  const ty = G.types[n.type];
  const qp = shq(n.path);
  let h = `<div class="nd-head" style="--c:var(--t-${tk(n.type)})"><div class="nd-ic">${esc(icon(n))}</div>
    <div style="min-width:0"><div class="nd-name">${esc(n.name)}</div><div class="nd-type">${esc(ty ? ty.label : "Radice dell'infrastruttura")}</div></div></div>
    <div class="nd-path">${esc(n.path)}</div>`;
  if (n.info) h += `<div class="nd-info" style="--c:var(--t-${tk(n.type)})">${esc(n.info)}</div>`;
  const acts = [["＋ figlio", "ng mk ", "", n.path]];
  if (n.type !== "root") acts.push(["✎ modifica", `ng edit ${qp} `]);
  acts.push(["Aa rinomina", `ng rename ${qp} `]);
  if (n.type !== "root") acts.push(["⇄ sposta", `ng mv ${qp} `], ["↪ collega", `ng ln ${qp} `], ["⇆ tipo", `ng chtype ${qp} `]);
  acts.push(["⌨ inserisci", nodeValue(n), "", "", "Scrive nel terminale il valore del nodo (anche Ctrl+clic, Alt+clic o clic centrale sul nodo)"]);
  if (n.type !== "root") acts.push(["✕ elimina", `ng rm ${n.kids.length ? "-r " : ""}${qp}`, "danger"]);
  h += `<div class="acts">` + acts.map(([t, cmd, cls, cd, tt]) =>
    `<button class="act ${cls || ""}" data-ins="${esc(cmd)}"${cd ? ` data-cd="${esc(cd)}"` : ""} title="${esc(tt || cmd.trim())}">${t}</button>`).join("") + `</div>`;

  if (ty) {
    h += `<section><h3>Campi</h3>`;
    h += n.fields.length
      ? `<dl>` + n.fields.map((f) => `<dt>${esc(f.l)}</dt><dd class="${f.x ? "extra" : ""}"><span class="fv">${esc(f.v)}</span>${f.p ? '<span class="tag">riservato</span>' : ""}${f.x ? '<span class="tag">fuori schema</span>' : ""}</dd>`).join("") + `</dl>`
      : `<p class="mut" style="margin:0">Nessun campo compilato.</p>`;
    const missing = ty.fields.filter((f) => !n.fields.some((x) => x.k === f.k));
    if (missing.length) {
      h += `<p class="keys"><span class="mut">aggiungi:</span> ` + missing.map((f) =>
        `<code class="${f.req ? "req" : ""}" title="${f.choices.length ? esc(f.choices.join(" | ")) : ""}" data-ins="${esc(`ng edit ${qp} ${f.k}=`)}">${esc(f.k)}</code>`).join(" ") + `</p>`;
    }
    h += `</section>`;
  }
  if (n.xpar.length) {
    const par = (p, main) => `<div class="par"><button class="twinp${main ? " main" : ""}" data-sel="${esc(p.id)}">${main ? "▲" : "↪"} ${esc(p.path)}</button>` +
      (main ? "" : `<button class="ux" title="Togli il collegamento" data-ins="${esc("ng unlink " + shq((p.path === "/" ? "" : p.path) + "/" + n.name))}">✕</button>`) + `</div>`;
    h += `<section><h3>Genitori <span class="mut">${n.xpar.length + 1}</span></h3>` + par(n.parent, true) + n.xpar.map((p) => par(p, false)).join("") + `</section>`;
  }
  const kidsAll = [...n.kids.map((k) => ({ k, e: k.edge, l: false })), ...n.links.map((x) => ({ k: x.t, e: x.edge, l: true }))];
  if (kidsAll.length) {
    h += `<section><h3>Figli <span class="mut">${n.kids.length} diretti${n.links.length ? ` · ${n.links.length} collegati` : ""} · ${n.desc} in totale</span></h3><div class="kids">` +
      kidsAll.slice(0, 80).map(({ k, e, l }) => `<button class="kid${l ? " lnk" : ""}" data-sel="${esc(k.id)}" style="--c:var(--t-${tk(k.type)})"${l ? ` title="collegato · ${esc(k.path)}"` : ""}><span>${l ? "↪" : esc(icon(k))}</span>${esc(k.name)}${e ? ` <i>${esc(e)}</i>` : ""}</button>`).join("") +
      (kidsAll.length > 80 ? `<span class="mut">… altri ${kidsAll.length - 80}</span>` : "") + `</div></section>`;
  }
  if (n.twins.length) {
    h += `<section><h3>Presente anche in</h3>` + n.twins.map((t) => `<button class="twinp" data-sel="${esc(t.id)}">↔ ${esc(t.path)}</button>`).join("") + `</section>`;
  }
  if (n.type === "root") {
    h += `<section><h3>Come si usa</h3><div class="help">
      Clic su un nodo: lo seleziona e diventa la directory corrente di <code>ng</code>.<br>
      Ctrl+clic (⌘+clic), Alt+clic o clic centrale: scrive nel terminale il valore del nodo (IP, FQDN, porta, percorso).<br>
      Doppio clic o <code>+</code>/<code>−</code>: comprime/espande il ramo.<br>
      Trascina per spostarti, rotella per lo zoom, <code>F</code> adatta, <code>/</code> cerca.<br><br>
      Il terminale è la tua shell; i comandi del grafo hanno il prefisso <code>ng</code>
      (<code>ng</code> da solo apre la shell del grafo, Ctrl-D torna indietro). I campi si passano come <code>campo=valore</code>:<br>
      <code>ng mk Roma sede citta=Roma provincia=RM</code><br><code>ng mk web01 server servizio=nginx porta=443</code><br>
      <code>ng mk 10.0.10.14/24 ip assegnazione=statico</code><br><code>ng edit web01 versione=1.27</code><br><br>
      Valori per altri comandi: <code>ssh $(ng get web01 ip)</code>, <code>nmap -p $(ng get web01 nmap) …</code><br><br>
      Un nodo può avere più genitori: <code>ng ln &lt;nodo&gt; &lt;genitore&gt;</code> lo collega anche
      lì (tratteggio ↪), <code>ng unlink</code> toglie il collegamento.</div></section>`;
  } else {
    h += `<section><h3>Metadati</h3><dl><dt>id</dt><dd><code>${esc(n.id)}</code></dd><dt>creato</dt><dd>${esc((n.created || "").replace("T", " "))}</dd></dl></section>`;
  }
  $("#p-node").innerHTML = h;
}
$("#p-node").addEventListener("click", (e) => {
  const t = e.target.closest("[data-ins],[data-sel]");
  if (!t) return;
  if (t.dataset.sel) { select(t.dataset.sel, { center: true }); return; }
  if (t.dataset.cd) { setCwd(t.dataset.cd); classes(); }
  insertCmd(t.dataset.ins);
});

function renderDash() {
  const s = G.stats;
  const cnt = (k) => (s.by_type.find((t) => t.key === k) || {}).count || 0;
  const sec = (title, body) => `<section><h3>${title}</h3>${body || '<span class="mut">—</span>'}</section>`;
  let h = `<div class="kpis"><div><b>${s.total}</b><span>nodi</span></div><div><b>${cnt("host")}</b><span>host</span></div>
    <div><b>${cnt("server")}</b><span>server</span></div><div><b>${cnt("ip")}</b><span>IP</span></div></div>`;
  const mt = Math.max(1, ...s.by_type.map((t) => t.count));
  h += sec("Asset", s.by_type.map((t) =>
    `<button class="row" data-type="${t.key}" style="--c:var(--t-${t.key})" ${t.count ? "" : "disabled"}><span class="m">${esc(t.icon)}</span>
      <span class="l">${esc(t.plural)}</span><span class="bar"><i style="width:${(100 * t.count / mt).toFixed(1)}%"></i></span><b>${t.count}</b></button>`).join(""));
  const mn = Math.max(1, ...s.net.map((x) => x.n));
  h += sec("Rete", s.net.map((x) =>
    `<button class="row" data-net="${x.k}" style="--c:var(--t-rete)" ${x.n ? "" : "disabled"}><span class="m">◈</span><span class="l">${x.k}</span>
      <span class="bar"><i style="width:${(100 * x.n / mn).toFixed(1)}%"></i></span><b>${x.n}</b></button>`).join(""));
  h += sec("Servizi", s.services.map((x) =>
    `<button class="row" data-svc="${esc(x.k)}" style="--c:var(--t-server)"><span class="m">▲</span><span class="l">${esc(x.k)}</span><b>${x.n}</b></button>`).join(""));
  const mp = Math.max(1, ...s.ports.map((x) => x.n));
  h += sec("Porte", s.ports.map((x) =>
    `<button class="row" data-port="${esc(x.k)}" style="--c:var(--t-porta)"><span class="m">⊙</span><span class="l">${esc(x.k === "?" ? "(servizio ignoto)" : x.k)}</span>
      ${x.ext ? `<span class="tag" title="esposte a internet">${x.ext} ext</span>` : ""}<span class="bar"><i style="width:${(100 * x.n / mp).toFixed(1)}%"></i></span><b>${x.n}</b></button>`).join(""));
  h += sec("Software", s.software.map((x) =>
    `<button class="row" data-sw="${esc(x.k)}" style="--c:var(--t-software)"><span class="m">◇</span><span class="l">${esc(x.k)}</span>
      <span class="vers ${x.versions.length > 1 ? "multi" : ""}">${x.versions.slice(0, 3).map((v) => `<code>${esc(v)}</code>`).join("")}${x.versions.length > 3 ? "…" : ""}</span><b>×${x.n}</b></button>`).join(""));
  $("#p-dash").innerHTML = h;
}
$("#p-dash").addEventListener("click", (e) => {
  const b = e.target.closest("button.row");
  if (!b || b.disabled) return;
  const d = b.dataset;
  if (d.type) setMark(G.types[d.type].plural, byType(d.type));
  else if (d.net) setMark(d.net, byField("rete", "tipo", d.net));
  else if (d.svc) setMark("servizio " + d.svc, byField("server", "servizio", d.svc));
  else if (d.sw) setMark(d.sw, byName("software", d.sw));
  else if (d.port) setMark("porte " + d.port, d.port === "?"
    ? () => [...nodes.values()].filter((n) => n.type === "porta" && !n.fields.some((f) => f.k === "servizio")).map((n) => n.id)
    : byField("porta", "servizio", d.port));
});
function renderLegend() {
  $("#legend").innerHTML = Object.entries(G.types).map(([k, t]) =>
    `<button data-type="${k}" style="--c:var(--t-${k})" title="Evidenzia: ${esc(t.plural)}"><span>${esc(t.icon)}</span>${k}</button>`).join("");
}
$("#legend").addEventListener("click", (e) => {
  const b = e.target.closest("button");
  if (b) setMark(G.types[b.dataset.type].plural, byType(b.dataset.type));
});

/* ---------------- terminale unico: shell di sistema + comando ng ---------------- */
const term = $("#term");
function setCwd(path) {                     // cwd di 'ng' nel terminale della pagina (sessione "pty")
  if (path === cwd) return;
  cwd = path;
  api("/api/cwd", { path }).catch(() => {});
}
function insertCmd(text) {                  // scrive al cursore della shell, senza Invio
  if (term.classList.contains("min")) toggleTerm();
  if (!XT.term) return;
  if (!XTX || XT.dead) { xconnect(); setTimeout(() => insertCmd(text), 400); return; }
  xsend({ t: "i", d: text });
  XT.term.focus();
}
function nodeValue(n) {                     // ciò che serve di solito in un comando
  if (["ip", "dominio", "social"].includes(n.type)) return n.name;
  if (n.type === "porta") return n.name.split(":")[1];
  if (["host", "server", "rete"].includes(n.type)) {
    const out = [], seen = new Set(), st = [n];
    while (st.length) {
      const x = st.pop();
      if (seen.has(x)) continue;
      seen.add(x);
      if (x.type === "ip") out.push(x.name);
      st.push(...[...x.kids, ...x.links.map((l) => l.t)].reverse());
    }
    if (out.length) return [...new Set(out)].join(" ");
  }
  return shq(n.path);
}
function insertValue(id) { const n = nodes.get(id); if (n) insertCmd(nodeValue(n)); }
function toggleTerm() {
  const min = term.classList.toggle("min");
  $("#tmin").textContent = min ? "▴" : "▾";
  store.set("netgraph:termmin", min);
  if (!min) { setTimeout(xfit, 0); if (XT.term) XT.term.focus(); }
}
$("#tmin").onclick = toggleTerm;

/* ---------------- terminale di sistema: PTY via HTTP + xterm.js ---------------- */
const XT = { term: null, fit: null, dead: false, replay: false };
const xbox = $("#xterm");
function xmsg(t, cls) { xbox.innerHTML = `<div class="tl ${cls || "dim"}" style="padding:6px 2px;white-space:pre-wrap">${esc(t)}</div>`; }
function loadAsset(tag, url) {
  return new Promise((ok, ko) => {
    const e = document.createElement(tag);
    if (tag === "link") { e.rel = "stylesheet"; e.href = url; } else e.src = url;
    e.onload = ok; e.onerror = () => ko(new Error(url));
    document.head.appendChild(e);
  });
}
function xfit() {
  if (!XT.term || term.classList.contains("min") || !xbox.clientWidth || !xbox.clientHeight) return;
  try { XT.fit.fit(); } catch (e) { /* layout non pronto */ }
}
/* Trasporto HTTP: l'output arriva con richieste long-poll, l'input con POST in ordine
   e accorpati. Stesso canale del resto della pagina. */
function xstatus(t) { $("#srun").textContent = t; }
let XTX = null;                  // { send(o), close() }
let XTGEN = 0;
function xsend(o) { if (XTX) XTX.send(o); }
function xonText(m) {
  if ("replay" in m) {
    if (m.replay) XT.replay = true;
    else XT.term.write("", () => { XT.replay = false; });   // dopo che xterm ha elaborato tutto
    return;
  }
  if ("exit" in m) {
    XT.dead = true;
    XT.term.write(`\r\n\x1b[2m[shell terminata${m.exit != null ? " (exit " + m.exit + ")" : ""} — premi un tasto per aprirne un'altra]\x1b[0m\r\n`);
  } else if (m.error) { XT.dead = true; XT.term.write(`\r\n\x1b[31m${m.error}\x1b[0m\r\n`); xstatus("● errore: vedi sopra"); }
}
function xready() {
  XT.term.reset();
  xstatus("");
  xfit();
  xsend({ t: "r", c: XT.term.cols, r: XT.term.rows });
}
function xlost(why) {
  XTX = null;
  if (!XT.dead) xstatus(`● disconnesso${why ? ": " + why : ""} · premi un tasto o “riconnetti”`);
}
function xconnect() {
  if (XTX) XTX.close();
  XTX = null;
  XT.dead = false;
  xconnectHttp(++XTGEN);
}
async function xconnectHttp(gen) {
  let r;
  try { r = await api("/api/pty/open", {}); } catch (e) { if (gen === XTGEN) xlost("server non raggiungibile"); return; }
  if (gen !== XTGEN) { api("/api/pty/close", { id: r.id }).catch(() => {}); return; }
  if (r.error) { xonText({ error: r.error }); XTX = null; return; }
  const id = r.id;
  let pend = "", busy = false;
  const flush = async () => {                        // input in ordine, accorpato, a pezzi ≤ 32 KB
    busy = true;
    while (pend && gen === XTGEN) {
      const d = pend.slice(0, 32768); pend = pend.slice(d.length);
      try { await api("/api/pty/write", { id, d }); } catch (e) { pend = ""; }
    }
    busy = false;
  };
  XTX = {
    send: (o) => {
      if (o.t === "i") { pend += o.d; if (!busy) flush(); }
      else api("/api/pty/resize", { id, c: o.c, r: o.r }).catch(() => {});
    },
    close: () => { XTGEN++; api("/api/pty/close", { id }).catch(() => {}); },
  };
  xready();
  while (gen === XTGEN) {
    let d;
    try { d = await api(`/api/pty/read?id=${id}`); } catch (e) { if (gen === XTGEN) xlost("server non raggiungibile"); return; }
    if (gen !== XTGEN) return;
    for (const m of d.msgs) {
      if (m.b !== undefined) XT.term.write(Uint8Array.from(atob(m.b), (ch) => ch.charCodeAt(0)));
      else xonText(m.j);
    }
    if (d.closed) { xlost(""); return; }
  }
}
async function sInit() {
  let info;
  try { info = await api("/api/pty/info"); } catch (e) { setTimeout(sInit, 2000); return; }
  if (!info.enabled) { xmsg("terminale disattivato (avviato con --no-terminal o sistema senza PTY).\nI comandi del grafo funzionano da qualsiasi terminale locale: netgraph.py --ng <comando>"); return; }
  xmsg("caricamento di xterm.js…");
  try {
    await loadAsset("link", "/vendor/xterm.css");
    await loadAsset("script", "/vendor/xterm.js");
    await loadAsset("script", "/vendor/addon-fit.js");
  } catch (e) {
    xmsg("impossibile caricare xterm.js. Al primo avvio netgraph lo scarica da registry.npmjs.org " +
         "(serve internet una sola volta), poi resta in ~/.cache/netgraph/. Il motivo è nel terminale di netgraph.", "err");
    return;
  }
  xbox.replaceChildren();
  XT.term = new Terminal({
    fontFamily: MONO, fontSize: 12.5, cursorBlink: true, scrollback: 10000,
    theme: { background: "#090d19", foreground: "#d5dbef", cursor: "#7ee787", cursorAccent: "#090d19", selectionBackground: "#2b3a66" },
  });
  XT.fit = new FitAddon.FitAddon();
  XT.term.loadAddon(XT.fit);
  XT.term.open(xbox);
  XT.term.attachCustomKeyEventHandler((e) => {
    if (e.type !== "keydown") return true;
    if (e.ctrlKey && e.shiftKey && e.code === "KeyC") {          // Ctrl+Shift+C copia (Ctrl+C resta SIGINT)
      const sel = XT.term.getSelection();
      if (sel) navigator.clipboard.writeText(sel).catch(() => {});
      return false;
    }
    if (e.ctrlKey && e.key === "`") return false;                 // scorciatoia della pagina
    return true;
  });
  XT.term.onData((d) => {
    if (XT.replay) return;                                        // risposte automatiche al replay
    if (!XTX || XT.dead) { xconnect(); return; }
    xsend({ t: "i", d });
  });
  XT.term.onResize(({ cols, rows }) => xsend({ t: "r", c: cols, r: rows }));
  new ResizeObserver(() => xfit()).observe(xbox);
  $("#sreconnect").onclick = () => { xconnect(); XT.term.focus(); };
  xconnect();
  if (!term.classList.contains("min")) XT.term.focus();
}
if (store.get("netgraph:termmin", false)) { term.classList.add("min"); $("#tmin").textContent = "▴"; }
const th = store.get("netgraph:th", null);
if (th) document.body.style.setProperty("--th", th + "px");
const grip = $("#grip");
grip.addEventListener("pointerdown", (e) => {
  grip.setPointerCapture(e.pointerId);
  term.classList.remove("min");
  const mv = (ev) => {
    const h = clamp(window.innerHeight - ev.clientY, 110, window.innerHeight * 0.8);
    document.body.style.setProperty("--th", h + "px");
    store.set("netgraph:th", Math.round(h));
  };
  const up = () => { grip.removeEventListener("pointermove", mv); grip.removeEventListener("pointerup", up); };
  grip.addEventListener("pointermove", mv);
  grip.addEventListener("pointerup", up);
});

document.addEventListener("keydown", (e) => {
  const typing = e.target.matches("input,textarea");
  if (e.key === "`" && (e.ctrlKey || !typing)) { e.preventDefault(); toggleTerm(); return; }
  if (typing) return;
  if (e.key === "/") { e.preventDefault(); qIn.focus(); }
  else if (e.key === "f" || e.key === "F") fitView();
  else if (e.key === "+" || e.key === "=") zoomCenter(1.25);
  else if (e.key === "-") zoomCenter(0.8);
  else if (e.key === "Escape") { clearMark(); if (search.q) { qIn.value = ""; search.q = ""; runSearch(); render(); } }
});

/* ---------------- sincronizzazione col server ---------------- */
function setLive(on) {
  const l = $("#live");
  l.classList.toggle("off", !on);
  l.querySelector("span").textContent = on ? "live" : "offline";
}
async function doRefresh() {
  const data = await api("/api/graph");
  const first = !G;
  G = data; version = data.version;
  if (first) {
    cwd = data.cwd || "/"; cseq = data.cseq;
    const saved = store.get(ckey(), null);
    collapsed = new Set(saved || []);
    renderLegend();
  }
  const fresh = ingest(data);
  if (first && !store.get(ckey(), null) && nodes.size > 220) {
    for (const n of nodes.values()) if (n.depth >= 2 && n.kids.length) collapsed.add(n.id);
  }
  fresh.forEach((id) => expandTo(nodes.get(id)));
  if (fresh.length) saveCollapsed();
  if (selected && !nodes.has(selected)) selected = null;
  if (!byPath.has(cwd)) cwd = "/";
  if (mark) { mark.ids = new Set(mark.fn()); if (!mark.ids.size) mark = null; showMarkbar(); }
  if (search.q) runSearch();
  $("#title").textContent = rootN.name;
  $("#meta").textContent = `${data.file} · ${data.stats.total} nodi`;
  document.title = `${rootN.name} · netgraph`;
  render(!first);
  if (first) fitView(false);
  flash(fresh);
  if (fresh.length === 1) { selected = fresh[0]; centerOn(nodes.get(fresh[0])); classes(); }
  renderPanel();
  renderDash();
}
let rf = null, rfAgain = false;
function refresh() {
  if (rf) { rfAgain = true; return rf; }
  rf = (async () => {
    try { do { rfAgain = false; await doRefresh(); } while (rfAgain); }
    finally { rf = null; }
  })();
  return rf;
}
async function watch() {
  for (;;) {
    try {
      const r = await api("/api/wait?v=" + encodeURIComponent(version) + "&c=" + encodeURIComponent(cseq));
      setLive(true);
      cseq = r.cseq;
      if (String(r.version) !== String(version)) await refresh();
      if (r.cwd !== cwd) {                  // 'ng cd' nel terminale: il grafo segue
        cwd = r.cwd;
        const n = byPath.get(cwd);
        if (n) select(n.id, { center: true, setCwd: false }); else classes();
      }
    } catch (e) { setLive(false); await sleep(2000); }
  }
}
window.addEventListener("resize", () => { if (!vis.length) return; clearTimeout(window._rz); window._rz = setTimeout(() => centerOn(nodes.get(selected) || rootN), 200); });

(async function boot() {
  for (;;) {
    try { await refresh(); setLive(true); break; } catch (e) { setLive(false); await sleep(1500); }
  }
  watch();
  sInit();
})();
})();
</script>
</body>
</html>
"""


# --------------------------------------------------------------------------- #
# Terminale di sistema: PTY condiviso via HTTP long-poll, xterm.js in cache
# --------------------------------------------------------------------------- #
XTERM_PKGS = {   # url, sha256 del .tgz, {file servito: percorso nel pacchetto}
    "xterm": ("https://registry.npmjs.org/@xterm/xterm/-/xterm-6.0.0.tgz",
              "908e66e04af6c8dc6b00dd3b54de088e2e81e5ed866284fd6c2fb3c2d1c7a3f6",
              {"xterm.js": "package/lib/xterm.js", "xterm.css": "package/css/xterm.css"}),
    "fit": ("https://registry.npmjs.org/@xterm/addon-fit/-/addon-fit-0.11.0.tgz",
            "26003b4517a132b64e4ff228fd88a5fda3fff5e606c76093f6dcff772e9ecec0",
            {"addon-fit.js": "package/lib/addon-fit.js"}),
}
VENDOR_DIR = os.path.join(os.environ.get("XDG_CACHE_HOME") or os.path.expanduser("~/.cache"),
                          "netgraph", "xterm-6.0.0")
VENDOR_TYPES = {".js": "text/javascript; charset=utf-8", ".css": "text/css; charset=utf-8"}
_vendor_lock = threading.Lock()


def vendor_file(name: str) -> bytes:
    """File di xterm.js dalla cache; al primo uso scarica il pacchetto e verifica lo SHA-256.
    Senza internet si possono copiare a mano i file in VENDOR_DIR."""
    pkg = next((v for v in XTERM_PKGS.values() if name in v[2]), None)
    if pkg is None:
        raise KeyError(name)
    target = os.path.join(VENDOR_DIR, name)
    with _vendor_lock:
        if not os.path.exists(target):
            url, sha, files = pkg
            with urllib.request.urlopen(url, timeout=30) as r:
                data = r.read(10_000_000)
            if hashlib.sha256(data).hexdigest() != sha:
                raise ValueError(f"SHA-256 non corrispondente per {url}")
            os.makedirs(VENDOR_DIR, exist_ok=True)
            with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as tf:
                for out, member in files.items():
                    fh = tf.extractfile(member)
                    if fh is None:
                        raise ValueError(f"{member} mancante in {url}")
                    tmp = os.path.join(VENDOR_DIR, out + ".tmp")
                    with open(tmp, "wb") as w:
                        w.write(fh.read())
                    os.replace(tmp, os.path.join(VENDOR_DIR, out))
            log(f"{url.rsplit('/', 1)[1]} verificato e salvato in {VENDOR_DIR}")
        with open(target, "rb") as fh:
            return fh.read()


def log(msg: str) -> None:
    """Riga datata nel terminale da cui è stato avviato netgraph."""
    print(c(f"{dt.datetime.now():%H:%M:%S} ", "2") + msg, file=sys.stderr, flush=True)


class PtySession:
    """Un terminale per server, condiviso tra le schede; sopravvive al ricaricamento della
    pagina (al collegamento viene rimandato l'output recente). Se la shell termina, la
    successiva connessione ne avvia un'altra."""
    BACKLOG = 256 * 1024

    def __init__(self) -> None:
        self.lock = threading.Lock()
        self.pid: int | None = None
        self.fd: int | None = None
        self.backlog = bytearray()
        self.clients: set[PollConn] = set()
        self.cwd = os.getcwd()
        self.shell = os.environ.get("SHELL") or shutil.which("bash") or "/bin/sh"
        self.ng_env: dict[str, str] = {}        # URL e token del server, impostati da main()

    def _spawn(self) -> None:                   # con self.lock acquisito
        env = dict(os.environ, TERM="xterm-256color", COLORTERM="truecolor", **self.ng_env)
        argv = [self.shell]
        with contextlib.suppress(OSError):      # senza rc la shell parte comunque, solo senza 'ng'
            argv, env = shell_with_ng(self.shell, env)
        pid, fd = pty.fork()                    # type: ignore[union-attr]
        if pid == 0:                            # figlio: solo exec
            try:
                os.chdir(self.cwd)
            except OSError:
                pass
            try:
                os.execvpe(argv[0], argv, env)
            finally:
                os._exit(127)
        self.pid, self.fd, self.backlog = pid, fd, bytearray()
        log(f"shell {self.shell} avviata (pid {pid}) in {self.cwd}")
        threading.Thread(target=self._pump, args=(pid, fd), daemon=True).start()

    def _pump(self, pid: int, fd: int) -> None:
        while True:
            try:
                data = os.read(fd, 65536)
            except OSError:                     # EIO: la shell ha chiuso il terminale
                data = b""
            if not data:
                break
            with self.lock:
                self.backlog += data
                if len(self.backlog) > self.BACKLOG:
                    cut = len(self.backlog) - self.BACKLOG
                    nl = self.backlog.find(b"\n", cut)
                    del self.backlog[: nl + 1 if nl >= 0 else cut]
                clients = list(self.clients)
            for cl in clients:
                cl.send_bin(data)
        code = None
        with contextlib.suppress(ChildProcessError):
            code = os.waitstatus_to_exitcode(os.waitpid(pid, 0)[1])
        with contextlib.suppress(OSError):
            os.close(fd)
        how = f"segnale {signal.Signals(-code).name}" if code is not None and code < 0 else f"exit {code}"
        log(f"shell pid {pid} terminata ({how})")
        with self.lock:
            if self.pid == pid:
                self.pid = self.fd = None
            clients = list(self.clients)
        for cl in clients:
            cl.send_text(json.dumps({"exit": code}))
            cl.close()

    def attach(self, cl: PollConn) -> None:
        with self.lock:
            if self.pid is None:
                self._spawn()
            if self.backlog:                    # sotto lock: niente output perso o duplicato
                # il client ignora le risposte di xterm.js alle interrogazioni contenute
                # nell'output rimandato (DA, colori…): finirebbero nella shell come input
                cl.send_text('{"replay": true}')
                cl.send_bin(bytes(self.backlog))
                cl.send_text('{"replay": false}')
            self.clients.add(cl)

    def detach(self, cl: PollConn) -> None:
        with self.lock:
            self.clients.discard(cl)

    def write(self, data: bytes) -> None:
        fd = self.fd
        while fd is not None and data:
            try:
                n = os.write(fd, data)
            except OSError:
                return
            data = data[n:]

    def resize(self, cols: int, rows: int) -> None:
        fd = self.fd
        if fd is not None and 0 < cols < 1000 and 0 < rows < 1000:
            with contextlib.suppress(OSError):
                fcntl.ioctl(fd, termios.TIOCSWINSZ, struct.pack("HHHH", rows, cols, 0, 0))

    def shutdown(self) -> None:
        pid = self.pid
        if pid:
            with contextlib.suppress(ProcessLookupError, PermissionError):
                os.killpg(pid, signal.SIGHUP)


PTY: PtySession | None = None

# funzione 'ng' e completamento: caricati dopo gli rc dell'utente, senza modificarli
NG_BASH = r'''[ -f ~/.bashrc ] && . ~/.bashrc
ng() { "$NETGRAPH_PYTHON" "$NETGRAPH_PY" --ng "$@"; }
_ng_complete() {
  local IFS=$'\n'
  COMPREPLY=($("$NETGRAPH_PYTHON" "$NETGRAPH_PY" --ng-complete "${COMP_LINE:0:COMP_POINT}" \
               "${COMP_WORDS[COMP_CWORD]}" 2>/dev/null))
  [[ ${#COMPREPLY[@]} -eq 1 && ${COMPREPLY[0]} == */ ]] && compopt -o nospace
}
complete -F _ng_complete ng
'''
NG_ZSHENV = r'''_ng_zd=$ZDOTDIR
ZDOTDIR=${NG_ORIG_ZDOTDIR:-$HOME}
[ -f "$ZDOTDIR/.zshenv" ] && . "$ZDOTDIR/.zshenv"
NG_ORIG_ZDOTDIR=$ZDOTDIR
ZDOTDIR=$_ng_zd
'''
NG_ZSHRC = r'''ZDOTDIR=$NG_ORIG_ZDOTDIR
[ -f "$ZDOTDIR/.zshrc" ] && . "$ZDOTDIR/.zshrc"
[[ -n $NG_ZDOTDIR_UNSET && $ZDOTDIR == $NG_ORIG_ZDOTDIR ]] && unset ZDOTDIR
unset NG_ORIG_ZDOTDIR NG_ZDOTDIR_UNSET _ng_zd
ng() { "$NETGRAPH_PYTHON" "$NETGRAPH_PY" --ng "$@"; }
_ng() {
  local -a c; local x
  c=("${(@f)$("$NETGRAPH_PYTHON" "$NETGRAPH_PY" --ng-complete "${BUFFER[1,CURSOR]}" "$PREFIX" 2>/dev/null)}")
  for x in $c; do
    [[ -z $x ]] && continue
    if [[ $x == */ ]]; then compadd -Q -S '' -- "$x"; else compadd -Q -- "$x"; fi
  done
}
(( $+functions[compdef] )) && compdef _ng ng
'''


def shell_with_ng(shell: str, env: dict[str, str]) -> tuple[list[str], dict[str, str]]:
    """argv ed env per avviare la shell dell'utente con 'ng' già definito (bash, zsh).
    Altre shell: solo le variabili NETGRAPH_*, 'ng' va definito a mano."""
    d = os.path.join(InstanceLock.private_dir(), "shell")
    os.makedirs(d, mode=0o700, exist_ok=True)

    def put(name: str, text: str) -> str:
        f = os.path.join(d, name)
        tmp = f + ".tmp"
        with open(tmp, "w", encoding="utf-8") as w:
            w.write(text)
        os.replace(tmp, f)
        return f

    kind = os.path.basename(shell)
    if kind == "bash":
        return [shell, "--rcfile", put("bashrc", NG_BASH)], env
    if kind == "zsh":
        put(".zshenv", NG_ZSHENV)
        put(".zshrc", NG_ZSHRC)
        orig = env.get("ZDOTDIR")
        env = dict(env, ZDOTDIR=d, NG_ORIG_ZDOTDIR=orig or env.get("HOME", ""))
        if orig is None:
            env["NG_ZDOTDIR_UNSET"] = "1"
        return [shell], env
    return [shell], env


class PollConn:
    """Una pagina collegata al terminale. L'output della shell si accoda e il browser lo
    ritira con richieste long-poll; l'input arriva con POST. Solo HTTP normale, lo stesso
    canale del resto della pagina: niente WebSocket, che estensioni, proxy o antivirus
    possono bloccare."""
    IDLE = 60                                   # s senza letture: sessione abbandonata

    def __init__(self) -> None:
        self.id = secrets.token_hex(8)
        self.q: list[dict] = []
        self.cond = threading.Condition()
        self.closed = False
        self.seen = time.monotonic()

    def send_bin(self, data: bytes) -> None:
        with self.cond:
            if self.q and "b" in self.q[-1] and len(self.q[-1]["raw"]) < 262144:
                self.q[-1]["raw"] += data         # accorpa i pezzi consecutivi
            else:
                self.q.append({"b": True, "raw": data})
            self.cond.notify_all()

    def send_text(self, text: str) -> None:
        with self.cond:
            self.q.append({"j": json.loads(text)})
            self.cond.notify_all()

    def close(self) -> None:
        with self.cond:
            self.closed = True
            self.cond.notify_all()

    def take(self, timeout: float) -> tuple[list[dict], bool]:
        with self.cond:
            self.cond.wait_for(lambda: self.q or self.closed, timeout)
            out, self.q = self.q, []
            self.seen = time.monotonic()
            done = self.closed and not self.q
        msgs = [{"b": base64.b64encode(bytes(m["raw"])).decode()} if "b" in m else m for m in out]
        for m in out:
            if "raw" in m:
                m["raw"] = b""
        return msgs, done


POLLS: dict[str, PollConn] = {}
_polls_lock = threading.Lock()


def poll_reap() -> None:
    now = time.monotonic()
    with _polls_lock:
        dead = [k for k, pc in POLLS.items() if pc.closed or now - pc.seen > PollConn.IDLE]
        gone = [POLLS.pop(k) for k in dead]
    for pc in gone:
        if PTY:
            PTY.detach(pc)


# --------------------------------------------------------------------------- #
# Vista web: server
# --------------------------------------------------------------------------- #
class WebServer:
    def __init__(self, root: Node, path: str, port: int, bind: str = "127.0.0.1"):
        self.root, self.path = root, path
        self.bind = bind
        self.loopback_only = bind in ("127.0.0.1", "::1", "localhost")
        self.token = secrets.token_urlsafe(18)
        handler = self._handler()
        last: OSError | None = None
        for p in [port, *range(port + 1, port + 20), 0]:
            try:
                self.httpd = ThreadingHTTPServer((bind, p), handler)
                break
            except OSError as e:
                last = e
        else:
            raise last  # type: ignore[misc]
        self.httpd.daemon_threads = True
        self.port = self.httpd.server_address[1]
        self.hosts = {f"127.0.0.1:{self.port}", f"localhost:{self.port}"}
        self.url = f"http://127.0.0.1:{self.port}/?k={self.token}"

    # --- operazioni ---------------------------------------------------------
    def graph(self) -> dict:
        with HUB.hold(timeout=10):
            return {"version": HUB.version, "file": os.path.basename(self.path),
                    "tree": node_json(self.root), "stats": stats_json(self.root),
                    "types": types_json(), "cwd": HUB.get_cwd("pty"), "cseq": HUB.cseq}

    def run(self, body: dict) -> dict:
        """Esegue una riga per un terminale. 'session' identifica il terminale (la sua cwd
        nel grafo resta sul server tra un comando e l'altro); 'cwd' esplicita la sostituisce."""
        line = str(body.get("line", ""))[:4000]
        session = str(body.get("session", ""))[:100]
        try:
            cols = int(body.get("cols", 120))
        except (TypeError, ValueError):
            cols = 120
        start = str(body["cwd"]) if "cwd" in body else HUB.get_cwd(session)
        buf, ebuf = io.StringIO(), io.StringIO()
        _tls.color, _tls.cols = bool(body.get("color", True)), max(40, min(cols, 300))
        try:
            sh = Shell(self.root, self.path, stdout=buf, stderr=ebuf, start_path=start)
            sh.onecmd(line)
            if session:
                HUB.set_cwd(session, sh.cwd.path)
            return {"out": buf.getvalue(), "err": ebuf.getvalue(), "ok": sh.ok,
                    "cwd": sh.cwd.path, "version": HUB.version}
        finally:
            _tls.color = _tls.cols = None

    def complete(self, body: dict) -> dict:
        line = str(body.get("line", ""))[:1000]
        text = re.search(r"(\S*)$", line).group(1)  # type: ignore[union-attr]
        beg = len(line) - len(text)
        items: list[dict] = []
        try:
            with HUB.hold(timeout=3):
                sh = Shell(self.root, self.path, stdout=io.StringIO())
                try:
                    sh.cwd = sh.resolve(str(body["cwd"]) if "cwd" in body
                                        else HUB.get_cwd(str(body.get("session", ""))))
                except ShellError:
                    pass
                if not line[:beg].strip():
                    names = sorted({n[3:] for n in sh.get_names()
                                    if n.startswith("do_")
                                    and n[3:].startswith(text)})
                    items = [{"t": n, "d": False} for n in names]
                else:
                    fn = getattr(sh, "complete_" + line.split()[0], None)
                    for t in (fn(text, line, beg, len(line)) if fn else []):
                        try:
                            d = bool(sh.resolve(t).children) and fn != sh.complete_mk
                        except ShellError:
                            d = False
                        items.append({"t": t, "d": d})
        except Busy:
            pass
        return {"items": items[:200]}

    # --- HTTP ---------------------------------------------------------------
    def _handler(self) -> type:
        srv = self

        class Handler(BaseHTTPRequestHandler):
            server_version = "netgraph"
            sys_version = ""

            def log_message(self, *args: object) -> None:   # niente rumore nella shell
                pass

            def _send(self, code: int, body: object, ctype: str = "application/json; charset=utf-8") -> None:
                data = body if isinstance(body, bytes) else json.dumps(body, ensure_ascii=False).encode()
                try:
                    self.send_response(code)
                    self.send_header("Content-Type", ctype)
                    self.send_header("Content-Length", str(len(data)))
                    self.send_header("Cache-Control", "no-store")
                    self.send_header("X-Content-Type-Options", "nosniff")
                    self.send_header("Referrer-Policy", "no-referrer")
                    if ctype.startswith("text/html"):
                        self.send_header("Content-Security-Policy",
                                         "default-src 'none'; script-src 'self' 'unsafe-inline'; "
                                         "style-src 'self' 'unsafe-inline'; connect-src 'self'; "
                                         "img-src 'self' data:; font-src 'self'; frame-ancestors 'none'")
                    self.end_headers()
                    self.wfile.write(data)
                except (BrokenPipeError, ConnectionResetError):
                    pass

            def _guard(self, need_token: bool = True) -> bool:
                # Solo connessioni dalla macchina stessa. Il server ascolta comunque solo su
                # 127.0.0.1, questo è un secondo controllo nel caso il bind venga cambiato.
                # (con --docker, cioè bind non loopback, il client appare con l'IP del
                # gateway del bridge: il controllo è delegato alla pubblicazione della porta.)
                if srv.loopback_only and self.client_address[0] not in (
                        "127.0.0.1", "::1", "::ffff:127.0.0.1"):
                    self._send(403, {"error": "solo connessioni locali"})
                    return False
                # Host fisso: blocca il DNS rebinding. Token: blocca altre pagine/utenti.
                host = self.headers.get("Host", "")
                if not srv.loopback_only:       # porta pubblicata da Docker: può differire da quella interna
                    host = re.sub(r":\d+$", "", host).strip("[]")
                    ok = host == "localhost"
                    if not ok:
                        with contextlib.suppress(ValueError):   # solo IP letterali, mai altri nomi DNS
                            ipaddress.ip_address(host)
                            ok = True
                else:
                    ok = host in srv.hosts
                if not ok:
                    self._send(403, {"error": "host non ammesso"})
                    return False
                if need_token and not secrets.compare_digest(
                        self.headers.get("X-Netgraph-Token", ""), srv.token):
                    self._send(403, {"error": "token mancante o errato"})
                    return False
                return True

            def do_GET(self) -> None:
                u = urlparse(self.path)
                if u.path == "/":
                    if not self._guard(need_token=False):
                        return
                    k = parse_qs(u.query).get("k", [""])[0]
                    if not secrets.compare_digest(k, srv.token):
                        self._send(403, "Apri l'URL completo stampato da netgraph nel terminale.".encode(),
                                   "text/plain; charset=utf-8")
                        return
                    self._send(200, PAGE.replace("__TOKEN__", srv.token).encode(),
                               "text/html; charset=utf-8")
                    return
                if u.path.startswith("/vendor/"):         # librerie pubbliche: niente token
                    if not self._guard(need_token=False):
                        return
                    name = u.path[len("/vendor/"):]
                    try:
                        data = vendor_file(name)
                    except KeyError:
                        self._send(404, {"error": "non trovato"})
                    except Exception as e:              # rete assente, hash errato…
                        log(f"xterm.js non disponibile: {e!r}")
                        self._send(502, {"error": str(e)})
                    else:
                        self._send(200, data, VENDOR_TYPES[os.path.splitext(name)[1]])
                    return
                if not self._guard():
                    return
                try:
                    if u.path == "/api/graph":
                        self._send(200, srv.graph())
                    elif u.path == "/api/wait":
                        q = parse_qs(u.query)
                        v, cs = HUB.wait(q.get("v", [""])[0], q.get("c", [""])[0], 25)
                        self._send(200, {"version": v, "cseq": cs, "cwd": HUB.get_cwd("pty")})
                    elif u.path == "/api/pty/info":
                        self._send(200, {"enabled": PTY is not None})
                    elif u.path == "/api/pty/read":
                        pc = POLLS.get(parse_qs(u.query).get("id", [""])[0])
                        if pc is None:
                            self._send(200, {"msgs": [], "closed": True})
                        else:
                            msgs, done = pc.take(20)
                            if done:
                                poll_reap()
                            self._send(200, {"msgs": msgs, "closed": done})
                    else:
                        self._send(404, {"error": "non trovato"})
                except Busy:
                    self._send(503, {"error": "occupato"})

            def do_POST(self) -> None:
                if not self._guard():
                    return
                try:
                    n = int(self.headers.get("Content-Length") or 0)
                except ValueError:
                    n = -1
                if not 0 <= n <= 65536:
                    self._send(413, {"error": "richiesta troppo grande"})
                    return
                try:
                    body = json.loads(self.rfile.read(n) or b"{}")
                    if not isinstance(body, dict):
                        raise ValueError
                except ValueError:
                    self._send(400, {"error": "JSON non valido"})
                    return
                path = urlparse(self.path).path
                if path == "/api/cmd":
                    self._send(200, srv.run(body))
                elif path == "/api/complete":
                    self._send(200, srv.complete(body))
                elif path == "/api/cwd":                  # clic su un nodo: cwd del terminale
                    HUB.set_cwd("pty", str(body.get("path", "/"))[:2000])
                    self._send(200, {"ok": True})
                elif path.startswith("/api/pty/") and PTY is None:
                    self._send(403, {"error": "terminale di sistema disattivato"})
                elif path == "/api/pty/open":
                    poll_reap()
                    pc = PollConn()
                    try:
                        PTY.attach(pc)  # type: ignore[union-attr]
                    except Exception as e:
                        log(f"impossibile avviare la shell {PTY.shell!r}: {e!r}")  # type: ignore[union-attr]
                        self._send(200, {"error": f"impossibile avviare la shell: {e}"})
                        return
                    with _polls_lock:
                        POLLS[pc.id] = pc
                    self._send(200, {"id": pc.id})
                elif path in ("/api/pty/write", "/api/pty/resize", "/api/pty/close"):
                    pc = POLLS.get(str(body.get("id", "")))
                    if pc is None:
                        self._send(200, {"ok": False})
                        return
                    if path == "/api/pty/write":
                        PTY.write(str(body.get("d", "")).encode())  # type: ignore[union-attr]
                    elif path == "/api/pty/resize":
                        try:
                            PTY.resize(int(body.get("c", 0)), int(body.get("r", 0)))  # type: ignore[union-attr]
                        except (TypeError, ValueError):
                            pass
                    else:
                        pc.close()
                        poll_reap()
                    self._send(200, {"ok": True})

                else:
                    self._send(404, {"error": "non trovato"})

        return Handler


# --------------------------------------------------------------------------- #
# Avvio: un solo netgraph per file (lock), web o shell in primo piano
# --------------------------------------------------------------------------- #
class InstanceLock:
    """flock su un file in $XDG_RUNTIME_DIR legato al percorso dell'XML: si libera da
    solo anche se il processo muore. Su sistemi senza fcntl non blocca nulla."""

    def __init__(self, path: str) -> None:
        h = hashlib.sha1(path.encode()).hexdigest()[:16]
        self.file = os.path.join(self.private_dir(), f"netgraph-{h}.lock")
        self.fh = None

    @staticmethod
    def private_dir() -> str:
        """Cartella leggibile solo dall'utente: il lock contiene l'URL con il token.
        $XDG_RUNTIME_DIR se è nostra e privata, altrimenti ~/.cache/netgraph/run (0700);
        mai /tmp, dove un altro utente potrebbe creare il file in anticipo."""
        rt = os.environ.get("XDG_RUNTIME_DIR")
        if rt and hasattr(os, "getuid"):
            with contextlib.suppress(OSError):
                st = os.stat(rt)
                if st.st_uid == os.getuid() and not st.st_mode & 0o077:
                    return rt
        d = os.path.join(os.environ.get("XDG_CACHE_HOME") or os.path.expanduser("~/.cache"),
                         "netgraph", "run")
        os.makedirs(d, mode=0o700, exist_ok=True)
        with contextlib.suppress(OSError):
            os.chmod(d, 0o700)
        return d

    def acquire(self) -> dict | None:
        """None se acquisito, altrimenti le informazioni su chi lo tiene."""
        if fcntl is None:
            return None
        fd = os.open(self.file, os.O_RDWR | os.O_CREAT | getattr(os, "O_NOFOLLOW", 0), 0o600)
        st = os.fstat(fd)
        if st.st_uid != os.getuid() or st.st_mode & 0o077:
            os.close(fd)
            sys.exit(f"{self.file}: file di lock non privato o di un altro utente, rifiuto di usarlo")
        fh = os.fdopen(fd, "r+", encoding="utf-8")
        try:
            fcntl.flock(fh, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError:
            try:
                info = json.loads(fh.read() or "{}")
            except ValueError:
                info = {}
            fh.close()
            return info or {"pid": "?"}
        self.fh = fh
        self.update()
        return None

    def update(self, **info: object) -> None:
        if self.fh:
            self.fh.seek(0)
            self.fh.truncate()
            json.dump({"pid": os.getpid(), **info}, self.fh)
            self.fh.flush()

    def release(self) -> None:
        if self.fh:
            with contextlib.suppress(OSError):
                os.remove(self.file)
            self.fh.close()
            self.fh = None


# --------------------------------------------------------------------------- #
# Client 'ng': comandi del grafo da qualsiasi terminale, verso il netgraph in esecuzione
# --------------------------------------------------------------------------- #
class NgClient:
    """Trova il server (variabili NETGRAPH_* nel terminale della pagina, altrimenti i file
    di lock privati dell'utente) e gli manda i comandi. Ogni terminale ha la sua cwd nel
    grafo, tenuta dal server: 'ng cd' vale per i comandi successivi."""

    def __init__(self) -> None:
        url, token = os.environ.get("NETGRAPH_URL"), os.environ.get("NETGRAPH_TOKEN")
        if not (url and token):
            url, token = self._discover()
        self.url, self.token = url.rstrip("/"), token
        # terminale: quello della pagina, altrimenti la sessione (vale anche nei $(…))
        self.session = os.environ.get("NETGRAPH_SESSION") or (
            f"sid:{os.getsid(0)}" if hasattr(os, "getsid") else f"pid:{os.getppid()}")
        # 127.0.0.1 diretto anche con http_proxy impostato
        self.opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))

    @staticmethod
    def _discover() -> tuple[str, str]:
        d = InstanceLock.private_dir()
        want = os.environ.get("NETGRAPH_FILE")
        found: list[dict] = []
        for name in sorted(os.listdir(d)):
            if not (name.startswith("netgraph-") and name.endswith(".lock")):
                continue
            try:
                with open(os.path.join(d, name), encoding="utf-8") as fh:
                    if fcntl is not None:
                        try:                     # se si riesce a bloccarlo, nessuno lo tiene
                            fcntl.flock(fh, fcntl.LOCK_SH | fcntl.LOCK_NB)
                            continue
                        except OSError:
                            pass
                    info = json.loads(fh.read() or "{}")
            except (OSError, ValueError):
                continue
            if info.get("url") and (not want or info.get("file") == os.path.abspath(want)):
                found.append(info)
        if not found:
            sys.exit("ng: nessuna vista web di netgraph in esecuzione"
                     + (f" per {want}" if want else "")
                     + " (avviala con: netgraph.py --file grafo.xml)")
        if len(found) > 1:
            sys.exit("ng: più netgraph in esecuzione, scegli con NETGRAPH_FILE=…:\n  "
                     + "\n  ".join(str(i.get("file", "?")) for i in found))
        u = urlparse(found[0]["url"])
        return f"{u.scheme}://{u.netloc}", parse_qs(u.query)["k"][0]

    def api(self, path: str, body: dict) -> dict:
        req = urllib.request.Request(self.url + path, data=json.dumps(body).encode(),
                                     headers={"X-Netgraph-Token": self.token,
                                              "Content-Type": "application/json"})
        try:
            with self.opener.open(req, timeout=30) as r:
                return json.loads(r.read())
        except OSError as e:
            sys.exit(f"ng: netgraph non raggiungibile su {self.url} ({e})")

    def run(self, line: str) -> bool:
        if not self._confirm(line):
            print("annullato: nessun comando eseguito", file=sys.stderr)
            return False
        r = self.api("/api/cmd", {"line": line, "session": self.session,
                                  "cols": shutil.get_terminal_size((120, 40)).columns,
                                  "color": USE_COLOR})
        if r.get("out"):
            sys.stdout.write(r["out"])
            sys.stdout.flush()
        if r.get("err"):
            sys.stderr.write(r["err"])
        self.cwd = r.get("cwd", "/")
        return bool(r.get("ok"))

    @staticmethod
    def _confirm(line: str) -> bool:
        """Come la pagina prima: conferma per 'rm -r' (non per -rf), solo da tastiera."""
        if not sys.stdin.isatty():
            return True
        for _, part in split_chain(line):
            toks = part.split()
            if toks[:1] == ["rm"] and "-r" in toks and "-f" not in toks:
                target = " ".join(t for t in toks[1:] if not t.startswith("-"))
                if input(f"Eliminare {target} e tutto il suo contenuto? [s/N] ").strip().lower() \
                        not in ("s", "si", "sì", "y", "yes"):
                    return False
        return True

    def complete(self, line: str) -> list[dict]:
        return self.api("/api/complete", {"line": line, "session": self.session}).get("items", [])

    def repl(self) -> None:
        """'ng' senza argomenti: shell del grafo nello stesso terminale."""
        self.run("")                             # cwd attuale
        if readline:
            readline.set_completer_delims(" \t\n;&|")
            readline.parse_and_bind("tab: complete")
            with contextlib.suppress(OSError):
                readline.read_history_file(HISTORY_FILE)

            def comp(text: str, state: int) -> str | None:
                if state == 0:
                    buf = readline.get_line_buffer()[:readline.get_endidx()]
                    with contextlib.suppress(SystemExit):
                        comp.items = [i["t"] + ("/" if i["d"] else "")  # type: ignore[attr-defined]
                                      for i in self.complete(buf)]
                items = getattr(comp, "items", [])
                return items[state] if state < len(items) else None
            readline.set_completer(comp)
        print(c("grafo — 'help' per i comandi · exit o Ctrl-D torna alla shell", "2"))
        try:
            while True:
                p = f"ng:{self.cwd}"
                prompt = f"\001\x1b[1;34m\002{p}\001\x1b[0m\002> " if USE_COLOR and readline \
                    else f"{p}> "
                try:
                    line = input(prompt)
                except KeyboardInterrupt:
                    print()
                    continue
                except EOFError:
                    print()
                    break
                if line.strip() in ("exit", "quit"):
                    break
                if line.strip():
                    self.run(line)
        finally:
            if readline:
                with contextlib.suppress(OSError):
                    readline.set_history_length(2000)
                    readline.write_history_file(HISTORY_FILE)


def ng_main(argv: list[str]) -> None:
    """netgraph.py --ng [comando …] — in bash/zsh nel terminale della pagina è 'ng'."""
    cl = NgClient()
    if not argv:
        cl.repl()
        return
    # ng ls /Rack → 'ls /Rack'; ng 'ls; pwd' → riga intera (catena di comandi)
    line = argv[0] if len(argv) == 1 else shlex.join(argv)
    sys.exit(0 if cl.run(line) else 1)


def ng_complete(argv: list[str]) -> None:
    """Completamento per bash/zsh: argv = [riga fino al cursore, parola corrente della shell].
    Stampa i candidati già tagliati sulla parola corrente (bash spezza anche su ':' e '=')."""
    line = argv[0] if argv else ""
    cur = argv[1] if len(argv) > 1 else ""
    if not re.match(r"\s*\S+\s", line):        # ancora sulla parola 'ng'
        return
    rest = re.sub(r"^\s*\S+\s+", "", line, count=1)
    with contextlib.suppress(SystemExit):
        items = NgClient().complete(rest)
        full = re.search(r"(\S*)$", rest).group(1)  # type: ignore[union-attr]
        cut = len(full) - len(cur) if full.endswith(cur) else 0
        for i in items:
            print(i["t"][cut:] + ("/" if i["d"] else ""))


def serve(srv: "WebServer") -> None:
    """Serve fino a Ctrl-C/SIGTERM; prima di uscire attende un eventuale salvataggio in corso."""
    signal.signal(signal.SIGTERM, lambda *_: sys.exit(0))
    try:
        srv.httpd.serve_forever()
    except KeyboardInterrupt:
        print()
    finally:
        with contextlib.suppress(Busy):
            with HUB.hold(timeout=5):
                pass
        if PTY:
            PTY.shutdown()
        srv.httpd.server_close()


def main(argv: list[str] | None = None) -> None:
    global USE_COLOR, PTY
    argv = sys.argv[1:] if argv is None else argv
    if argv[:1] == ["--ng"]:
        return ng_main(argv[1:])
    if argv[:1] == ["--ng-complete"]:
        return ng_complete(argv[1:])
    ap = argparse.ArgumentParser(
        description="Inventario dell'infrastruttura come grafo gerarchico (XML). "
                    "Senza opzioni avvia la vista web; con --shell la riga di comando.")
    ap.add_argument("--file", "-f", required=True, help="file XML del grafo (creato se assente)")
    ap.add_argument("--shell", action="store_true",
                    help="shell del grafo nel terminale invece della vista web")
    ap.add_argument("--summary", "-s", action="store_true", help="dashboard + grafo ed esce")
    ap.add_argument("--depth", "-d", type=int, help="profondità massima del grafo nel summary")
    ap.add_argument("--name", help="nome dell'infrastruttura (solo per un file nuovo)")
    ap.add_argument("--no-color", action="store_true", help="disattiva i colori ANSI")
    ap.add_argument("--port", type=int, default=DEFAULT_PORT,
                    help=f"vista web: porta (default {DEFAULT_PORT}, se occupata usa la successiva)")
    ap.add_argument("--docker", action="store_true",
                    help="vista web in un container: ascolta su 0.0.0.0 e stampa i link da aprire dal "
                         "browser dell'host; pubblica la porta solo su loopback "
                         "(-p 127.0.0.1:8765:8765)")
    ap.add_argument("--no-browser", action="store_true",
                    help="vista web: non apre il browser, stampa solo l'URL")
    ap.add_argument("--no-terminal", action="store_true",
                    help="vista web: disattiva il terminale di sistema nella pagina")
    args = ap.parse_args(argv)
    if args.no_color:
        USE_COLOR = False
    path = os.path.abspath(args.file)

    try:
        root = load(path, args.name)
    except (ET.ParseError, ValueError) as e:
        sys.exit(f"errore nella lettura di {args.file}: {e}")

    if args.summary:
        if not os.path.exists(path):
            sys.exit(f"{args.file} non esiste")
        print("\n".join(summary(root, args.file, args.depth)))
        return

    lock = InstanceLock(path)
    if (holder := lock.acquire()) is not None:
        where = (f"vista web {holder['url']}" if holder.get("url")
                 else "shell" if holder.get("mode") == "shell" else "un altro netgraph")
        sys.exit(f"{args.file} è già aperto (pid {holder.get('pid', '?')}, {where}): "
                 "chiudilo prima di aprirlo di nuovo")
    try:
        if args.shell:
            lock.update(mode="shell", file=path)
            with contextlib.suppress(KeyboardInterrupt):
                CliShell(root, path).cmdloop()
            return

        if not args.no_terminal and pty is not None:
            PTY = PtySession()
        try:
            srv = WebServer(root, path, args.port, "0.0.0.0" if args.docker else "127.0.0.1")
        except OSError as e:
            sys.exit(f"impossibile avviare il server: {e}")
        lock.update(mode="web", url=srv.url, file=path)
        if PTY:
            PTY.ng_env = {"NETGRAPH_URL": f"http://127.0.0.1:{srv.port}",
                          "NETGRAPH_TOKEN": srv.token, "NETGRAPH_SESSION": "pty",
                          "NETGRAPH_PY": os.path.abspath(__file__),
                          "NETGRAPH_PYTHON": sys.executable}
        if args.docker:
            import socket
            ips: list[str] = []
            with contextlib.suppress(OSError):
                ips = [i for i in socket.gethostbyname_ex(socket.gethostname())[2]
                       if not i.startswith("127.")]
            if not ips:             # hostname non risolvibile: chiedo al kernel l'IP in uscita
                with contextlib.suppress(OSError), socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as sk:
                    sk.connect(("192.0.2.1", 9))        # nessun pacchetto inviato
                    ips = [sk.getsockname()[0]]
            print(c("vista web: ", "1;32") + srv.url
                  + c("   (con la porta pubblicata solo su loopback: -p 127.0.0.1:<porta>:<porta>)", "2"),
                  flush=True)
            for ip in ips:
                print(c("oppure:   ", "1;32") + f"http://{ip}:{srv.port}/?k={srv.token}"
                      + c("   (solo host Linux nativo, senza pubblicare porte)", "2"), flush=True)
        else:
            print(c("vista web: ", "1;32") + srv.url, flush=True)
        print(c("Ctrl-C per terminare", "2"), flush=True)
        if not args.no_browser:
            threading.Timer(0.3, webbrowser.open, (srv.url,)).start()
        serve(srv)
    finally:
        lock.release()


if __name__ == "__main__":
    main()