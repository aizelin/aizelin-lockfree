#!/usr/bin/env python3
"""Refuse toute preuve admise ou tout axiome.  Usage : check-axioms.py [--permis NOM]... [--log JOURNAL]... FICHIER.v|DOSSIER...

Deux contrôles : (1) les sources, commentaires et chaînes retirés, ne contiennent ni Admitted, admit, Axiom, Parameter,
Conjecture ni désactivation des vérifications du noyau ; (2) les journaux de compilation ne contiennent aucune sortie
axiome dans les blocs « Axioms: » de Print Assumptions, hors ceux nommés par --permis
(axiomes hérités d'une bibliothèque et annoncés).  Code de sortie 0 seulement si tout est propre et qu'au moins un fichier a été lu.
"""
import os
import re
import sys

BAD = re.compile(r"\bAdmitted\b|\badmit\b|\bgive_up\b|\bAdmit\s+Obligations\b|\bbypass_check\b"
                 r"|\bUnset\s+(?:Guard|Positivity|Universe)\s+Checking\b"
                 r"|(?:^|(?<=\.\s))[ \t]*(?:(?:Local|Global|Polymorphic)\s+|#\[[^\]]*\]\s*)*(?:Axioms?|Parameters?|Conjectures?)\b",
                 re.M)


def strip(text):
    """Remplace commentaires et chaînes par des espaces (les sauts de ligne restent)."""
    out, i, depth, string = list(text), 0, 0, False
    while i < len(text):
        if not string and text.startswith("(*", i):
            depth += 1
            out[i] = out[i + 1] = " "
            i += 2
            continue
        if not string and depth and text.startswith("*)", i):
            depth -= 1
            out[i] = out[i + 1] = " "
            i += 2
            continue
        if text[i] == '"':
            string = not string
            out[i] = " "
        elif (depth or string) and text[i] != "\n":
            out[i] = " "
        i += 1
    return "".join(out)


# une entrée d'un bloc « Axioms: » : un nom qualifié en début de ligne, suivi ou non de « : type »
ENTRY = re.compile(r"([A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*)\s*(?::.*)?$")
UNSAFE = re.compile(r"is assumed to be (?:guarded|positive)|relies on an unsafe|assumed to be a correct")


def log_axioms(lines):
    """(numéro de ligne, nom) de chaque axiome signalé par Print Assumptions."""
    inside, found = False, False
    for n, line in enumerate(lines, 1):
        line = line.rstrip("\r\n")
        if UNSAFE.search(line):
            yield n, "vérification du noyau désactivée"
        if line.startswith("Axioms:"):
            inside, found, start = True, False, n
            continue
        if not inside or line.startswith((" ", "\t")):
            continue
        m = ENTRY.match(line)
        if m and line not in ("PASS", "FAIL", "Theory:"):
            found = True
            yield n, m.group(1)
            continue
        if not found:
            yield start, "bloc Axioms: illisible"
        inside = False
    if inside and not found:
        yield start, "bloc Axioms: illisible"


def sources(path):
    if os.path.isdir(path):
        return sorted(os.path.join(d, n) for d, _, names in os.walk(path) for n in names if n.endswith(".v"))
    return [path]


def main(args):
    logs, files, errors, allowed = [], [], [], set()
    while args:
        a = args.pop(0)
        if a == "--permis":
            allowed.add(args.pop(0))
        elif a == "--log":
            logs.append(args.pop(0))
        else:
            files += sources(a)
    for f in files:
        with open(f, encoding="utf-8", errors="replace") as h:
            code = strip(h.read())
        for m in BAD.finditer(code):
            errors.append("%s:%d: %s" % (f, code.count("\n", 0, m.end()) + 1, " ".join(m.group().split())))
    for f in logs:
        with open(f, encoding="utf-8", errors="replace") as h:
            for n, name in log_axioms(h):
                if name.split(".")[-1] not in allowed:
                    errors.append("%s:%d: Print Assumptions signale %s" % (f, n, name))
    if not files:
        errors.append("aucun fichier .v à contrôler")
    for e in errors:
        print("AXIOME/ADMIS : " + e, file=sys.stderr)
    if errors:
        return 1
    print("axiomes/admis : aucun (%d fichiers, %d journaux)" % (len(files), len(logs)))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
