#!/usr/bin/env python3
"""Refuse toute preuve admise ou tout axiome.  Usage : check-axioms.py [--permis NOM]... [--log JOURNAL]... FICHIER.v|DOSSIER...

Deux contrôles : (1) les sources passent le contrôle « check-rocq.py sources » (ni preuve admise, ni axiome déclaré sous
quelque forme que ce soit, ni vérification du noyau désactivée) ; (2) les journaux de compilation ne contiennent aucune sortie
axiome dans les blocs « Axioms: » de Print Assumptions, hors ceux nommés par --permis
(axiomes hérités d'une bibliothèque et annoncés).  Code de sortie 0 seulement si tout est propre et qu'au moins un fichier a été lu.
"""
import importlib.util
import os
import re
import sys

# l'analyse des sources est celle de check-rocq.py : une seule liste de formes refusées
_spec = importlib.util.spec_from_file_location("check_rocq", os.path.join(os.path.dirname(os.path.abspath(__file__)), "check-rocq.py"))
check_rocq = importlib.util.module_from_spec(_spec)
sys.dont_write_bytecode = True
_spec.loader.exec_module(check_rocq)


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
    errors += check_rocq.sources(files)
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
