#!/usr/bin/env python3
"""Contrôle de la documentation bilingue (règle de CLAUDE.md, depuis le 2026-10-29).

Deux conventions de nommage coexistent :
  - « français par défaut » (pages de docs/ et la plupart des documents) : `X.md` en français, `X.en.md` en anglais ;
  - « anglais par défaut » (fichiers de façade du dépôt public : README, CONTRIBUTING, SECURITY, PLAN, PLAN-2) :
    `X.md` en anglais, `X.fr.md` en français. Un `X.md` est en anglais par défaut dès que `X.fr.md` existe.
Pour chaque document suivi par git (`*.md`, hors `deps/` et les `CLAUDE.md` de tout dossier) :
  - le document français a sa traduction anglaise (`X.md` → `X.en.md` ou `X-full.en.md` s'il en existe une ;
    `X.fr.md` → `X.md`), et toute version anglaise a son document français ;
  - lien de langue dans les 12 premières lignes : « **Français** · [English](cible anglaise) » côté français,
    « [Français](cible française) · **English** » côté anglais ;
  - aucun lien relatif cassé (fichier absent), aucun lien d'un document anglais vers lui-même ;
  - un document anglais qui cite un autre document renvoie à sa version anglaise (`Y.en.md`, ou `Y.md` si `Y.fr.md` existe), sauf dans l'en-tête de langue ou quand le texte qui précède le lien dit
    « French » (renvoi voulu à l'original).
Avec `--depuis REV` : de plus, tout document français modifié entre REV et l'arbre de travail doit avoir sa
version anglaise modifiée aussi.
Sans dépôt git (arbre extrait par `git archive`, ZIP GitHub), les documents sont trouvés en parcourant les dossiers ;
`--depuis` exige alors un dépôt git.
Usage : scripts/check-docs.py [--depuis REV]      (depuis la racine du dépôt ; code 0 si tout est conforme)
"""
import os
import re
import subprocess
import sys

LINK = re.compile(r"\]\(([^)\s#]+)(#[^)]*)?\)")
HEAD = 12


def git(*a):
    return subprocess.check_output(["git", *a], text=True, encoding="utf-8")


def markdown_files():
    """Documents `*.md` du dépôt : `git ls-files` ; sans dépôt git (`git archive`, ZIP GitHub), parcours des dossiers
    (même liste sur un arbre propre, sans les fichiers ignorés par git qu'un arbre extrait ne contient pas)."""
    try:
        out = subprocess.run(["git", "ls-files", "-co", "--exclude-standard", "*.md"], capture_output=True, text=True,
                             encoding="utf-8", check=True).stdout.split("\n")
    except (OSError, subprocess.CalledProcessError):
        out = []
        for d, dirs, names in os.walk("."):
            dirs[:] = [x for x in dirs if x != ".git"]
            out += [os.path.relpath(os.path.join(d, n)).replace(os.sep, "/") for n in names if n.endswith(".md")]
    return sorted(f for f in out if f.endswith(".md") and not f.startswith("deps/") and os.path.exists(f))


def en_default(f):
    """`X.md` est la version anglaise d'une paire « anglais par défaut » quand `X.fr.md` existe."""
    return f.endswith(".md") and not f.endswith((".en.md", ".fr.md")) and os.path.exists(f[: -len(".md")] + ".fr.md")


def is_english(f):
    return f.endswith(".en.md") or en_default(f)


def french_of(en):
    """Document français d'une version anglaise (`X.en.md` → `X.md`, `X-full.en.md` → `X.md`, `X.md` → `X.fr.md`
    quand `X.fr.md` existe)."""
    if en_default(en):
        return en[: -len(".md")] + ".fr.md"
    fr = en[: -len(".en.md")] + ".md"
    if not os.path.exists(fr) and en.endswith("-full.en.md"):
        fr = en[: -len("-full.en.md")] + ".md"
    return fr


def english_of(fr):
    """Versions anglaises attendues d'un document français ; la première est la traduction complète."""
    if fr.endswith(".fr.md"):
        return [fr[: -len(".fr.md")] + ".md"]
    base = fr[: -len(".md")]
    return [base + "-full.en.md", base + ".en.md"] if os.path.exists(base + "-full.en.md") else [base + ".en.md"]


def main():
    since = None
    if len(sys.argv) == 3 and sys.argv[1] == "--depuis":
        since = sys.argv[2]
    elif len(sys.argv) != 1:
        sys.exit(__doc__)
    if since and not os.path.isdir(".git") and not os.path.isfile(".git"):
        sys.exit("--depuis demande un dépôt git (pas d'arbre extrait par `git archive` ou ZIP)")
    if since and subprocess.run(["git", "rev-parse", "-q", "--verify", since + "^{commit}"], capture_output=True).returncode:
        sys.exit("révision inconnue : %s (clone d'une seule branche ou trop peu profond ?)" % since)
    files = markdown_files()
    errs = []
    for f in files:
        if os.path.basename(f) == "CLAUDE.md":
            continue
        lines = open(f, encoding="utf-8").read().split("\n")
        d = os.path.dirname(f)
        head = "\n".join(lines[:HEAD])
        en = is_english(f)
        if en:
            fr = french_of(f)
            if not os.path.exists(fr):
                errs.append("%s : pas de document français (%s)" % (f, fr))
            elif "[Français](%s)" % os.path.basename(fr) not in head or "**English" not in head:
                errs.append("%s : en-tête de langue absent (« [Français](%s) · **English** »)" % (f, os.path.basename(fr)))
        else:
            for e in english_of(f):
                if not os.path.exists(e):
                    errs.append("%s : pas de version anglaise (%s)" % (f, e))
                elif "(%s)" % os.path.basename(e) not in head or "**Français**" not in head:
                    errs.append("%s : en-tête de langue absent (« **Français** · [English](%s) »)" % (f, os.path.basename(e)))
        for i, l in enumerate(lines):
            for m in LINK.finditer(l):
                t = m.group(1)
                if t.startswith(("http:", "https:", "mailto:")):
                    continue
                p = os.path.normpath(os.path.join(d, t))
                where = "%s:%d" % (f, i + 1)
                if not os.path.exists(p):
                    errs.append("%s : lien cassé %s" % (where, t))
                    continue
                if not en or i < HEAD:
                    continue
                if p == os.path.normpath(f) and not m.group(2):
                    errs.append("%s : lien du document vers lui-même (%s)" % (where, t))
                elif p.endswith(".md") and not is_english(p) and os.path.basename(p) != "CLAUDE.md" \
                        and "French" not in l[max(0, m.start() - 60): m.start()]:
                    alt = [os.path.relpath(e, d).replace(os.sep, "/") for e in english_of(p) if os.path.exists(e)]
                    if alt:
                        errs.append("%s : renvoi au français %s (version anglaise : %s)" % (where, t, " ou ".join(alt)))
    if since:
        changed = set(git("diff", "--name-only", since, "--").split()) | set(git("ls-files", "-o", "--exclude-standard").split())
        for f in sorted(changed):
            if f.endswith(".md") and not is_english(f) and os.path.basename(f) != "CLAUDE.md" and not f.startswith("deps/") \
                    and os.path.exists(f) and english_of(f)[0] not in changed:
                errs.append("%s : modifié depuis %s sans sa version anglaise (%s)" % (f, since, english_of(f)[0]))
    for e in errs:
        print(e)
    print("%d fichiers Markdown contrôlés, %d écart%s" % (len(files), len(errs), "s" if len(errs) > 1 else ""))
    sys.exit(1 if errs else 0)


if __name__ == "__main__":
    main()
