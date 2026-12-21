#!/usr/bin/env python3
"""Garde mémoire pour une commande lourde (Rocq) : usage  rocq-guard.py PLAFOND_KO commande [arguments...]

Pourquoi : sous WSL, un processus qui s'arrête par SIGABRT ou SIGSEGV (c'est ce que fait OCaml sur « Fatal error: out of memory », par exemple quand
[ulimit -v] refuse une allocation) est capturé par [wsl-capture-crash] et écrit un vidage de plusieurs Go dans Temp\\wsl-crashes, même avec
[ulimit -c 0] et [ulimit -Hc 0] (vérifié : le tube du noyau ignore la limite).  SIGKILL ne produit pas de vidage.

Ce garde lance la commande dans son propre groupe de processus, mesure toutes les demi-secondes la mémoire résidente totale du groupe (Rocq lance des
processus fils) et, au-delà du plafond, tue le groupe par SIGKILL : pas de vidage.  Ne pas poser [ulimit -v] en plus (il provoque justement l'abandon).
Code de sortie : celui de la commande, ou 137 si le plafond est dépassé ; la dernière ligne de stderr dit alors « GARDE ».
Variable GARDE_DELAI (secondes) : arrêt par SIGKILL après ce délai (défaut : aucun).
"""
import os, signal, subprocess, sys, time

if len(sys.argv) < 3:
    sys.stderr.write(__doc__)
    sys.exit(2)
limit_kb = int(sys.argv[1])
cmd = sys.argv[2:]
delai = float(os.environ.get('GARDE_DELAI', '0'))
page_kb = os.sysconf('SC_PAGE_SIZE') // 1024

def rss_group(pgid):
    total = 0
    for d in os.listdir('/proc'):
        if not d.isdigit():
            continue
        try:
            with open('/proc/%s/stat' % d, 'rb') as f:
                st = f.read()
            rest = st[st.rindex(b')') + 2:].split()
            if int(rest[2]) != pgid:           # champ 5 de stat : pgrp
                continue
            with open('/proc/%s/statm' % d) as f:
                total += int(f.read().split()[1]) * page_kb
        except (OSError, ValueError, IndexError):
            continue
    return total

p = subprocess.Popen(cmd, start_new_session=True)
t0 = time.time()
peak = 0
while True:
    try:
        rc = p.wait(timeout=0.5)
        break
    except subprocess.TimeoutExpired:
        pass
    r = rss_group(p.pid)
    peak = max(peak, r)
    if r > limit_kb or (delai and time.time() - t0 > delai):
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        p.wait()
        why = 'mémoire résidente %d Ko > plafond %d Ko' % (r, limit_kb) if r > limit_kb else 'délai %.0f s dépassé' % delai
        sys.stderr.write('GARDE : %s, arrêt par SIGKILL (pas de vidage mémoire)\n' % why)
        sys.exit(137)
if os.environ.get('GARDE_BILAN'):
    sys.stderr.write('GARDE : pic résident observé %d Ko\n' % peak)
sys.exit(rc if rc >= 0 else 128 - rc)
