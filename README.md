# aizelin-lockfree

**Français** · [English](README.en.md)

Projet 10 d'Aizelin : algorithmes sans attente (lock-free) prouvés en Rocq. Cadrage : [docs/cadrage.md](docs/cadrage.md). Licence [Apache-2.0](LICENSE).

## État
- `spec/Treiber.v` : pile de Treiber dans un modèle d'entrelacements à consistance séquentielle (pas atomiques : lecture de la tête, allocation d'un nœud, lecture d'un nœud, CAS), sans axiome. Prouvés : invariant (la mémoire se lit comme la pile abstraite), `lin_legal` et `history_legal` (la suite des points de linéarisation est une exécution légale de la pile séquentielle, avec les résultats rendus), `protocol` (par fil : appel, point de linéarisation de la même opération, retour du même résultat), `nodes_write_once` et `head_changes_only_at_lin` (obligations à reprendre en mémoire faible).
- `spec/TestTreiber.v` : exécutions calculées et exploration exhaustive des entrelacements bornés (`vm_compute`) : 3 fils (push, push, pop) jusqu'à 14 pas, 2 fils de deux opérations jusqu'à 18 pas.

## Compilation
`bash scripts/build.sh` (Rocq 9.2, switch opam `riscv-verified`, sous `scripts/rocq-guard.py`) ; documentation : `python3 scripts/check-docs.py`.

## Limites
Consistance séquentielle seulement : le passage au modèle mémoire C11 n'est pas fait (voir [docs/cadrage.md](docs/cadrage.md#pont-vers-c11)). Nœuds jamais libérés ni réutilisés (pas de reprise de mémoire, pas d'ABA) ; un nœud est alloué à chaque tentative de push. La progression (lock-freedom) n'est pas prouvée. Pas de code exécutable : le modèle est une spécification.

## Licence
[Apache License 2.0](LICENSE) : usage libre, y compris commercial ; licence de brevets incluse.
