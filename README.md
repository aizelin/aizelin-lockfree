# aizelin-lockfree

**Français** · [English](README.en.md)

Projet 10 d'Aizelin : algorithmes sans attente (lock-free) prouvés en Rocq. Cadrage : [docs/cadrage.md](docs/cadrage.md). Licence [Apache-2.0](LICENSE).

## État
- `spec/Treiber.v` : pile de Treiber dans un modèle d'entrelacements à consistance séquentielle (pas atomiques : lecture de la tête, allocation d'un nœud, lecture d'un nœud, CAS), sans axiome. Prouvés : invariant (la mémoire se lit comme la pile abstraite), `lin_legal` et `history_legal` (la suite des points de linéarisation est une exécution légale de la pile séquentielle, avec les résultats rendus), `protocol` (par fil : appel, point de linéarisation de la même opération, retour du même résultat), `nodes_write_once` et `head_changes_only_at_lin` (obligations à reprendre en mémoire faible).
- `spec/TestTreiber.v` : exécutions calculées et exploration exhaustive des entrelacements bornés (`vm_compute`) : 3 fils (push, push, pop) jusqu'à 14 pas, 2 fils de deux opérations jusqu'à 18 pas.
- `spec/Spsc.v` : file SPSC bornée (anneau de `N` cases, compteurs `rd` et `wr` à un seul écrivain chacun), même modèle, sans axiome. Prouvés : invariant (fenêtre de l'anneau = file abstraite, capacité `N`), `lin_legal`, `history_legal`, `abstraction_correct`, `capacity`, `protocol` (par rôle), discipline d'écriture (`rd_written_by_consumer`, `wr_written_by_producer`, `ring_written_by_producer`).
- `spec/TestSpsc.v` : exécutions calculées (file pleine, file vide, anneau réutilisé, entrelacement qui voit la file vide) et exploration exhaustive en largeur avec ensemble d'états vus : tous les entrelacements d'un producteur (3 ou 4 valeurs) et d'un consommateur (3 ou 4 défilages) pour `N` = 1, 2, 3 (643, 599, 1305 états) ; invariant et légalité de chaque point de linéarisation vérifiés à chaque pas.
- `spec/Progress.v` : progression de la pile de Treiber, sans axiome, par un potentiel `phi`. `phi_descent` et `at_most_4_steps` : sans point de linéarisation, un fil fait au plus 4 pas ; `busy_thread_lin` : un fil qui fait plus de 4 pas voit un point de linéarisation ; `no_return_bound` et `some_op_returns` : pour `nb` fils, tout segment sans retour d'opération a au plus `4 nb (nb + 1)` pas.

## Compilation
`bash scripts/build.sh` (Rocq 9.2, switch opam `riscv-verified`, sous `scripts/rocq-guard.py`) ; documentation : `python3 scripts/check-docs.py`.

## Limites
Consistance séquentielle seulement : le passage au modèle mémoire C11 n'est pas fait (voir [docs/cadrage.md](docs/cadrage.md#pont-vers-c11)). Nœuds jamais libérés ni réutilisés (pas de reprise de mémoire, pas d'ABA) ; un nœud est alloué à chaque tentative de push. La progression est prouvée par segments d'exécution (bornes de pas), pas comme propriété d'exécutions infinies ; la file SPSC n'a pas de théorème de progression. Pas de code exécutable : le modèle est une spécification.

## Licence
[Apache License 2.0](LICENSE) : usage libre, y compris commercial ; licence de brevets incluse.
