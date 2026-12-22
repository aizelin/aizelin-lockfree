# aizelin-lockfree

**Français** · [English](README.en.md)

Projet 10 d'Aizelin : algorithmes sans attente (lock-free) prouvés en Rocq. Cadrage : [docs/cadrage.md](docs/cadrage.md). Licence [Apache-2.0](LICENSE).

## État
- `spec/Treiber.v` : pile de Treiber dans un modèle d'entrelacements à consistance séquentielle (pas atomiques : lecture de la tête, allocation d'un nœud, lecture d'un nœud, CAS), sans axiome. Prouvés : invariant (la mémoire se lit comme la pile abstraite), `lin_legal` et `history_legal` (la suite des points de linéarisation est une exécution légale de la pile séquentielle, avec les résultats rendus), `protocol` (par fil : appel, point de linéarisation de la même opération, retour du même résultat), `nodes_write_once` et `head_changes_only_at_lin` (obligations à reprendre en mémoire faible).
- `spec/TestTreiber.v` : exécutions calculées et exploration exhaustive des entrelacements bornés (`vm_compute`) : 3 fils (push, push, pop) jusqu'à 14 pas, 2 fils de deux opérations jusqu'à 18 pas.
- `spec/Spsc.v` : file SPSC bornée (anneau de `N` cases, compteurs `rd` et `wr` à un seul écrivain chacun), même modèle, sans axiome. Prouvés : invariant (fenêtre de l'anneau = file abstraite, capacité `N`), `lin_legal`, `history_legal`, `abstraction_correct`, `capacity`, `protocol` (par rôle), discipline d'écriture (`rd_written_by_consumer`, `wr_written_by_producer`, `ring_written_by_producer`).
- `spec/TestSpsc.v` : exécutions calculées (file pleine, file vide, anneau réutilisé, entrelacement qui voit la file vide), bornes de pas atteintes, et exploration exhaustive en largeur avec ensemble d'états vus : tous les entrelacements d'un producteur (3 ou 4 valeurs) et d'un consommateur (3 ou 4 défilages) pour `N` = 1, 2, 3 (643, 599, 1305 états) ; invariant et légalité de chaque point de linéarisation vérifiés à chaque pas.
- `spec/ProgressSpsc.v` : la file SPSC est sans attente, sans axiome. `wait_free` : dans tout segment d'exécution, depuis une configuration quelconque, un fil dont une opération est en cours fait au plus 4 pas sans la voir retourner (5 en comptant l'appel, `wait_free_any`), quels que soient l'autre fil et `N`. `never_blocked` : depuis tout état accessible chaque fil a un pas activé ; `solo_return` : un fil occupé qui avance seul termine en au plus 5 pas.
- `spec/Progress.v` : progression de la pile de Treiber, sans axiome, par un potentiel `phi`. `phi_descent` et `at_most_4_steps` : sans point de linéarisation, un fil fait au plus 4 pas ; `busy_thread_lin` : un fil qui fait plus de 4 pas voit un point de linéarisation ; `no_return_bound` et `some_op_returns` : pour `nb` fils, tout segment sans retour d'opération a au plus `4 nb (nb + 1)` pas.
- `spec/Msq.v` : file de Michael-Scott (tête, queue, nœuds alloués une fois puis chaînés par CAS), même modèle, sans axiome. L'enfilage aide à avancer la queue en retard ; le défilage ne touche pas à la queue. Prouvés : invariant (la chaîne depuis le nœud factice, la file abstraite = valeurs des nœuds après la tête, invariant de nœud privé par fil), `lin_legal`, `history_legal`, `abstraction_correct`, `protocol` (par fil), `nodes_write_once` et `hd_changes_only_at_lin` (obligations à reprendre en mémoire faible).
- `spec/ProgressMsq.v` : la file de Michael-Scott est sans verrou, sans axiome, depuis tout état accessible. `tail_lags_at_most_one` : la queue est en retard d'au plus un nœud ; `lin_bound` : pour `nb` fils, un segment sans retour d'opération a au plus `nb` points de linéarisation ; `no_return_bound` et `some_op_returns` : un tel segment a au plus `7 nb (nb + 1)` pas ; `never_blocked` : chaque fil a toujours un pas activé ; `lock_free` : tout ordonnancement de plus de `7 nb (nb + 1)` pas s'exécute et voit une opération se terminer.
- `spec/TestMsq.v` : exécutions calculées et exploration exhaustive en largeur des entrelacements bornés (de 158 à 25 071 états selon le scénario : jusqu'à 4 fils, jusqu'à 3 opérations par fil) ; invariant en clair et légalité de chaque point de linéarisation vérifiés à chaque pas.

## Compilation
`bash scripts/build.sh` (Rocq 9.2, switch opam `riscv-verified`, sous `scripts/rocq-guard.py`) ; documentation : `python3 scripts/check-docs.py`.

## Limites
Consistance séquentielle seulement : le passage au modèle mémoire C11 n'est pas fait (voir [docs/cadrage.md](docs/cadrage.md#pont-vers-c11)). Nœuds jamais libérés ni réutilisés (pas de reprise de mémoire, pas d'ABA) ; la pile de Treiber alloue un nœud à chaque tentative de push. La progression est prouvée par segments d'exécution (bornes de pas), pas comme propriété d'exécutions infinies. Les boucles de réessai d'un appelant de la file SPSC sur `Full` ou `Empty` ne sont pas dans le modèle. Pas de code exécutable : le modèle est une spécification.

## Licence
[Apache License 2.0](LICENSE) : usage libre, y compris commercial ; licence de brevets incluse.
