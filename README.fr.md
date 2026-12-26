<div align="center">

# aizelin-lockfree

**Français** · [English](README.md)

**Une pile et deux files non bloquantes, modélisées et prouvées en Rocq.**<br/>
Les résultats rendus sont ceux de la structure séquentielle, et une opération finit toujours par se terminer.

[![Licence : Apache-2.0](https://img.shields.io/badge/licence-Apache--2.0-blue)](LICENSE)
![Rocq: 9.2](https://img.shields.io/badge/Rocq-9.2-c2410c)
![portée: modèle seul](https://img.shields.io/badge/port%C3%A9e-mod%C3%A8le%20seul-283272)

[En bref](#en-bref) · [Principe](#principe) · [Théorèmes](#ce-qui-est-prouvé) · [Limites](#limites) · [Compilation](#compilation)

</div>

---

> [!IMPORTANT]
> **Modèle seul, sans code exécutable.** La mémoire est à consistance séquentielle ; seule la sûreté de la file SPSC est aussi prouvée sous une mémoire release/acquire. Aucun modèle n'est relié formellement à C11.

## En bref

| Structure | Correction | Progression | Borne prouvée |
|---|---|---|---|
| Pile de Treiber, nœuds jamais libérés | `linearizable`, `history_legal`, `protocol` | sans verrou | plus de `4 nb (nb + 1)` pas de `nb` fils : une opération se termine |
| File de Michael-Scott (variante), nœuds jamais libérés | `linearizable`, `history_legal`, `protocol` | sans verrou | plus de `7 nb (nb + 1)` pas de `nb` fils : une opération se termine |
| File SPSC bornée, un producteur et un consommateur | `linearizable`, `history_legal`, `protocol`, `capacity` | sans attente | au plus 5 pas d'un fil par opération, appel compris |
| La même file SPSC en release/acquire | `no_race`, `fifo_prefix`, `protocol` | aucune borne prouvée | |
| Pile de Treiber avec réutilisation des nœuds et compteur de version | `linearizable`, `history_legal`, `protocol`, `memory_safety` | aucune borne prouvée | |

Sans verrou : une opération finit toujours par se terminer quelque part. Sans attente : chaque opération se termine en un nombre borné de pas de son fil. Tout est prouvé sans axiome.

## Principe

Deux fils empilent en même temps sur la pile de Treiber. Le premier CAS réussi est le point de linéarisation ; l'autre fil recommence. Dans cette trace, les nœuds ne sont jamais libérés ; s'ils sont réutilisés, la tête porte aussi un compteur de version (voir [Réutilisation des nœuds et ABA](#réutilisation-des-nœuds-et-aba)).

<p align="center">
  <img alt="Deux fils empilent sur la pile de Treiber : le premier compare-and-swap réussi prend effet, l'autre échoue et recommence ; Rocq prouve la correction par points de linéarisation et des bornes d'avancement, sur un modèle sans code exécutable" src="docs/img/how-it-works.fr.svg" width="640">
</p>

## Ce qui est prouvé

- `linearizable` : l'histoire des appels et des retours de toute exécution finie est linéarisable au sens de Herlihy et Wing (`N` > 0 pour SPSC).
- `history_legal` : la suite des points de linéarisation est une exécution légale de la structure séquentielle, avec les résultats rendus.
- `protocol` : par fil (par rôle pour SPSC), appel, point de linéarisation de la même opération, puis retour du même résultat.
- `lock_free` (Treiber, Michael-Scott) et `wait_free` (SPSC) : les bornes du tableau.
- `never_blocked` : depuis tout état accessible, chaque fil a un pas activé (`N` > 0 pour SPSC). Seul, ce théorème ne garantit pas la progression.

### Réutilisation des nœuds et ABA

Quand un nœud dépilé est libéré puis réutilisé, un CAS en retard peut retrouver la même adresse en tête alors que la pile a changé : c'est le problème ABA. `spec/Aba.v` modélise la pile avec libération et réutilisation, et une tête faite d'une adresse et d'un compteur de version incrémenté par chaque CAS réussi.

| Le CAS compare | Résultat |
|---|---|
| l'adresse seule | fautif : `fautif_non_linearisable` donne une exécution où une valeur empilée une fois est rendue deux fois |
| l'adresse et le compteur | prouvé pour toute exécution : `linearizable`, `memory_safety` |

La preuve suppose un compteur qui ne déborde jamais et des nœuds libérés qui restent lisibles ; les autres hypothèses sont dans les [limites](#limites).

<details>
<summary>Pile de Treiber : détail par fichier</summary>

- `spec/Treiber.v` : pile de Treiber dans un modèle d'entrelacements à consistance séquentielle (pas atomiques : lecture de la tête, allocation d'un nœud, lecture d'un nœud, CAS), sans axiome. Prouvés : invariant (la mémoire se lit comme la pile abstraite), `lin_legal` et `history_legal` (la suite des points de linéarisation est une exécution légale de la pile séquentielle, avec les résultats rendus), `protocol` (par fil : appel, point de linéarisation de la même opération, retour du même résultat), `nodes_write_once` et `head_changes_only_at_lin` (obligations à reprendre en mémoire faible).
- `spec/Progress.v` : progression de la pile de Treiber, sans axiome, par un potentiel `phi`. La pile est sans verrou depuis tout état accessible : `never_blocked` (chaque fil a un pas activé) et `lock_free` (tout ordonnancement de `nb` fils de plus de `4 nb (nb + 1)` pas s'exécute et voit une opération se terminer). Les bornes qui suivent ne comptent que des pas exécutés et vaudraient aussi pour une pile bloquante : `phi_descent` et `at_most_4_steps` : sans point de linéarisation, un fil fait au plus 4 pas ; `busy_thread_lin` : un fil qui fait plus de 4 pas voit un point de linéarisation ; `no_return_bound` et `some_op_returns` : pour `nb` fils, tout segment sans retour d'opération a au plus `4 nb (nb + 1)` pas.
- `spec/TestTreiber.v` : exécutions calculées et exploration exhaustive des entrelacements bornés (`vm_compute`) : 3 fils (push, push, pop) jusqu'à 14 pas, 2 fils de deux opérations jusqu'à 18 pas (préfixes : 18 pas ne suffisent pas à terminer les quatre opérations).

</details>

<details>
<summary>File SPSC : détail par fichier</summary>

- `spec/Spsc.v` : file SPSC bornée (anneau de `N` cases, compteurs `rd` et `wr` à un seul écrivain chacun), même modèle, sans axiome. Prouvés pour `N` > 0 : invariant (fenêtre de l'anneau = file abstraite, capacité `N`), `lin_legal`, `history_legal`, `abstraction_correct`, `capacity` (sur les compteurs de l'anneau : `rd ≤ wr` et `wr - rd ≤ N`), `protocol` (par rôle), discipline d'écriture (`rd_written_by_consumer`, `wr_written_by_producer`, `ring_written_by_producer`).
- `spec/ProgressSpsc.v` : la file SPSC est sans attente, sans axiome. `wait_free` : dans tout segment d'exécution, depuis une configuration quelconque, un fil dont une opération est en cours fait au plus 4 pas sans la voir retourner (5 en comptant l'appel, `wait_free_any`), quels que soient l'autre fil et `N`. Pour `N` > 0, `never_blocked` : depuis tout état accessible chaque fil a un pas activé ; `solo_return` : un fil occupé qui avance seul termine en au plus 5 pas.
- `spec/TestSpsc.v` : exécutions calculées (file pleine, file vide, anneau réutilisé, entrelacement qui voit la file vide), bornes de pas atteintes, contre-épreuve de `capacity` (sans le test de file pleine du producteur, `wr - rd` vaut 2 sur un anneau d'une case), et exploration exhaustive en largeur avec ensemble d'états vus : tous les entrelacements d'un producteur (3 ou 4 valeurs) et d'un consommateur (3 ou 4 défilages) pour `N` = 1, 2, 3 (643, 599, 1305 états) ; invariant et légalité de chaque point de linéarisation vérifiés à chaque pas.
- `spec/SpscRA.v` : la même file sous une mémoire release/acquire opérationnelle à vues (messages horodatés, cases non atomiques, course = état fautif), sans axiome, pour tout `N > 0`. Prouvés sur toute exécution : `no_race` (aucune course sur les cases), `fifo_prefix` (les valeurs défilées sont, dans l'ordre, un préfixe des valeurs enfilées, et au plus `N` attendent), `counters`, `empty_meaning` et `full_meaning` (ce que valent les réponses `Empty` et `Full`), `never_blocked`, `protocol` (par fil).
- `spec/TestSpscRA.v` : témoin avec retour au début de l'anneau (5 valeurs, 2 cases), lectures périmées que le modèle admet, et contre-épreuves : relâcher un seul des quatre accès entre fils atteint une course (`relaxed_publish_races` pour la publication de `wr`).

</details>

<details>
<summary>File de Michael-Scott : détail par fichier</summary>

- `spec/Msq.v` : file de Michael-Scott (tête, queue, nœuds alloués une fois puis chaînés par CAS), même modèle, sans axiome. L'enfilage aide à avancer la queue en retard ; le défilage ne touche pas à la queue (variante : dans l'algorithme publié le défilage aide aussi, ce qu'exige la libération des nœuds). Prouvés : invariant (la chaîne depuis le nœud factice, la file abstraite = valeurs des nœuds après la tête, invariant de nœud privé par fil), `lin_legal`, `history_legal`, `abstraction_correct`, `protocol` (par fil), `nodes_write_once` et `hd_changes_only_at_lin` (obligations à reprendre en mémoire faible).
- `spec/ProgressMsq.v` : la file de Michael-Scott est sans verrou, sans axiome, depuis tout état accessible. `tail_lags_at_most_one` : la queue est en retard d'au plus un nœud ; `lin_bound` : pour `nb` fils, un segment sans retour d'opération a au plus `nb` points de linéarisation ; `no_return_bound` et `some_op_returns` : un tel segment a au plus `7 nb (nb + 1)` pas ; `never_blocked` : chaque fil a toujours un pas activé ; `lock_free` : tout ordonnancement de plus de `7 nb (nb + 1)` pas s'exécute et voit une opération se terminer.
- `spec/TestMsq.v` : exécutions calculées et exploration exhaustive en largeur des entrelacements bornés (de 158 à 25 071 états selon le scénario : jusqu'à 4 fils, jusqu'à 3 opérations par fil) ; invariant en clair et légalité de chaque point de linéarisation vérifiés à chaque pas.

</details>

<details>
<summary>Pile de Treiber avec réutilisation des nœuds : détail par fichier</summary>

- `spec/Aba.v` : pile de Treiber avec libération et réutilisation des nœuds (liste libre, choix libre du nœud réalloué), sans axiome. La tête est la paire (adresse, compteur de version). Prouvés pour la version qui compare la paire : invariant, `lin_legal`, `history_legal`, `linearizable` (Herlihy et Wing), `protocol`, `memory_safety` (aucun nœud de la pile n'est libre, aucune double libération, un nœud tenu n'a qu'un détenteur), `never_blocked`.
- `spec/TestAba.v` : la même pile dont le CAS compare l'adresse seule est fautive (ABA) : exécution calculée dont l'histoire n'est pas linéarisable (`fautif_non_linearisable` : la valeur 2, empilée une fois, est rendue deux fois) et dont la tête désigne un nœud libre. Avec le compteur, le même ordonnancement réutilise réellement le nœud, le CAS en retard échoue, et l'histoire est linéarisable.

</details>

<details>
<summary>Histoires d'appels et de retours : détail par fichier</summary>

- `spec/HerlihyWing.v` : linéarisabilité au sens de Herlihy et Wing, sur les histoires d'appels et de retours, sans axiome. `linearizable` : après ajout de réponses à des opérations en cours, la complétion de l'histoire a les mêmes sous-histoires par fil qu'une histoire séquentielle légale qui respecte son ordre temps réel. `lp_linearizable` (générique) : un point de linéarisation entre l'appel et le retour de chaque opération et une suite de points légale suffisent. `TreiberHW.linearizable`, `SpscHW.linearizable` (pour tout `N > 0`), `MsqHW.linearizable` : l'histoire de toute exécution finie des trois structures est linéarisable ; `well_formed` : elle est bien formée.
- `spec/TestHerlihyWing.v` : une histoire de la pile de Treiber avec opérations en cours et fil réutilisé, linéarisable ; une histoire (push revenu, puis pop qui rend `Empty`) refusée par le seul ordre temps réel.

</details>

## Limites

- Consistance séquentielle, sauf la file SPSC, dont la sûreté est aussi prouvée dans un modèle release/acquire. Ce modèle n'est pas relié formellement à C11 et ne couvre pas les deux autres structures (voir [docs/cadrage.md](docs/cadrage.md#pont-vers-c11)).
- Libération et réutilisation des nœuds : pile de Treiber seulement (`spec/Aba.v`). Dans les autres modèles, les nœuds ne sont jamais libérés ; `spec/Treiber.v` alloue un nœud à chaque tentative de push.
- Hypothèses de `spec/Aba.v` :
  - le compteur de version n'est pas borné : le débordement d'un mot machine n'est pas modélisé ;
  - le CAS sur la paire (adresse, compteur) se fait en un pas ;
  - un nœud libéré reste lisible et n'est jamais rendu au système (mémoire à type stable) : pas de pointeurs de danger ni d'époques ;
  - un nœud est lu en un pas et écrit en un pas ;
  - l'allocation et la libération sont atomiques (allocateur idéal), avec des adresses en nombre illimité ;
  - la mémoire est à consistance séquentielle.
- Aucune borne de progression n'est prouvée pour la pile avec réutilisation des nœuds, ni pour la file SPSC en release/acquire.
- La progression est prouvée par segments d'exécution (bornes de pas), pas comme propriété d'exécutions infinies.
- La linéarisabilité (`spec/HerlihyWing.v`) porte sur les histoires finies ; la composition de plusieurs objets (théorème de localité de Herlihy et Wing) n'est pas énoncée. Elle n'est pas énoncée pour la file SPSC en release/acquire.
- Compteurs de la file SPSC non bornés : le débordement des mots machine n'est pas modélisé.
- Les boucles de réessai d'un appelant de la file SPSC sur `Full` ou `Empty` ne sont pas dans le modèle.
- Pas de code exécutable : le modèle est une spécification.

## Compilation

`bash scripts/build.sh` (Rocq 9.2, switch opam `riscv-verified`, sous `scripts/rocq-guard.py`) ; documentation : `python3 scripts/check-docs.py`.

Cadrage et choix de modèle : [docs/cadrage.md](docs/cadrage.md).

## Contribuer, citer

Une hypothèse oubliée, une phrase plus forte que la preuve ? Ouvrez une [issue](https://github.com/aizelin/aizelin-lockfree/issues/new/choose), en français ou en anglais. Pour citer ce travail : [CITATION.cff](CITATION.cff).

## Projets liés

Fait partie d'[Aizelin](https://github.com/aizelin/aizelin), un ordinateur RISC-V formellement vérifié. Aucun théorème ne relie les deux.

## Licence

[Apache License 2.0](LICENSE) : usage libre, y compris commercial ; licence de brevets comprise. Voir [NOTICE](NOTICE).
