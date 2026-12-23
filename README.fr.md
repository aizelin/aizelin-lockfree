<div align="center">

# aizelin-lockfree

**Français** · [English](README.md)

**Une pile et deux files non bloquantes, modélisées et prouvées en Rocq.**<br/>
Les résultats rendus sont ceux de la structure séquentielle, et le système avance toujours.

[![Licence : Apache-2.0](https://img.shields.io/badge/licence-Apache--2.0-blue)](LICENSE)
![Rocq: 9.2](https://img.shields.io/badge/Rocq-9.2-c2410c)
![portée: modèle seul](https://img.shields.io/badge/port%C3%A9e-mod%C3%A8le%20seul-283272)

[En bref](#en-bref) · [Principe](#principe) · [Théorèmes](#ce-qui-est-prouvé) · [Limites](#limites) · [Compilation](#compilation)

</div>

---

> [!IMPORTANT]
> **Modèle seul, sans code exécutable.** La mémoire est à consistance séquentielle ; le passage au modèle mémoire C11 n'est pas fait.

## En bref

| Structure | Correction | Progression | Borne prouvée |
|---|---|---|---|
| Pile de Treiber | `history_legal`, `protocol` | sans verrou | plus de `4 nb (nb + 1)` pas de `nb` fils : une opération se termine |
| File de Michael-Scott (variante) | `history_legal`, `protocol` | sans verrou | plus de `7 nb (nb + 1)` pas de `nb` fils : une opération se termine |
| File SPSC bornée, un producteur et un consommateur | `history_legal`, `protocol`, `capacity` | sans attente | au plus 5 pas d'un fil par opération, appel compris |

Sans verrou : une opération finit toujours par se terminer quelque part. Sans attente : chaque opération se termine en un nombre borné de pas de son fil. Tout est prouvé sans axiome.

## Principe

Deux fils empilent en même temps sur la pile de Treiber. Le premier CAS réussi est le point de linéarisation ; l'autre fil recommence.

```mermaid
sequenceDiagram
  participant A as Fil A
  participant H as Tête de pile
  participant B as Fil B
  A->>H: lit la tête, alloue un nœud
  B->>H: lit la tête, alloue un nœud
  B->>H: CAS
  Note over H: la tête change :<br/>push de B effectif
  A->>H: CAS
  Note over A: la tête a changé :<br/>échec, on recommence
  A->>H: relit la tête, alloue un nœud
  A->>H: CAS
```

## Ce qui est prouvé

- `history_legal` : la suite des points de linéarisation est une exécution légale de la structure séquentielle, avec les résultats rendus.
- `protocol` : par fil (par rôle pour SPSC), appel, point de linéarisation de la même opération, puis retour du même résultat.
- `lock_free` (Treiber, Michael-Scott) et `wait_free` (SPSC) : les bornes du tableau.
- `never_blocked` : depuis tout état accessible, chaque fil a un pas activé (`N` > 0 pour SPSC).

<details>
<summary>Pile de Treiber : détail par fichier</summary>

- `spec/Treiber.v` : pile de Treiber dans un modèle d'entrelacements à consistance séquentielle (pas atomiques : lecture de la tête, allocation d'un nœud, lecture d'un nœud, CAS), sans axiome. Prouvés : invariant (la mémoire se lit comme la pile abstraite), `lin_legal` et `history_legal` (la suite des points de linéarisation est une exécution légale de la pile séquentielle, avec les résultats rendus), `protocol` (par fil : appel, point de linéarisation de la même opération, retour du même résultat), `nodes_write_once` et `head_changes_only_at_lin` (obligations à reprendre en mémoire faible).
- `spec/Progress.v` : progression de la pile de Treiber, sans axiome, par un potentiel `phi`. La pile est sans verrou depuis tout état accessible : `never_blocked` (chaque fil a un pas activé) et `lock_free` (tout ordonnancement de `nb` fils de plus de `4 nb (nb + 1)` pas s'exécute et voit une opération se terminer). Les bornes qui suivent ne comptent que des pas exécutés et vaudraient aussi pour une pile bloquante : `phi_descent` et `at_most_4_steps` : sans point de linéarisation, un fil fait au plus 4 pas ; `busy_thread_lin` : un fil qui fait plus de 4 pas voit un point de linéarisation ; `no_return_bound` et `some_op_returns` : pour `nb` fils, tout segment sans retour d'opération a au plus `4 nb (nb + 1)` pas.
- `spec/TestTreiber.v` : exécutions calculées et exploration exhaustive des entrelacements bornés (`vm_compute`) : 3 fils (push, push, pop) jusqu'à 14 pas, 2 fils de deux opérations jusqu'à 18 pas (préfixes : 18 pas ne suffisent pas à terminer les quatre opérations).

</details>

<details>
<summary>File SPSC : détail par fichier</summary>

- `spec/Spsc.v` : file SPSC bornée (anneau de `N` cases, compteurs `rd` et `wr` à un seul écrivain chacun), même modèle, sans axiome. Prouvés pour `N` > 0 : invariant (fenêtre de l'anneau = file abstraite, capacité `N`), `lin_legal`, `history_legal`, `abstraction_correct`, `capacity`, `protocol` (par rôle), discipline d'écriture (`rd_written_by_consumer`, `wr_written_by_producer`, `ring_written_by_producer`).
- `spec/ProgressSpsc.v` : la file SPSC est sans attente, sans axiome. `wait_free` : dans tout segment d'exécution, depuis une configuration quelconque, un fil dont une opération est en cours fait au plus 4 pas sans la voir retourner (5 en comptant l'appel, `wait_free_any`), quels que soient l'autre fil et `N`. Pour `N` > 0, `never_blocked` : depuis tout état accessible chaque fil a un pas activé ; `solo_return` : un fil occupé qui avance seul termine en au plus 5 pas.
- `spec/TestSpsc.v` : exécutions calculées (file pleine, file vide, anneau réutilisé, entrelacement qui voit la file vide), bornes de pas atteintes, et exploration exhaustive en largeur avec ensemble d'états vus : tous les entrelacements d'un producteur (3 ou 4 valeurs) et d'un consommateur (3 ou 4 défilages) pour `N` = 1, 2, 3 (643, 599, 1305 états) ; invariant et légalité de chaque point de linéarisation vérifiés à chaque pas.

</details>

<details>
<summary>File de Michael-Scott : détail par fichier</summary>

- `spec/Msq.v` : file de Michael-Scott (tête, queue, nœuds alloués une fois puis chaînés par CAS), même modèle, sans axiome. L'enfilage aide à avancer la queue en retard ; le défilage ne touche pas à la queue (variante : dans l'algorithme publié le défilage aide aussi, ce qu'exige la libération des nœuds). Prouvés : invariant (la chaîne depuis le nœud factice, la file abstraite = valeurs des nœuds après la tête, invariant de nœud privé par fil), `lin_legal`, `history_legal`, `abstraction_correct`, `protocol` (par fil), `nodes_write_once` et `hd_changes_only_at_lin` (obligations à reprendre en mémoire faible).
- `spec/ProgressMsq.v` : la file de Michael-Scott est sans verrou, sans axiome, depuis tout état accessible. `tail_lags_at_most_one` : la queue est en retard d'au plus un nœud ; `lin_bound` : pour `nb` fils, un segment sans retour d'opération a au plus `nb` points de linéarisation ; `no_return_bound` et `some_op_returns` : un tel segment a au plus `7 nb (nb + 1)` pas ; `never_blocked` : chaque fil a toujours un pas activé ; `lock_free` : tout ordonnancement de plus de `7 nb (nb + 1)` pas s'exécute et voit une opération se terminer.
- `spec/TestMsq.v` : exécutions calculées et exploration exhaustive en largeur des entrelacements bornés (de 158 à 25 071 états selon le scénario : jusqu'à 4 fils, jusqu'à 3 opérations par fil) ; invariant en clair et légalité de chaque point de linéarisation vérifiés à chaque pas.

</details>

## Limites

- Consistance séquentielle seulement : le passage au modèle mémoire C11 n'est pas fait (voir [docs/cadrage.md](docs/cadrage.md#pont-vers-c11)).
- Nœuds jamais libérés ni réutilisés (pas de reprise de mémoire, pas d'ABA) ; la pile de Treiber alloue un nœud à chaque tentative de push.
- La progression est prouvée par segments d'exécution (bornes de pas), pas comme propriété d'exécutions infinies.
- La linéarisabilité est établie par points de linéarisation (`protocol`, `history_legal`) ; le théorème sur les histoires d'appels et de retours (Herlihy et Wing) n'est pas énoncé.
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
