# Cadrage : algorithmes non bloquants (projet 10)

**Français** · [English](cadrage.en.md)

## Périmètre
Pile de Treiber, puis file SPSC bornée, puis progression de Treiber, puis file de Michael-Scott. Modèle : états `cfg` (tête, tas de nœuds écrits une fois, états des fils), pas atomiques par fil (`stepI`), ordonnanceur arbitraire (`step` : un fil quelconque avance). Fantôme `ab` : pile séquentielle abstraite, mise à jour par la spécification `seq_apply` au seul point de linéarisation de l'opération (CAS réussi de push ou de pop, lecture d'une tête nulle pour un pop sur pile vide).

## Énoncés (`spec/Treiber.v`, sans axiome)
- `inv_run` : invariant sur toute exécution ; `abstraction_correct` : la liste chaînée depuis la tête est la pile fantôme.
- `lin_legal` : à chaque point de linéarisation, le résultat rendu est celui de la pile séquentielle sur la pile fantôme.
- `history_legal` : la suite des points de linéarisation, rejouée depuis la pile vide, est une exécution séquentielle légale qui aboutit à la pile fantôme.
- `protocol` : pour chaque fil, les événements suivent Call, Lin (même opération), Ret (même résultat), cycliquement. Le point de linéarisation d'une opération est donc entre son appel et son retour : si un retour précède un appel, le point du premier précède celui du second. Avec `history_legal`, l'argument des points de linéarisation donne la linéarisabilité au sens de Herlihy et Wing (`TreiberHW.linearizable`, section suivante).

## Histoires d'appels et de retours (`spec/HerlihyWing.v`, sans axiome)
Une histoire est une suite d'appels et de réponses. Elle est `linearizable` s'il existe des réponses à ajouter à la fin et une histoire séquentielle légale telles que la complétion (appels sans réponse retirés) ait les mêmes sous-histoires par fil que l'histoire séquentielle, et que son ordre temps réel (`prec`) y soit inclus.
- Opération en cours : si elle est linéarisée, sa réponse est ajoutée ; sinon son appel est retiré. L'ordre temps réel est celui de la complétion : un appel retiré n'est pas dans l'histoire séquentielle.
- Fil réutilisé : une opération est nommée par son fil et son rang dans ce fil.
- `lp_linearizable` : lemme générique, à partir du protocole par fil et de la légalité de la suite des points. Pour l'ordre, dans tout préfixe et pour chaque fil : réponses ≤ points ≤ appels.
- Instances : `TreiberHW`, `SpscHW` (fils = rôles, tout `N > 0`), `MsqHW` ; dans chacune, `well_formed` et `linearizable` pour toute exécution depuis l'état initial.

## File SPSC (`spec/Spsc.v`, sans axiome)
Anneau de `N` cases `buf`, compteurs non bornés `rd` (écrit par le seul consommateur) et `wr` (écrit par le seul producteur) ; case de l'indice `i` : `i mod N` (le débordement des mots machine n'est pas modélisé). Pas atomiques : lecture d'un compteur, lecture ou écriture d'une case. Fantôme `ab` : file séquentielle de capacité `N` (`qapply`, un enfilage sur file pleine rend `Full`). Points de linéarisation : écriture de `wr` (enfilage réussi), lecture de `rd` qui voit `wr - rd >= N` (file pleine), lecture de `wr` égale à `rd` (défilage vide), écriture de `rd` (défilage réussi).
- Invariant : `rd <= wr <= rd + N`, `length ab = wr - rd`, `ab[i] = buf[(rd + i) mod N]`, plus un invariant par état de chaque fil (le producteur écrit une case hors de la fenêtre ; le consommateur lit une case de la fenêtre).
- `inv_run`, `lin_legal`, `history_legal`, `abstraction_correct`, `protocol` (rôles `Producer`/`Consumer`) : mêmes énoncés que pour Treiber.
- `capacity` : sur les compteurs, `rd ≤ wr` et `wr - rd ≤ N` (faux sans le test de file pleine, `spec/TestSpsc.v`).
- Discipline d'écriture : `rd` ne change qu'au point de linéarisation d'un défilage réussi, `wr` qu'à celui d'un enfilage réussi, l'anneau n'est écrit que par le producteur (`rd_written_by_consumer`, `wr_written_by_producer`, `ring_written_by_producer`). Ce sont les obligations à reprendre en mémoire faible : écriture de case en relaxed avant un release sur `wr`, lecture de `wr` en acquire (et symétriquement pour `rd`).
- Tests (`spec/TestSpsc.v`) : exploration en largeur de tous les entrelacements d'un producteur et d'un consommateur à scripts bornés, ensemble d'états vus par table de hachage ; vérifie à chaque pas l'invariant en clair et que chaque point de linéarisation est un pas de la file séquentielle.

## File SPSC en release/acquire (`spec/SpscRA.v`, sans axiome)
Mémoire opérationnelle à vues, sans promesses. Chaque compteur a une suite de messages (valeur, vue) ; une lecture atomique choisit un message quelconque, pas plus ancien que ce que le fil connaît ; une lecture acquire apprend la vue du message, qui n'est celle de l'écrivain que si l'écriture est release. Une vue compte aussi les écritures et les lectures connues de chaque case : lire une case sans connaître toutes ses écritures, ou l'écrire sans connaître tous ses accès, est une course et mène à l'état `Fault`.
- Programme : lecture relâchée de son propre compteur, lecture acquire de celui de l'autre, accès non atomique à la case, écriture release de son compteur. Les quatre ordres entre fils sont un paramètre (`orders`) ; les théorèmes portent sur `RA`.
- Invariant : toute vue (d'un fil ou d'un message) qui connaît la valeur `n` d'un compteur connaît les accès aux cases des `n` premiers éléments (`Good`, compte `cnt`). La fenêtre de l'anneau a au plus `N` éléments, donc aucun accès inconnu ne touche la case visée, y compris après le retour au début.
- `no_race`, `fifo_prefix`, `counters`, `never_blocked`, `protocol` : toute exécution depuis l'état initial, tout `N > 0`.
- `empty_meaning`, `full_meaning` : `Empty` dit que tous les enfilages connus du consommateur sont défilés, `Full` que le producteur ne connaît que « enfilés − `N` » défilages. Une réponse peut être périmée par rapport à l'autre fil (`stale_empty`, `stale_full`) : la linéarisabilité dans l'ordre de la trace n'est pas énoncée ici.
- Exclu : cycles de l'ordre du programme et de la provenance des lectures (prise en compte tardive d'une écriture), comme dans RC11 ; barrières, accès seq_cst, lecture-modification-écriture, absents du programme ; débordement des compteurs. Une écriture atomique va à la fin de l'ordre de modification, sans perte pour un compteur à un seul écrivain (`writer_sees_last`).
- Tests (`spec/TestSpscRA.v`) : retour au début (`wrap_witness`) ; un seul accès relâché parmi les quatre suffit à atteindre une course (`relaxed_publish_races`, `relaxed_wr_load_races`, `relaxed_release_races`, `relaxed_rd_load_races`).

## Progression de Treiber (`spec/Progress.v`, sans axiome)
Potentiel `phi h s` d'un fil dans l'état `s` pour la tête `h` : 4 (résultat à rendre), 3 (au repos), 2 (avant la lecture de la tête), 1 ou 4 (tête lue égale ou non à la tête courante, avant allocation ou lecture de nœud), 0 ou 3 (avant un CAS qui réussirait ou échouerait). Sans point de linéarisation la tête ne change pas et chaque pas d'un fil fait baisser son potentiel d'au moins 1 (un CAS qui échoue renvoie au chargement de la tête, de potentiel plus bas).
- `phi_descent`, `at_most_4_steps` : dans un segment sans point de linéarisation, un fil fait au plus 4 pas. `busy_thread_lin` : un fil qui fait plus de 4 pas dans un segment y voit un point de linéarisation, c'est-à-dire qu'une opération concurrente (ou la sienne) s'est linéarisée.
- `W_descent`, `no_return_bound`, `some_op_returns` : pour `nb` fils, le poids `W` (somme, sur les fils qui n'ont pas fini, de `4 nb + phi`) baisse strictement à chaque pas qui ne rend pas de résultat (un point de linéarisation retire `4 nb` au fil linéarisé et en ajoute au plus 4 à chacun des autres) ; donc un segment sans retour d'opération a au plus `4 nb (nb + 1)` pas.
- `never_blocked`, `lock_free` : depuis tout état accessible, chaque fil a un pas activé (le nœud qu'un pop va lire est alloué) ; tout ordonnancement de `nb` fils de plus de `4 nb (nb + 1)` pas s'exécute en entier et contient un retour d'opération. Sans `never_blocked`, les bornes précédentes vaudraient aussi pour une pile bloquante.
- Segments finis seulement (`seg`, bornes depuis une configuration quelconque) ; preuve constructive, sans argument d'infini.

## Progression de la file SPSC (`spec/ProgressSpsc.v`, sans axiome)
Sans attente. `mu s` borne les pas qu'un fil dans l'état `s` peut encore faire, retour compris (6 au repos, 5 après l'appel, 1 quand le résultat est à rendre) ; chaque pas du fil le fait baisser et les pas de l'autre fil ne le changent pas.
- `mu_descent`, `wait_free`, `wait_free_any`, `returns_within_5` : segments depuis une configuration quelconque ; au plus 4 pas propres sans retour pour une opération en cours, 5 en comptant l'appel. La borne ne dépend ni de l'autre fil ni de `N` ; elle est atteinte (`spec/TestSpsc.v`).
- `never_blocked` : depuis tout état accessible, chaque fil a un pas activé. `solo_return` : un fil occupé qui avance seul voit son opération retourner en au plus 5 pas, où que l'autre se soit arrêté.
- Les boucles de réessai d'un appelant sur `Full` ou `Empty` ne sont pas dans le modèle.

## Choix de modèle
- Un nœud est alloué à chaque tentative de push (écrit une fois, jamais modifié) : le tas est monotone, l'invariant se réduit à une liste chaînée inductive (`Stk`), sans mutation de nœud privé ni raisonnement d'acyclicité. La variante classique (un nœud alloué une fois, champ suivant réécrit à chaque tentative) demande un invariant de nœud privé en plus.
- `spec/Treiber.v` ne libère ni ne réutilise d'adresse : pas d'ABA. La réutilisation est traitée par `spec/Aba.v` (section suivante). La reprise de mémoire rendue au système (pointeurs de danger, époques) est hors périmètre.

## Réutilisation des nœuds et ABA (`spec/Aba.v`, sans axiome)
Programme et étiquettes de `Treiber.v`, plus un allocateur : une liste libre et une adresse fraîche. L'allocation prend un nœud libre quelconque (choix de l'ordonnanceur) ou une adresse fraîche. Un pop réussi rend son nœud par un pas séparé ; un push dont le CAS échoue rend son nœud privé. La tête est lue avec un compteur, incrémenté à chaque CAS réussi ; le paramètre `ver` dit si le CAS compare l'adresse seule ou la paire.
- Hypothèses : compteur non borné ; CAS sur la paire en un pas ; mémoire à type stable (un nœud libéré reste lisible et n'est jamais rendu au système) ; lecture (valeur, suivant) en un pas, écriture en un pas ; allocation et libération atomiques (allocateur idéal) ; adresses en nombre illimité ; consistance séquentielle.
- Fautif (`ver = false`, `spec/TestAba.v`) : push 1, push 2 ; le fil 1 lit la tête n2 et son suivant n1 ; le fil 0 dépile deux fois puis empile 3 dans n2 ; le CAS du fil 1 réussit, rend 2 une seconde fois et place en tête le nœud libre n1. L'histoire n'est pas linéarisable : dans toute histoire linéarisable de la pile, une valeur n'est pas rendue plus souvent qu'empilée (`linearizable_count`).
- Invariant (`ver = true`) : la chaîne depuis la tête porte la pile abstraite ; chaîne et liste libre sans doublon ; un nœud tenu par un fil n'est dans aucune des deux et n'a qu'un détenteur ; un fil qui a lu le compteur `g` a `g <= tag`, et `g = tag` entraîne que la tête et le nœud lus sont inchangés.
- `rinv_run`, `lin_legal`, `history_legal`, `protocol`, `linearizable` (par `lp_linearizable`), `memory_safety`, `never_blocked`.
- Témoin : le même ordonnancement avec le compteur ; le nœud n2 porte 2, puis 3, puis 4, et le CAS en retard échoue.
- Non traité : progression, débordement du compteur, C11, libération vers le système.

## File de Michael-Scott (`spec/Msq.v`, sans axiome)
Mémoire : tas de nœuds (valeur, suivant), pointeurs `hd` (tête : nœud factice déjà consommé) et `tl` (queue, éventuellement en retard). Un nœud est alloué une fois avec un suivant nul ; son suivant passe une seule fois de nul à une adresse (CAS de l'enfilage) ; sa valeur ne change jamais. Fantômes : `ns` (nœuds chaînés depuis le factice, dans l'ordre) et `ab` (file abstraite). Pas atomiques : allocation, lecture de `tl`, d'un suivant, d'une tête, d'une valeur, CAS sur le suivant du dernier nœud, CAS sur `tl`, CAS sur `hd`.
- Points de linéarisation : enfilage = réussite du CAS sur le suivant du dernier nœud (le fil avance ensuite `tl` ; un fil qui voit `tl` en retard l'avance avant de réessayer) ; défilage vide = lecture d'un suivant nul ; défilage réussi = réussite du CAS sur `hd`. Le défilage ne touche pas à `tl` : la queue peut rester derrière la tête, ce qui est sans danger sans libération de nœuds.
- Invariant : la chaîne `ns` est liée depuis le factice jusqu'à un nœud de suivant nul, sans doublon ; `ns = pre ++ hd :: post` et `ab` = valeurs de `post` ; `tl` appartient à `ns` ; invariant par état de fil (nœud privé jamais chaîné ni partagé entre fils ; tête lue toujours dépassée ou égale à la tête courante).
- `inv_run`, `lin_legal`, `history_legal`, `abstraction_correct`, `protocol` : mêmes énoncés que pour Treiber (`protocol` compte aussi l'état « linéarisé, queue à avancer » du fil enfileur).
- `nodes_write_once` : la valeur d'un nœud est figée et son suivant ne change plus une fois non nul ; `hd_changes_only_at_lin` : la tête ne change qu'à un point de linéarisation de défilage réussi.
- Tests (`spec/TestMsq.v`) : exploration en largeur de tous les entrelacements de scénarios bornés (de deux enfileurs à quatre fils) ; invariant calculable vérifié à chaque pas et légalité de chaque point de linéarisation.

## Progression de la file de Michael-Scott (`spec/ProgressMsq.v`, sans axiome)
Sans verrou, depuis tout état accessible. La queue est en retard d'au plus un nœud (`tail_lags_at_most_one`) : chaque CAS réussi sur `tl` annule ce retard, donc consomme un enfilage déjà linéarisé. Potentiel `phi d q m s` d'un fil (tête `d`, queue `q`, tas `m`) : au plus 7 ; sans point de linéarisation, chaque pas du fil le fait baisser et les pas des autres ne l'augmentent pas (la tête est fixe, le retard de la queue ne peut que s'annuler).
- `lin_bound` : dans un segment sans retour d'opération, chaque fil linéarise au plus une fois, donc au plus `nb` points de linéarisation.
- `W_descent`, `no_return_bound`, `some_op_returns` : le poids `W` (somme de `phi`, plus `7 nb` par fil dont l'opération n'est pas linéarisée) baisse strictement à chaque pas qui ne rend pas de résultat ; un segment sans retour a au plus `7 nb (nb + 1)` pas. La borne n'est pas optimale.
- `never_blocked` : depuis tout état accessible, chaque fil a un pas activé. `lock_free` : tout ordonnancement de `nb` fils de plus de `7 nb (nb + 1)` pas s'exécute en entier et contient un retour d'opération.
- Pas d'attente bornée par fil (sans verrou, pas sans attente) ; segments finis seulement.

## Pont vers C11
File SPSC : sûreté prouvée dans le modèle release/acquire de `spec/SpscRA.v`. La correspondance de ce modèle avec C11 (ou RC11) et avec un code C compilé n'est pas prouvée.

Pile de Treiber et file de Michael-Scott : hors périmètre, non prouvé. Ce que le modèle isole pour une preuve ultérieure : les nœuds sont écrits une fois avant publication (`nodes_write_once`) et la seule case partagée modifiée est la tête, aux seuls points de linéarisation (`head_changes_only_at_lin`). En C11, il faudrait : lecture de tête en acquire, CAS en release (au moins), écritures de nœud non atomiques avant le CAS ; la relation happens-before du release vers l'acquire rend les lectures de nœud sans course. Une preuve complète passe par une logique de séparation pour C11 (Iris/iRC11) ou par un modèle axiomatique de la preuve des événements ; non commencée.

## État de l'art
Vérifications manuelles de Treiber, Michael-Scott et de files MPMC sous C11 par Iris/iRC11 (PLDI 2024 et 2025) ; aucun outil de synthèse trouvé.

## Suite possible
Progression en exécution infinie (flux), progression de la variante à nœuds réutilisés, lecture-modification-écriture dans le modèle release/acquire puis pile de Treiber, linéarisabilité faible (ordre happens-before) de la file SPSC.
