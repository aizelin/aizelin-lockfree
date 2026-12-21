# Cadrage : algorithmes sans attente (projet 10)

**Français** · [English](cadrage.en.md)

## Périmètre
Pile de Treiber, première brique. Modèle : états `cfg` (tête, tas de nœuds écrits une fois, états des fils), pas atomiques par fil (`stepI`), ordonnanceur arbitraire (`step` : un fil quelconque avance). Fantôme `ab` : pile séquentielle abstraite, mise à jour par la spécification `seq_apply` au seul point de linéarisation de l'opération (CAS réussi de push ou de pop, lecture d'une tête nulle pour un pop sur pile vide).

## Énoncés (`spec/Treiber.v`, sans axiome)
- `inv_run` : invariant sur toute exécution ; `abstraction_correct` : la liste chaînée depuis la tête est la pile fantôme.
- `lin_legal` : à chaque point de linéarisation, le résultat rendu est celui de la pile séquentielle sur la pile fantôme.
- `history_legal` : la suite des points de linéarisation, rejouée depuis la pile vide, est une exécution séquentielle légale qui aboutit à la pile fantôme.
- `protocol` : pour chaque fil, les événements suivent Call, Lin (même opération), Ret (même résultat), cycliquement. Le point de linéarisation d'une opération est donc entre son appel et son retour : si un retour précède un appel, le point du premier précède celui du second. Avec `history_legal`, c'est la linéarisabilité au sens de Herlihy et Wing.

## Choix de modèle
- Un nœud est alloué à chaque tentative de push (écrit une fois, jamais modifié) : le tas est monotone, l'invariant se réduit à une liste chaînée inductive (`Stk`), sans mutation de nœud privé ni raisonnement d'acyclicité. La variante classique (un nœud alloué une fois, champ suivant réécrit à chaque tentative) demande un invariant de nœud privé en plus.
- Pas de libération ni de réutilisation d'adresse : pas d'ABA. La reprise de mémoire (pointeurs de danger, époques) est hors périmètre.

## Pont vers C11
Hors périmètre, non prouvé. Ce que le modèle isole pour une preuve ultérieure : les nœuds sont écrits une fois avant publication (`nodes_write_once`) et la seule case partagée modifiée est la tête, aux seuls points de linéarisation (`head_changes_only_at_lin`). En C11, il faudrait : lecture de tête en acquire, CAS en release (au moins), écritures de nœud non atomiques avant le CAS ; la relation happens-before du release vers l'acquire rend les lectures de nœud sans course. Une preuve complète passe par une logique de séparation pour C11 (Iris/iRC11) ou par un modèle axiomatique de la preuve des événements ; non commencée.

## État de l'art
Vérifications manuelles de Treiber, Michael-Scott et de files MPMC sous C11 par Iris/iRC11 (PLDI 2024 et 2025) ; aucun outil de synthèse trouvé.

## Suite possible
File SPSC, file de Michael-Scott (point de linéarisation non fixe : l'aide entre fils), progression (lock-freedom : un CAS qui échoue implique qu'un autre a réussi), variante à nœud réutilisé.
