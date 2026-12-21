# Scoping: lock-free algorithms (project 10)

[Français](cadrage.md) · **English**

## Scope
Treiber stack, first building block. Model: states `cfg` (head, write-once node heap, thread states), atomic per-thread steps (`stepI`), arbitrary scheduler (`step`: any thread advances). Ghost `ab`: abstract sequential stack, updated by the specification `seq_apply` at the single linearization point of each operation (successful CAS of push or pop, reading a null head for a pop on an empty stack).

## Statements (`spec/Treiber.v`, axiom-free)
- `inv_run`: invariant on every run; `abstraction_correct`: the linked list from the head is the ghost stack.
- `lin_legal`: at each linearization point the returned result is the sequential stack's result on the ghost stack.
- `history_legal`: the sequence of linearization points, replayed from the empty stack, is a legal sequential run ending at the ghost stack.
- `protocol`: for each thread, events follow Call, Lin (same operation), Ret (same result), cyclically. An operation's linearization point is therefore between its call and its return: if one return precedes another call, the former's point precedes the latter's. Together with `history_legal`, this is linearizability in the sense of Herlihy and Wing.

## Modelling choices
- A node is allocated at each push attempt (written once, never modified): the heap is monotone and the invariant reduces to an inductive linked list (`Stk`), with no private-node mutation or acyclicity argument. The classic variant (one node allocated once, `next` rewritten on each attempt) needs an extra private-node invariant.
- No freeing or address reuse: no ABA. Memory reclamation (hazard pointers, epochs) is out of scope.

## Bridge to C11
Out of scope, not proved. What the model isolates for a later proof: nodes are written once before publication (`nodes_write_once`) and the only shared cell modified is the head, at linearization points only (`head_changes_only_at_lin`). In C11 one would need: acquire head load, (at least) release CAS, non-atomic node writes before the CAS; the release-to-acquire happens-before makes node reads race-free. A full proof goes through a C11 separation logic (Iris/iRC11) or an axiomatic event-structure model; not started.

## Related work
Manual verifications of Treiber, Michael-Scott and MPMC queues under C11 in Iris/iRC11 (PLDI 2024 and 2025); no synthesis tool found.

## Possible next steps
SPSC queue, Michael-Scott queue (non-fixed linearization point: helping between threads), progress (lock-freedom: a failed CAS implies another succeeded), reused-node variant.
