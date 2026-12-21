# Scoping: lock-free algorithms (project 10)

[Français](cadrage.md) · **English**

## Scope
Treiber stack, then a bounded SPSC queue, then progress of the Treiber stack. Model: states `cfg` (head, write-once node heap, thread states), atomic per-thread steps (`stepI`), arbitrary scheduler (`step`: any thread advances). Ghost `ab`: abstract sequential stack, updated by the specification `seq_apply` at the single linearization point of each operation (successful CAS of push or pop, reading a null head for a pop on an empty stack).

## Statements (`spec/Treiber.v`, axiom-free)
- `inv_run`: invariant on every run; `abstraction_correct`: the linked list from the head is the ghost stack.
- `lin_legal`: at each linearization point the returned result is the sequential stack's result on the ghost stack.
- `history_legal`: the sequence of linearization points, replayed from the empty stack, is a legal sequential run ending at the ghost stack.
- `protocol`: for each thread, events follow Call, Lin (same operation), Ret (same result), cyclically. An operation's linearization point is therefore between its call and its return: if one return precedes another call, the former's point precedes the latter's. Together with `history_legal`, this is linearizability in the sense of Herlihy and Wing.

## SPSC queue (`spec/Spsc.v`, axiom-free)
Ring of `N` cells `buf`, unbounded counters `rd` (written by the consumer only) and `wr` (written by the producer only); the cell of index `i` is `i mod N` (machine-word overflow is not modelled). Atomic steps: counter read, cell read or write. Ghost `ab`: sequential queue of capacity `N` (`qapply`, an enqueue on a full queue returns `Full`). Linearization points: write of `wr` (successful enqueue), read of `rd` seeing `wr - rd >= N` (full queue), read of `wr` equal to `rd` (empty dequeue), write of `rd` (successful dequeue).
- Invariant: `rd <= wr <= rd + N`, `length ab = wr - rd`, `ab[i] = buf[(rd + i) mod N]`, plus a per-state invariant for each thread (the producer writes a cell outside the window; the consumer reads a cell inside the window).
- `inv_run`, `lin_legal`, `history_legal`, `abstraction_correct`, `capacity`, `protocol` (roles `Producer`/`Consumer`): same statements as for Treiber.
- Write discipline: `rd` changes only at the linearization point of a successful dequeue, `wr` only at that of a successful enqueue, the ring is written by the producer only (`rd_written_by_consumer`, `wr_written_by_producer`, `ring_written_by_producer`). These are the obligations to carry over to weak memory: relaxed cell write before a release on `wr`, acquire read of `wr` (and symmetrically for `rd`).
- Tests (`spec/TestSpsc.v`): breadth-first exploration of all interleavings of one producer and one consumer with bounded scripts, seen states kept in a hash table; at every step it checks the invariant in plain terms and that each linearization point is a step of the sequential queue.

## Treiber progress (`spec/Progress.v`, axiom-free)
Potential `phi h s` of a thread in state `s` for head `h`: 4 (result to return), 3 (idle), 2 (before the head read), 1 or 4 (head read equal or not to the current head, before allocation or node read), 0 or 3 (before a CAS that would succeed or fail). Without a linearization point the head does not change and every thread step lowers its potential by at least 1 (a failed CAS goes back to the head load, which has lower potential).
- `phi_descent`, `at_most_4_steps`: in a segment without a linearization point, a thread takes at most 4 steps. `busy_thread_lin`: a thread taking more than 4 steps in a segment sees a linearization point there, i.e. a concurrent operation (or its own) was linearized.
- `W_descent`, `no_return_bound`, `some_op_returns`: for `nb` threads, the weight `W` (sum, over unfinished threads, of `4 nb + phi`) strictly decreases at every step that does not return a result (a linearization point removes `4 nb` from the linearized thread and adds at most 4 to each other thread); hence a segment without an operation return has at most `4 nb (nb + 1)` steps.
- Finite segments only (`seg`, from any configuration); constructive proof, no infinity argument. No analogous theorem for the SPSC queue (it is wait-free, except caller-side retry loops on `Full` and `Empty`, which are not part of the model).

## Modelling choices
- A node is allocated at each push attempt (written once, never modified): the heap is monotone and the invariant reduces to an inductive linked list (`Stk`), with no private-node mutation or acyclicity argument. The classic variant (one node allocated once, `next` rewritten on each attempt) needs an extra private-node invariant.
- No freeing or address reuse: no ABA. Memory reclamation (hazard pointers, epochs) is out of scope.

## Bridge to C11
Out of scope, not proved. What the model isolates for a later proof: nodes are written once before publication (`nodes_write_once`) and the only shared cell modified is the head, at linearization points only (`head_changes_only_at_lin`). In C11 one would need: acquire head load, (at least) release CAS, non-atomic node writes before the CAS; the release-to-acquire happens-before makes node reads race-free. A full proof goes through a C11 separation logic (Iris/iRC11) or an axiomatic event-structure model; not started.

## Related work
Manual verifications of Treiber, Michael-Scott and MPMC queues under C11 in Iris/iRC11 (PLDI 2024 and 2025); no synthesis tool found.

## Possible next steps
Michael-Scott queue (non-fixed linearization point: helping between threads), progress on infinite executions (streams), reused-node variant, C11 bridge for the SPSC queue.
