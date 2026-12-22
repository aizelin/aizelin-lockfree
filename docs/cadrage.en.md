# Scoping: lock-free algorithms (project 10)

[Français](cadrage.md) · **English**

## Scope
Treiber stack, then a bounded SPSC queue, then progress of the Treiber stack, then the Michael-Scott queue. Model: states `cfg` (head, write-once node heap, thread states), atomic per-thread steps (`stepI`), arbitrary scheduler (`step`: any thread advances). Ghost `ab`: abstract sequential stack, updated by the specification `seq_apply` at the single linearization point of each operation (successful CAS of push or pop, reading a null head for a pop on an empty stack).

## Statements (`spec/Treiber.v`, axiom-free)
- `inv_run`: invariant on every run; `abstraction_correct`: the linked list from the head is the ghost stack.
- `lin_legal`: at each linearization point the returned result is the sequential stack's result on the ghost stack.
- `history_legal`: the sequence of linearization points, replayed from the empty stack, is a legal sequential run ending at the ghost stack.
- `protocol`: for each thread, events follow Call, Lin (same operation), Ret (same result), cyclically. An operation's linearization point is therefore between its call and its return: if one return precedes another call, the former's point precedes the latter's. Together with `history_legal`, the linearization-point argument gives linearizability in the sense of Herlihy and Wing; this last step is not formalised in Rocq.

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
- `never_blocked`, `lock_free`: from every reachable state each thread has an enabled step (the node a pop is about to read is allocated); every schedule of more than `4 nb (nb + 1)` steps of `nb` threads runs entirely and contains an operation return. Without `never_blocked`, the bounds above would also hold for a blocking stack.
- Finite segments only (`seg`, bounds from any configuration); constructive proof, no infinity argument.

## SPSC progress (`spec/ProgressSpsc.v`, axiom-free)
Wait-free. `mu s` bounds the steps a thread in state `s` can still take, return included (6 idle, 5 after the call, 1 when the result is to be returned); each step of the thread lowers it and steps of the other thread leave it unchanged.
- `mu_descent`, `wait_free`, `wait_free_any`, `returns_within_5`: segments from an arbitrary configuration; at most 4 own steps without a return for a pending operation, 5 counting the call. The bound depends neither on the other thread nor on `N`; it is reached (`spec/TestSpsc.v`).
- `never_blocked`: from every reachable state, each thread has an enabled step. `solo_return`: a busy thread running alone returns within 5 steps, wherever the other one stopped.
- A caller's retry loops on `Full` or `Empty` are not part of the model.

## Modelling choices
- A node is allocated at each push attempt (written once, never modified): the heap is monotone and the invariant reduces to an inductive linked list (`Stk`), with no private-node mutation or acyclicity argument. The classic variant (one node allocated once, `next` rewritten on each attempt) needs an extra private-node invariant.
- No freeing or address reuse: no ABA. Memory reclamation (hazard pointers, epochs) is out of scope.

## Michael-Scott queue (`spec/Msq.v`, axiom-free)
Memory: heap of nodes (value, next), pointers `hd` (head: dummy node already consumed) and `tl` (tail, possibly lagging). A node is allocated once with a null next; its next goes once from null to an address (enqueue CAS); its value never changes. Ghosts: `ns` (nodes linked from the dummy, in order) and `ab` (abstract queue). Atomic steps: allocation, reading `tl`, a next, a head, a value, CAS on the last node's next, CAS on `tl`, CAS on `hd`.
- Linearization points: enqueue = successful CAS on the last node's next (the thread then advances `tl`; a thread that sees a lagging `tl` advances it before retrying); empty dequeue = reading a null next; successful dequeue = successful CAS on `hd`. Dequeue never touches `tl`: the tail may stay behind the head, which is harmless without node freeing.
- Invariant: the chain `ns` is linked from the dummy to a node with a null next, without duplicates; `ns = pre ++ hd :: post` and `ab` = values of `post`; `tl` belongs to `ns`; per-thread-state invariant (a private node is never linked nor shared between threads; a head that was read is always passed or equal to the current head).
- `inv_run`, `lin_legal`, `history_legal`, `abstraction_correct`, `protocol`: same statements as for Treiber (`protocol` also covers the enqueuer's "linearized, tail to advance" state).
- `nodes_write_once`: a node's value is frozen and its next never changes once non-null; `hd_changes_only_at_lin`: the head changes only at the linearization point of a successful dequeue.
- Tests (`spec/TestMsq.v`): breadth-first exploration of all interleavings of bounded scenarios (from two enqueuers to four threads); computable invariant checked at every step and legality of each linearization point.

## Michael-Scott queue progress (`spec/ProgressMsq.v`, axiom-free)
Lock-free, from every reachable state. The tail lags by at most one node (`tail_lags_at_most_one`): each successful CAS on `tl` cancels that lag, hence consumes an already linearized enqueue. Potential `phi d q m s` of a thread (head `d`, tail `q`, heap `m`): at most 7; without a linearization point, each step of the thread lowers it and the steps of others never raise it (the head is fixed, the tail lag can only vanish).
- `lin_bound`: in a segment with no operation return, each thread linearizes at most once, hence at most `nb` linearization points.
- `W_descent`, `no_return_bound`, `some_op_returns`: the weight `W` (sum of `phi`, plus `7 nb` per thread whose operation is not linearized) strictly decreases at every step that returns no result; a segment without a return has at most `7 nb (nb + 1)` steps. The bound is not tight.
- `never_blocked`: from every reachable state each thread has an enabled step. `lock_free`: every schedule of `nb` threads longer than `7 nb (nb + 1)` steps runs to completion and contains an operation return.
- No per-thread step bound (lock-free, not wait-free); finite segments only.

## Bridge to C11
Out of scope, not proved. What the model isolates for a later proof: nodes are written once before publication (`nodes_write_once`) and the only shared cell modified is the head, at linearization points only (`head_changes_only_at_lin`). In C11 one would need: acquire head load, (at least) release CAS, non-atomic node writes before the CAS; the release-to-acquire happens-before makes node reads race-free. A full proof goes through a C11 separation logic (Iris/iRC11) or an axiomatic event-structure model; not started.

## Related work
Manual verifications of Treiber, Michael-Scott and MPMC queues under C11 in Iris/iRC11 (PLDI 2024 and 2025); no synthesis tool found.

## Possible next steps
Progress on infinite executions (streams), reused-node variant, C11 bridge for the SPSC queue.
