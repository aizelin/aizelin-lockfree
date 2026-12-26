# Scoping: lock-free algorithms (project 10)

[Français](cadrage.md) · **English**

## Scope
Treiber stack, then a bounded SPSC queue, then progress of the Treiber stack, then the Michael-Scott queue. Model: states `cfg` (head, write-once node heap, thread states), atomic per-thread steps (`stepI`), arbitrary scheduler (`step`: any thread advances). Ghost `ab`: abstract sequential stack, updated by the specification `seq_apply` at the single linearization point of each operation (successful CAS of push or pop, reading a null head for a pop on an empty stack).

## Statements (`spec/Treiber.v`, axiom-free)
- `inv_run`: invariant on every run; `abstraction_correct`: the linked list from the head is the ghost stack.
- `lin_legal`: at each linearization point the returned result is the sequential stack's result on the ghost stack.
- `history_legal`: the sequence of linearization points, replayed from the empty stack, is a legal sequential run ending at the ghost stack.
- `protocol`: for each thread, events follow Call, Lin (same operation), Ret (same result), cyclically. An operation's linearization point is therefore between its call and its return: if one return precedes another call, the former's point precedes the latter's. Together with `history_legal`, the linearization-point argument gives linearizability in the sense of Herlihy and Wing (`TreiberHW.linearizable`, next section).

## Call and return histories (`spec/HerlihyWing.v`, axiom-free)
A history is a sequence of calls and responses. It is `linearizable` if there are responses to append and a legal sequential history such that the completion (calls without a response removed) has the same per-thread subhistories as the sequential history, and its real-time order (`prec`) is included in it.
- Pending operation: if it is linearized, its response is appended; otherwise its call is removed. The real-time order is that of the completion: a removed call is not in the sequential history.
- Reused thread: an operation is named by its thread and its rank in that thread.
- `lp_linearizable`: generic lemma, from the per-thread protocol and the legality of the sequence of points. For the order, in every prefix and for each thread: responses ≤ points ≤ calls.
- Instances: `TreiberHW`, `SpscHW` (threads = roles, every `N > 0`), `MsqHW`; in each, `well_formed` and `linearizable` for every execution from the initial state.

## SPSC queue (`spec/Spsc.v`, axiom-free)
Ring of `N` cells `buf`, unbounded counters `rd` (written by the consumer only) and `wr` (written by the producer only); the cell of index `i` is `i mod N` (machine-word overflow is not modelled). Atomic steps: counter read, cell read or write. Ghost `ab`: sequential queue of capacity `N` (`qapply`, an enqueue on a full queue returns `Full`). Linearization points: write of `wr` (successful enqueue), read of `rd` seeing `wr - rd >= N` (full queue), read of `wr` equal to `rd` (empty dequeue), write of `rd` (successful dequeue).
- Invariant: `rd <= wr <= rd + N`, `length ab = wr - rd`, `ab[i] = buf[(rd + i) mod N]`, plus a per-state invariant for each thread (the producer writes a cell outside the window; the consumer reads a cell inside the window).
- `inv_run`, `lin_legal`, `history_legal`, `abstraction_correct`, `protocol` (roles `Producer`/`Consumer`): same statements as for Treiber.
- `capacity`: on the counters, `rd ≤ wr` and `wr - rd ≤ N` (false without the full-queue test, `spec/TestSpsc.v`).
- Write discipline: `rd` changes only at the linearization point of a successful dequeue, `wr` only at that of a successful enqueue, the ring is written by the producer only (`rd_written_by_consumer`, `wr_written_by_producer`, `ring_written_by_producer`). These are the obligations to carry over to weak memory: relaxed cell write before a release on `wr`, acquire read of `wr` (and symmetrically for `rd`).
- Tests (`spec/TestSpsc.v`): breadth-first exploration of all interleavings of one producer and one consumer with bounded scripts, seen states kept in a hash table; at every step it checks the invariant in plain terms and that each linearization point is a step of the sequential queue.

## SPSC queue under release/acquire (`spec/SpscRA.v`, axiom-free)
Operational view-based memory, without promises. Each counter has a sequence of messages (value, view); an atomic load picks any message not older than what the thread knows; an acquire load learns the view of the message, which is the writer's view only if the store is a release. A view also counts the known writes and reads of each cell: reading a cell without knowing all its writes, or writing it without knowing all its accesses, is a race and leads to the `Fault` state.
- Program: relaxed load of one's own counter, acquire load of the other's, non-atomic cell access, release store to one's own counter. The four cross-thread orders are a parameter (`orders`); the theorems are about `RA`.
- Invariant: every view (of a thread or of a message) that knows value `n` of a counter knows the cell accesses of the first `n` elements (`Good`, count `cnt`). The ring window has at most `N` elements, so no unknown access touches the target cell, including after wrap-around.
- `no_race`, `fifo_prefix`, `counters`, `never_blocked`, `protocol`: every execution from the initial state, every `N > 0`.
- `empty_meaning`, `full_meaning`: `Empty` says that all enqueues known to the consumer have been dequeued, `Full` that the producer knows of only "enqueued − `N`" dequeues. An answer may be stale with respect to the other thread (`stale_empty`, `stale_full`): linearizability in trace order is not stated here.
- Excluded: cycles of program order and reads-from (load buffering), as in RC11; fences, seq_cst accesses and read-modify-writes, absent from the program; counter overflow. An atomic store goes to the end of the modification order, with no loss for a single-writer counter (`writer_sees_last`).
- Tests (`spec/TestSpscRA.v`): wrap-around (`wrap_witness`); relaxing any single one of the four accesses is enough to reach a race (`relaxed_publish_races`, `relaxed_wr_load_races`, `relaxed_release_races`, `relaxed_rd_load_races`).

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
- `spec/Treiber.v` never frees or reuses an address: no ABA. Reuse is handled by `spec/Aba.v` (next section). Reclaiming memory to the system (hazard pointers, epochs) is out of scope.

## Node reuse and ABA (`spec/Aba.v`, axiom-free)
Program and labels of `Treiber.v`, plus an allocator: a free list and a fresh address. Allocation takes any free node (scheduler's choice) or a fresh address. A successful pop frees its node in a separate step; a push whose CAS fails frees its private node. The head is read with a counter, incremented at each successful CAS; the parameter `ver` says whether the CAS compares the address only or the pair.
- Assumptions: unbounded counter; single-step CAS on the pair; type-stable memory (a freed node stays readable and is never returned to the system); (value, next) read in one step and written in one step; atomic allocation and freeing (ideal allocator); unbounded number of addresses; sequential consistency.
- Broken (`ver = false`, `spec/TestAba.v`): push 1, push 2; thread 1 reads head n2 and its next n1; thread 0 pops twice then pushes 3 into n2; thread 1's CAS succeeds, returns 2 a second time and makes the free node n1 the head. The history is not linearizable: in any linearizable stack history a value is not returned more often than it was pushed (`linearizable_count`).
- Invariant (`ver = true`): the chain from the head carries the abstract stack; chain and free list have no duplicate; a node held by a thread is in neither and has a single holder; a thread that read counter `g` has `g <= tag`, and `g = tag` implies the head and node it read are unchanged.
- `rinv_run`, `lin_legal`, `history_legal`, `protocol`, `linearizable` (through `lp_linearizable`), `memory_safety`, `never_blocked`.
- Witness: the same schedule with the counter; node n2 holds 2, then 3, then 4, and the late CAS fails.
- Not covered: progress, counter overflow, C11, freeing to the system.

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
SPSC queue: safety proved in the release/acquire model of `spec/SpscRA.v`. The correspondence of this model with C11 (or RC11) and with compiled C code is not proved.

Treiber stack and Michael-Scott queue: out of scope, not proved. What the model isolates for a later proof: nodes are written once before publication (`nodes_write_once`) and the only shared cell modified is the head, at linearization points only (`head_changes_only_at_lin`). In C11 one would need: acquire head load, (at least) release CAS, non-atomic node writes before the CAS; the release-to-acquire happens-before makes node reads race-free. A full proof goes through a C11 separation logic (Iris/iRC11) or an axiomatic event-structure model; not started.

## Related work
Manual verifications of Treiber, Michael-Scott and MPMC queues under C11 in Iris/iRC11 (PLDI 2024 and 2025); no synthesis tool found.

## Possible next steps
Progress on infinite executions (streams), progress of the node-reuse variant, read-modify-writes in the release/acquire model then the Treiber stack, weak linearizability (happens-before order) of the SPSC queue.
