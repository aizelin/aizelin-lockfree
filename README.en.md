# aizelin-lockfree

[Français](README.md) · **English**

Aizelin project 10: lock-free algorithms proved in Rocq. Scoping: [docs/cadrage.en.md](docs/cadrage.en.md). License: [Apache-2.0](LICENSE).

## Status
- `spec/Treiber.v`: Treiber stack in a sequentially consistent interleaving model (atomic steps: head load, node allocation, node read, CAS), axiom-free. Proved: invariant (memory reads as the abstract stack), `lin_legal` and `history_legal` (the sequence of linearization points is a legal run of the sequential stack, with the returned results), `protocol` (per thread: call, linearization point of the same operation, return of the same result), `nodes_write_once` and `head_changes_only_at_lin` (obligations to carry over to weak memory).
- `spec/TestTreiber.v`: computed runs and exhaustive exploration of bounded interleavings (`vm_compute`): 3 threads (push, push, pop) up to 14 steps, 2 threads with two operations each up to 18 steps.
- `spec/Spsc.v`: bounded SPSC queue (ring of `N` cells, counters `rd` and `wr` with a single writer each), same model, axiom-free. Proved: invariant (ring window = abstract queue, capacity `N`), `lin_legal`, `history_legal`, `abstraction_correct`, `capacity`, `protocol` (per role), write discipline (`rd_written_by_consumer`, `wr_written_by_producer`, `ring_written_by_producer`).
- `spec/TestSpsc.v`: computed runs (full queue, empty queue, reused ring, interleaving that sees the empty queue), step bounds reached, and exhaustive breadth-first exploration with a seen-state set: all interleavings of one producer (3 or 4 values) and one consumer (3 or 4 dequeues) for `N` = 1, 2, 3 (643, 599, 1305 states); the invariant and the legality of each linearization point are checked at every step.
- `spec/ProgressSpsc.v`: the SPSC queue is wait-free, no axioms. `wait_free`: in any execution segment, from an arbitrary configuration, a thread with a pending operation takes at most 4 steps without it returning (5 counting the call, `wait_free_any`), whatever the other thread does and for any `N`. `never_blocked`: from every reachable state each thread has an enabled step; `solo_return`: a busy thread running alone returns within 5 steps.
- `spec/Progress.v`: progress of the Treiber stack, axiom-free, through a potential `phi`. `phi_descent` and `at_most_4_steps`: without a linearization point a thread takes at most 4 steps; `busy_thread_lin`: a thread taking more than 4 steps sees a linearization point; `no_return_bound` and `some_op_returns`: for `nb` threads, any segment without an operation return has at most `4 nb (nb + 1)` steps.
- `spec/Msq.v`: Michael-Scott queue (head, tail, nodes allocated once then linked by CAS), same model, axiom-free. Enqueue helps advance a lagging tail; dequeue never touches the tail. Proved: invariant (chain from the dummy node, abstract queue = values of the nodes after the head, per-thread private-node invariant), `lin_legal`, `history_legal`, `abstraction_correct`, `protocol` (per thread), `nodes_write_once` and `hd_changes_only_at_lin` (obligations to carry over to weak memory).
- `spec/ProgressMsq.v`: the Michael-Scott queue is lock-free, without axioms, from every reachable state. `tail_lags_at_most_one`: the tail lags by at most one node; `lin_bound`: for `nb` threads, a segment with no operation return has at most `nb` linearization points; `no_return_bound` and `some_op_returns`: such a segment has at most `7 nb (nb + 1)` steps; `never_blocked`: every thread always has an enabled step; `lock_free`: every schedule of more than `7 nb (nb + 1)` steps runs and sees an operation complete.
- `spec/TestMsq.v`: computed runs and exhaustive breadth-first exploration of bounded interleavings (158 to 25,071 states depending on the scenario: up to 4 threads, up to 3 operations per thread); invariant in the clear and legality of each linearization point checked at every step.

## Building
`bash scripts/build.sh` (Rocq 9.2, opam switch `riscv-verified`, under `scripts/rocq-guard.py`); documentation: `python3 scripts/check-docs.py`.

## Limits
Sequential consistency only: the step to the C11 memory model is not done (see [docs/cadrage.en.md](docs/cadrage.en.md#bridge-to-c11)). Nodes are never freed or reused (no memory reclamation, no ABA); the Treiber stack allocates one node per push attempt. Progress is proved over execution segments (step bounds), not as a property of infinite executions. A caller's retry loops on `Full` or `Empty` of the SPSC queue are not part of the model. No executable code: the model is a specification.

## License
[Apache License 2.0](LICENSE): free use, commercial included; patent grant included.
