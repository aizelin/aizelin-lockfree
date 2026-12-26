<div align="center">

# aizelin-lockfree

[Français](README.fr.md) · **English**

**A non-blocking stack and two queues, modelled and proved in Rocq.**<br/>
The results returned are those of the sequential structure, and some operation always ends up completing.

[![License: Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-blue)](LICENSE)
![Rocq: 9.2](https://img.shields.io/badge/Rocq-9.2-c2410c)
![scope: model only](https://img.shields.io/badge/scope-model%20only-283272)

[At a glance](#at-a-glance) · [How it works](#how-it-works) · [Theorems](#what-is-proved) · [Limits](#limits) · [Building](#building)

</div>

---

> [!IMPORTANT]
> **Model only, no executable code.** Memory is sequentially consistent; only the safety of the SPSC queue is also proved under a release/acquire memory. No model is formally related to C11.

## At a glance

| Structure | Correctness | Progress | Proved bound |
|---|---|---|---|
| Treiber stack, nodes never freed | `linearizable`, `history_legal`, `protocol` | lock-free | more than `4 nb (nb + 1)` steps of `nb` threads: an operation completes |
| Michael-Scott queue (variant), nodes never freed | `linearizable`, `history_legal`, `protocol` | lock-free | more than `7 nb (nb + 1)` steps of `nb` threads: an operation completes |
| Bounded SPSC queue, one producer and one consumer | `linearizable`, `history_legal`, `protocol`, `capacity` | wait-free | at most 5 steps of a thread per operation, call included |
| The same SPSC queue under release/acquire | `no_race`, `fifo_prefix`, `protocol` | no bound proved | |
| Treiber stack with node reuse and a version counter | `linearizable`, `history_legal`, `protocol`, `memory_safety` | no bound proved | |

Lock-free: some operation always ends up completing. Wait-free: every operation completes within a bounded number of steps of its own thread. Everything is proved without axioms.

## How it works

Two threads push onto the Treiber stack at the same time. The first successful CAS is the linearization point; the other thread starts again. In this trace nodes are never freed; with node reuse, the head also carries a version counter (see [Node reuse and ABA](#node-reuse-and-aba)).

<p align="center">
  <img alt="Two threads push onto the Treiber stack: the first successful compare-and-swap takes effect, the other fails and retries; Rocq proves correctness through linearization points and progress bounds, on a model without executable code" src="docs/img/how-it-works.en.svg" width="640">
</p>

## What is proved

- `linearizable`: the call and return history of every finite execution is linearizable in the sense of Herlihy and Wing (`N` > 0 for SPSC).
- `history_legal`: the sequence of linearization points is a legal run of the sequential structure, with the returned results.
- `protocol`: per thread (per role for SPSC), call, linearization point of the same operation, then return of the same result.
- `lock_free` (Treiber, Michael-Scott) and `wait_free` (SPSC): the bounds in the table.
- `never_blocked`: from every reachable state, each thread has an enabled step (`N` > 0 for SPSC). Alone, this is not a progress guarantee.

### Node reuse and ABA

When a popped node is freed and then reused, a late CAS may find the same address at the head although the stack has changed: this is the ABA problem. `spec/Aba.v` models the stack with freeing and reuse, and a head made of an address and a version counter incremented by each successful CAS.

| The CAS compares | Result |
|---|---|
| the address only | broken: `fautif_non_linearisable` exhibits a run where a value pushed once is returned twice |
| the address and the counter | proved for every execution: `linearizable`, `memory_safety` |

The proof assumes a counter that never overflows and freed nodes that stay readable; the other assumptions are listed under [Limits](#limits).

<details>
<summary>Treiber stack: details by file</summary>

- `spec/Treiber.v`: Treiber stack in a sequentially consistent interleaving model (atomic steps: head load, node allocation, node read, CAS), axiom-free. Proved: invariant (memory reads as the abstract stack), `lin_legal` and `history_legal` (the sequence of linearization points is a legal run of the sequential stack, with the returned results), `protocol` (per thread: call, linearization point of the same operation, return of the same result), `nodes_write_once` and `head_changes_only_at_lin` (obligations to carry over to weak memory).
- `spec/Progress.v`: progress of the Treiber stack, axiom-free, through a potential `phi`. The stack is lock-free from every reachable state: `never_blocked` (each thread has an enabled step) and `lock_free` (every schedule of more than `4 nb (nb + 1)` steps of `nb` threads runs and sees an operation complete). The bounds below only count executed steps and would also hold for a blocking stack: `phi_descent` and `at_most_4_steps`: without a linearization point a thread takes at most 4 steps; `busy_thread_lin`: a thread taking more than 4 steps sees a linearization point; `no_return_bound` and `some_op_returns`: for `nb` threads, any segment without an operation return has at most `4 nb (nb + 1)` steps.
- `spec/TestTreiber.v`: computed runs and exhaustive exploration of bounded interleavings (`vm_compute`): 3 threads (push, push, pop) up to 14 steps, 2 threads with two operations each up to 18 steps (prefixes: 18 steps are not enough to complete the four operations).

</details>

<details>
<summary>SPSC queue: details by file</summary>

- `spec/Spsc.v`: bounded SPSC queue (ring of `N` cells, counters `rd` and `wr` with a single writer each), same model, axiom-free. Proved for `N` > 0: invariant (ring window = abstract queue, capacity `N`), `lin_legal`, `history_legal`, `abstraction_correct`, `capacity` (on the ring counters: `rd ≤ wr` and `wr - rd ≤ N`), `protocol` (per role), write discipline (`rd_written_by_consumer`, `wr_written_by_producer`, `ring_written_by_producer`).
- `spec/ProgressSpsc.v`: the SPSC queue is wait-free, no axioms. `wait_free`: in any execution segment, from an arbitrary configuration, a thread with a pending operation takes at most 4 steps without it returning (5 counting the call, `wait_free_any`), whatever the other thread does and for any `N`. For `N` > 0, `never_blocked`: from every reachable state each thread has an enabled step; `solo_return`: a busy thread running alone returns within 5 steps.
- `spec/TestSpsc.v`: computed runs (full queue, empty queue, reused ring, interleaving that sees the empty queue), step bounds reached, counter-example to `capacity` (without the producer's full-queue test, `wr - rd` is 2 on a one-cell ring), and exhaustive breadth-first exploration with a seen-state set: all interleavings of one producer (3 or 4 values) and one consumer (3 or 4 dequeues) for `N` = 1, 2, 3 (643, 599, 1305 states); the invariant and the legality of each linearization point are checked at every step.
- `spec/SpscRA.v`: the same queue under an operational view-based release/acquire memory (timestamped messages, non-atomic cells, a race is a fault state), axiom-free, for every `N > 0`. Proved for every execution: `no_race` (no race on the cells), `fifo_prefix` (the dequeued values are, in order, a prefix of the enqueued values, and at most `N` are waiting), `counters`, `empty_meaning` and `full_meaning` (what the `Empty` and `Full` answers mean), `never_blocked`, `protocol` (per thread).
- `spec/TestSpscRA.v`: witness that wraps around the ring (5 values, 2 cells), stale reads allowed by the model, and counter-examples: relaxing any single one of the four cross-thread accesses reaches a race (`relaxed_publish_races` for the publication of `wr`).

</details>

<details>
<summary>Michael-Scott queue: details by file</summary>

- `spec/Msq.v`: Michael-Scott queue (head, tail, nodes allocated once then linked by CAS), same model, axiom-free. Enqueue helps advance a lagging tail; dequeue never touches the tail (a variant: in the published algorithm dequeue also helps, which node reclamation requires). Proved: invariant (chain from the dummy node, abstract queue = values of the nodes after the head, per-thread private-node invariant), `lin_legal`, `history_legal`, `abstraction_correct`, `protocol` (per thread), `nodes_write_once` and `hd_changes_only_at_lin` (obligations to carry over to weak memory).
- `spec/ProgressMsq.v`: the Michael-Scott queue is lock-free, without axioms, from every reachable state. `tail_lags_at_most_one`: the tail lags by at most one node; `lin_bound`: for `nb` threads, a segment with no operation return has at most `nb` linearization points; `no_return_bound` and `some_op_returns`: such a segment has at most `7 nb (nb + 1)` steps; `never_blocked`: every thread always has an enabled step; `lock_free`: every schedule of more than `7 nb (nb + 1)` steps runs and sees an operation complete.
- `spec/TestMsq.v`: computed runs and exhaustive breadth-first exploration of bounded interleavings (158 to 25,071 states depending on the scenario: up to 4 threads, up to 3 operations per thread); invariant in the clear and legality of each linearization point checked at every step.

</details>

<details>
<summary>Treiber stack with node reuse: details by file</summary>

- `spec/Aba.v`: Treiber stack with node freeing and reuse (free list, any free node may be reallocated), axiom-free. The head is the pair (address, version counter). Proved for the version comparing the pair: invariant, `lin_legal`, `history_legal`, `linearizable` (Herlihy and Wing), `protocol`, `memory_safety` (no stack node is free, no double free, a held node has a single holder), `never_blocked`.
- `spec/TestAba.v`: the same stack with a CAS comparing the address only is broken (ABA): computed run whose history is not linearizable (`fautif_non_linearisable`: value 2, pushed once, is returned twice) and whose head points to a free node. With the counter, the same schedule really reuses the node, the late CAS fails, and the history is linearizable.

</details>

<details>
<summary>Call and return histories: details by file</summary>

- `spec/HerlihyWing.v`: linearizability in the sense of Herlihy and Wing, on call and return histories, axiom-free. `linearizable`: after adding responses to some pending operations, the completion of the history has the same per-thread subhistories as a legal sequential history that respects its real-time order. `lp_linearizable` (generic): a linearization point between the call and the return of each operation and a legal sequence of points are enough. `TreiberHW.linearizable`, `SpscHW.linearizable` (for every `N > 0`), `MsqHW.linearizable`: the history of every finite execution of the three structures is linearizable; `well_formed`: it is well-formed.
- `spec/TestHerlihyWing.v`: a Treiber stack history with pending operations and a reused thread, linearizable; a history (push returned, then a pop returning `Empty`) rejected by the real-time order alone.

</details>

## Limits

- Sequential consistency, except for the SPSC queue, whose safety is also proved in a release/acquire model. That model is not formally related to C11, and does not cover the other two structures (see [docs/cadrage.en.md](docs/cadrage.en.md#bridge-to-c11)).
- Node freeing and reuse: Treiber stack only (`spec/Aba.v`). In the other models nodes are never freed; `spec/Treiber.v` allocates one node per push attempt.
- Assumptions of `spec/Aba.v`:
  - the version counter is unbounded: machine word overflow is not modelled;
  - the CAS on the pair (address, counter) takes a single step;
  - a freed node stays readable and is never returned to the system (type-stable memory): no hazard pointers or epochs;
  - a node is read in one step and written in one step;
  - allocation and freeing are atomic (ideal allocator), with an unbounded number of addresses;
  - memory is sequentially consistent.
- No progress bound is proved for the stack with node reuse, nor for the SPSC queue under release/acquire.
- Progress is proved over execution segments (step bounds), not as a property of infinite executions.
- Linearizability (`spec/HerlihyWing.v`) covers finite histories; composing several objects (Herlihy and Wing's locality theorem) is not stated. It is not stated for the SPSC queue under release/acquire.
- The SPSC queue counters are unbounded: machine word overflow is not modelled.
- A caller's retry loops on `Full` or `Empty` of the SPSC queue are not part of the model.
- No executable code: the model is a specification.

## Building

`bash scripts/build.sh` (Rocq 9.2, opam switch `riscv-verified`, under `scripts/rocq-guard.py`); documentation: `python3 scripts/check-docs.py`.

Scoping and modelling choices: [docs/cadrage.en.md](docs/cadrage.en.md).

## Contributing, citing

A forgotten hypothesis, or a sentence stronger than the proof? Open an [issue](https://github.com/aizelin/aizelin-lockfree/issues/new/choose), in English or French. To cite this work, use [CITATION.cff](CITATION.cff).

## Related projects

Part of [Aizelin](https://github.com/aizelin/aizelin), a formally verified RISC-V computer. No theorem connects the two.

## License

[Apache License 2.0](LICENSE): free use, commercial included; patent grant included. See [NOTICE](NOTICE).
