# affluent-termination

A CBMC tool that proves termination of a selected sequential C function for all
inputs. It symbolically executes one loop iteration and checks an ordered list
of well-founded relations using CBMC's bit-vector decision procedure and SAT
solver. No unwinding bound is needed.

## Build and run

Run these commands from the CBMC repository root with its usual CMake dependencies installed.

```sh
cmake -S . -B ../build -DWITH_JBMC=OFF -DWITH_MEMORY_ANALYZER=OFF
cmake --build ../build --target affluent-termination choice-obligations --parallel 4
../build/bin/affluent-termination --function run --show-proof --check-transitivity \
  regression/affluent-termination/alternating.c
ctest --test-dir ../build -L affluent-termination --output-on-failure
```

A fresh configure uses CBMC's standard MiniSat download. This workspace's build
was bootstrapped offline with the upstream MiniSat source tarball from a local
CBMC build. The executable accepts `--32` and `--64` for experiments with
different C data models. The default function is `main`. Exit status 0 means
`TERMINATING`, and 5 means `UNKNOWN`. Parser and command-line errors have
separate CBMC exit codes.

## Proof search

1. **Extract one iteration per loop.** After expanding supported helpers,
   `loop_model.cpp` groups backward edges by target and checks that their
   loop regions are disjoint. It follows each guarded path from that head
   until the next visit or exit, substituting assignments in program order.
   A return to the head contributes a transition. An exit contributes none.
   Extraction starts from an arbitrary head state. Optional facts then
   restrict the model before ranking and checking overflow.
2. **Rank and widen paths.** `relations.cpp` encodes each path as a relation
   over pre-state and post-state variables. For a feasible path, the search
   tries each scalar in both strict orders. Either order on a fixed-width
   integer is well founded. For an increasing update `x' = e`, widening
   permits `x < x' <= e`. For a decreasing update, it permits
   `e <= x' < x`. Guards and frame conditions are preserved. SAT checks that
   each widened clause covers its original path.
3. **Find an affluent ordering.** `affluence.cpp` first checks whether a
   discovered scalar rank covers every path. If so, it returns this single
   transitive relation. Otherwise it tries the exact
   clauses, then widens one clause at a time, then all clauses. For
   distinct clauses A and B with union U, a witness satisfying
   `A(x,y) && B(y,z) && !U(x,z)` forces A to precede B. The original search
   checked both directions up front. The current search topologically sorts
   the precedence graph and checks only the directions required by the
   proposed order, adding edges as witnesses are found. It reuses applicable
   results across reorders and path families. When the ordinary path
   families fail, it tries a bounded number of ranked singleton shortcuts
   from cycle witnesses. Use `--no-shortcut-repair` to disable this extension.
   See the [project README](../../../README.md#how-we-find-the-order-for-the-affluence-list)
   for pseudocode and cache rules.

`--show-proof` prints the clauses in proof order, with their strict progress
conditions. `--check-transitivity` separately tests the full union of that
certificate, including self-compositions and both orders of every pair.

For `alternating.c`, the tool picks the exact negative branch first and a
widened positive branch second. For example, the first clause permits
`-3 → 2`, and the second permits `2 → -2`. The shortcut `-3 → -2` belongs
to neither clause. That explains the output `TERMINATING run` and
`transitive union: no` on the very same certificate.

## Loop facts and ablation

Both providers are enabled by default. Use the same flags with either
affluence or `--require-transitivity`. Pass `--show-proof` to print the
accepted interval bound or a successful first-back-edge check.

| Providers | Flags |
|---|---|
| Both | default |
| Interval bounds only | `--no-first-entry` |
| First-entry feasibility only | `--no-interval-facts` |
| Neither (original search) | `--no-first-entry --no-interval-facts` |

`apply_loop_facts` in `loop_facts.cpp` is the only integration point.
`first_head_states` builds a shared overapproximation of the acyclic
prefix for both providers. Unsupported indirect writes, jumps into the
loop interior, or prefix exploration limits cause the analysis to continue
with the original loop model.

* `interval_candidate` reads the CBMC interval domain at the head.
  `apply_intervals` checks the candidate on first arrival and checks
  preservation across every unrestricted head-to-head path using machine
  arithmetic. Only an accepted invariant restricts path and overflow guards.
* `check_first_entry` uses first-arrival facts once. If no first iteration
  can reach a back edge or a signed overflow, the function terminates.
  Otherwise ordinary proof search continues.

## Current scope

The analysis handles acyclic functions and disjoint sequential loops, including branches,
breaks and continues. Loop expressions can use integer locals and parameters,
comparisons, casts, addition, subtraction, multiplication, division,
remainder and basic bitwise operators. Unsigned arithmetic uses the target
bit width. The tool checks CBMC's signed-overflow and zero-divisor assertions
on loop paths, including paths that exit. A possible arithmetic failure
gives `UNKNOWN`. For signed overflow, the tool can first verify relational
facts or try two-step induction on the loop model. A bounded concrete replay
can confirm a reachable overflow and report its source location. See the
[project README](../../../README.md#signed-overflow) for the diagnostics and
flags. The verdict concerns termination of defined
executions of the selected function. Safety of code before or after the loop
is a separate property.

Direct nonrecursive helpers with available bodies are inlined before overflow
checks. Disable inlining with `--no-inline-helpers`. Disable sequential loop
analysis with `--no-sequential-loops`. Only the first loop uses prefix facts.
Each later loop must terminate from arbitrary head states.

Nested or overlapping loops, jumps into a loop interior, unsupported calls,
concurrency, indirect memory access in the loop, volatile loop variables,
and unresolved reads of iteration-local variables can produce `UNKNOWN`.
CBMC-modeled nondeterministic calls inside a loop are supported. When a
post-state variable depends on a fresh choice, its value is left
unconstrained in the one-step relation. A choice-dependent guard allows
either successor. This covers every choice and may also admit extra
transitions because correlations between the choice, the branch, and
multiple updates are discarded. Overflow checks that depend directly on a
fresh choice still yield `UNKNOWN`. Initialized iteration-local temporaries
are substituted before projecting them out of the head state. Exploration
currently allows 16
syntactic head-to-head paths and 4,096 instruction visits. Exhaustion yields
`UNKNOWN`.

An external smoke test suitable for the MVP is
`c/termination-crafted-lit/AliasDarteFeautrierGonnord-SAS2010-easy1.c` in
SV-Benchmarks. Run it at `main` with `--64` to match its LP64 task definition.

When scalar ranking fails on a feasible path, the tool enumerates sums and
differences of two scalar variables (up to eight integer variables in scope).
It tests the strict orders on these finite-width terms. SAT witnesses to failed
implications become positive transition examples for the loop-contract CEGIS
evaluator. A candidate that survives the examples still needs an UNSAT
coverage check. If the ranked families fail the ordering check, the tool also
tries each path's rank conjoined with the scalar non-increase facts proved on
that path. Use `--show-proof` to inspect the selected relations.

The search also tries relaxing one scalar update at a time and then all
eligible updates. The relaxed clause keeps the guard and other updates and
allows any strict progress in the rank. Disable these extra families with
`--no-path-generalization`.

If the path search fails, the tool tries scalar lexicographic pairs with
independent directions. Disable them with `--no-lexicographic`. The final
search uses expression generators registered in `ranking_template_terms()`
in `relation_synthesis.cpp`. Disable those generators with
`--no-ranking-templates`. The registry currently produces unsigned terms of the form
`M = max(u, trunc_sub(v, c))`, with same-width variables and offsets 0, 1
and 2. Subtraction saturates at zero. For each eligible scalar secondary
rank `s`, it tests the two clauses `M′ < M` and `s′ < s && M′ <= M`.
The original CHOICE regression needs no annotations. The tool selects
`u = x`, `v = y`, `c = 1` and `s = x`. Their union is transitive.
Use `--require-transitivity` to restrict accepted proofs to transitive
unions, and `--stats` to print candidate and solver counts and analysis time.

The CHOICE obligation test compares the extracted transition relation with a
separate specification over the full unsigned domain. It checks an explicit
ranking pair and validates concrete cycles in three nearby nonterminating
programs. The CLI regressions require UNKNOWN for all three.
