# affluent-termination

A CBMC tool that proves termination of a selected sequential C function for all
inputs. It symbolically executes one loop iteration and checks an ordered list
of well-founded relations using CBMC's bit-vector decision procedure and SAT
solver. No unwinding bound is needed.

## Build and run

Install the [CBMC build prerequisites](../../COMPILING.md#building-using-cmake).
Run these commands from the CBMC repository root:

```sh
cmake -S . -B ../build -DWITH_JBMC=OFF -DWITH_MEMORY_ANALYZER=OFF
cmake --build ../build --target affluent-termination --parallel 4
../build/bin/affluent-termination regression/affluent-termination/main.c
```

The sample countdown reports `TERMINATING main`. To select an entry point and
inspect a certificate:

```sh
../build/bin/affluent-termination --function run --show-proof --check-transitivity \
  regression/affluent-termination/alternating.c
```

A fresh configure uses CBMC's standard MiniSat download. The executable
accepts `--32` and `--64` to select the C data model. Exit status 0 means
`TERMINATING`, and 5 means `UNKNOWN`. Parser and command-line errors have
separate CBMC exit codes.

To build and run the regression suite:

```sh
cmake -S . -B ../build -Denable_cbmc_tests=ON
cmake --build ../build --target affluent-termination choice-obligations affluent-precedence-graph --parallel 4
ctest --test-dir ../build -L affluent-termination --output-on-failure
```

## CLI reference

Use `affluent-termination [options] file.c`. Options with a value take it as
the next argument. The analysis defaults to `main`, the host C data model,
conservative signed-overflow checks, compositional analysis of nested loops,
and affluence.

| Option | Effect |
|---|---|
| `--function NAME` | Analyze the named C function for all inputs. The default is `main`. |
| `--32`, `--64` | Select CBMC's ILP32 or LP64 C data model, respectively. Both use 32-bit `int` and differ in the width of `long` and pointers. Specify one when reproducing a benchmark. |
| `--signed-overflow unknown` | Default. Return `UNKNOWN` if signed overflow remains possible in the loop model after the enabled checks and refinements. |
| `--signed-overflow wrap` | Model signed addition, subtraction, multiplication, and unary negation with fixed-width two's-complement wraparound. Division and remainder by zero and the signed minimum divided by or taken modulo `-1` remain checked. |
| `--nested-loops compositional` | Default. Prove each inner loop separately. Use its summary of modified variables and checked exit facts when analyzing the enclosing loop. |
| `--nested-loops cutpoints` | Analyze the outer and inner loops together. Keep the source and destination program locations in each transition and search for one proof for the region. |
| `--nested-loops off` | Return `UNKNOWN` when the GOTO program contains nested loop regions. Disjoint sequential loops are supported. |
| `--no-sequential-loops` | Limit the function to at most one loop head. This also rules out multiple heads when a nested strategy is selected. |
| `--no-inline-helpers` | Skip inlining of direct, nonrecursive helpers. Calls left in the selected function can lead to `UNKNOWN`. |
| `--require-transitivity` | Accept only candidate unions that pass a direct transitivity check. This bypasses the affluence ordering search and its shortcut repair. Works with both nested strategies. |
| `--also-check-transitive` | Test each accepted union after all obligations succeed. The SAT backend gets one second per diagnostic query. An inconclusive query leaves the proof intact. Search counters exclude this check. |
| `--check-transitivity` | Run a diagnostic transitivity check on each accepted union. The diagnostic can say `no` alongside `TERMINATING` when the default affluence check succeeds. In transitivity mode the proof already supplies this check. |
| `--export-lean-certificate FILE` | Write Lean definitions and proof obligations for the analyzed transition model and its ordered certificate. See the [Lean project instructions](../../../formal_lean/README.md#automatic-certificate-export). |
| `--show-proof` | Print the accepted relations and their strict ranks, any accepted facts, and the cutpoint state when used. `#next` identifies a post-state variable. |
| `--stats` | Print rank pairs tried, SAT calls, derived rank queries, path splits, composition queries, cache hits, shortcut attempts, and elapsed analysis time. |
| `--iterative-ranking-seconds N` | After the initial round, explore increasingly deep ranking expressions until a proof, exhaustion, or the analysis deadline. The default budget is 30 seconds. Use 0 to run only the initial round, or 1 to 86400 to set the budget. |
| `--version` | Print the CBMC build version. |
| `--help`, `-h`, `-?` | Print command-line help. |

For example, from the CBMC repository root, run an analysis with 32-bit
signed `int` wraparound using:

```sh
../build/bin/affluent-termination --64 --signed-overflow wrap \
  regression/affluent-termination/main.c
```

In wraparound mode, signed addition, subtraction, multiplication and unary
negation use the low bits of the result at the expression's width. Thus
`INT_MAX + 1` becomes `INT_MIN` for a 32-bit `int`. This is a selected
machine arithmetic model; standard C treats signed overflow as undefined.
Division by zero and the signed minimum divided by or taken modulo `-1`
remain checked. The selected mode appears in the output.

The following fact providers and search steps are enabled by default. Use
these switches to compare their effect on coverage and solver cost.

| Option | Effect |
|---|---|
| `--no-interval-facts` | Skip inference and verification of loop-head interval bounds. |
| `--no-first-entry` | Skip the early termination check that uses first-arrival states to rule out any first back edge and arithmetic failure. |
| `--no-relational-facts` | Skip the overflow fallback that checks relations between same-typed integer variables at the first loop head. Cutpoint invariants use a separate check. |
| `--no-overflow-induction` | Skip the two-step proof of signed-overflow freedom. |
| `--no-inner-exit-inequalities` | Disable verified inner exit inequalities in compositional mode. Existing zero-value summaries still apply. |
| `--no-inner-entry-facts` | Analyze compositional inner loops from arbitrary head states. This also disables dependent exit refinements and the extra integer comparisons at inner cutpoints. |
| `--no-supporting-invariants` | Disable the general loop-head supporting-invariant search. Other fact providers can still establish invariants. |
| `--no-lexicographic` | Disable lexicographic rank synthesis in all rounds, including pairs built from templates. |
| `--no-path-generalization` | Skip the extra path families that permit any strict progress in the ranked variable. Bounded path widening still applies. |
| `--no-path-rank-refinement` | Skip program-derived ranks, predicate splitting, and invariant refinement for arithmetic, modeled self-loops, failed path rankings and failed composition checks. |
| `--no-ranking-templates` | Skip the registered compound ranking templates, including the unsigned saturating-subtraction template used for CHOICE. Per-path sums and differences are searched independently. |
| `--no-scc-merging` | Disable joint ranking of cyclic precedence components. |
| `--no-cycle-prioritization` | Skip the extra shortcut attempts prioritized by sampled cycles. |
| `--no-family-selection` | Disable SAT-guided selection and ordering of ranked clauses in all rounds. |
| `--no-symbolic-shortcuts` | Disable symbolic two-path repair in both proof modes. Affluence can still try singleton repairs. |
| `--no-shortcut-repair` | Disable singleton and symbolic shortcut repair. |

For example, from the CBMC repository root these commands compare the
affluence and transitivity checks on the same cutpoint model:

```sh
../build/bin/affluent-termination --function run --nested-loops cutpoints \
  --show-proof --check-transitivity regression/affluent-termination/nested-inner-progress.c
../build/bin/affluent-termination --function run --nested-loops cutpoints \
  --show-proof --require-transitivity regression/affluent-termination/nested-inner-progress.c
```

With `--stats`, successful runs report relation count and relation-symbol
count per obligation and in total. The symbol count is the number of nodes
in the accepted relation expression trees, counting repeated occurrences,
operators, constants and variables. Ranking expressions and inferred facts
are excluded as separate objects. The per-obligation metrics also report
the winning strategy, the maximum tuple arity, and the total expression
tree size of pre-state rank components across all clauses. Repeated terms
count repeatedly. A scalar has arity one and an empty family has arity zero.
Union status is `yes`, `no`, `unknown` (inconclusive) or `unchecked`.
UNKNOWN runs do not report certificate counts.

## Proof search

| Stage | Implementation |
|---|---|
| Find loop regions and paths | [loop_model.cpp](loop_model.cpp) extracts guarded updates between loop heads or cutpoints. [loop_facts.cpp](loop_facts.cpp) checks supporting invariants. |
| Build relations from paths | [relations.cpp](relations.cpp) encodes guards and equalities between incoming and outgoing states. |
| Find and check ranks | [relation_synthesis.cpp](relation_synthesis.cpp) enumerates sums, differences, and registered templates. [ranking_synthesis.cpp](ranking_synthesis.cpp) generates and checks program-derived and depth-indexed terms. |
| Widen relations and assemble families | `loop_relation_spacet::widened_step` and `generalized_step` in [relations.cpp](relations.cpp) relax scalar updates. `try_path_ranks` and `deepen_ranking` in [affluence.cpp](affluence.cpp) assemble exact and widened clauses. |
| Check composition | `check_family` in [affluence.cpp](affluence.cpp) runs the selected affluence or direct transitivity check. |

### Iterative deepening

```sh
../build/bin/affluent-termination --iterative-ranking-seconds 300 --stats input.c
```

The initial round tries fast path ranks, global pairs and program-derived
expressions. For each fixed loop model, `ranking_searcht` keeps verified
clauses by exact path, previously tested families and composition results.
This lets a new rank for one path combine with a widening found earlier for
another. Ranks of split paths stay local to those parts. A successful
invariant refinement restarts the search with empty lists and caches.

The next round starts with integer
variables and typed constants zero and one at depth zero. Each new depth
adds addition, subtraction, bitwise AND, and conditional expressions using
the available source predicates. It keeps distinct simplified expressions,
checks both rank directions, and interleaves expression generation with
checks of families formed from the verified per-path ranks. For each path it can
keep the exact clause or widen it to strict progress with any necessary
cutpoint constraints. A rank covering the whole loop can also serve as a
single clause. Both proof modes use this grammar and family enumeration.
The initial round tries lexicographic pairs. Later rounds can build longer
lexicographic ranks from the terms they enumerate.

Both modes try up to 32 new path combinations at depth zero. When a
generalized family is available, the checker first varies one clause at
a time so that early paths also get a chance to change. At later depths
it alternates up to 16 new nonconstant expressions with up to 16 new
families. Each batch has a soft 250 ms limit checked between expressions
or combinations. A depth ending with a partial expression batch also
triggers family checks. Individual solver calls can exceed the slice.

The checker resumes pending combinations by index. When candidate lists
grow, it alternates between the oldest and newest pending combinations,
using the whole batch for either if the other runs out. Previously checked
families consume no slots. If the grammar runs out, the checker spends
the remaining time on deferred combinations. The family budget excludes
global ranks, initial heuristics, repair and SAT selection.

After four witnessed failures at a grammar depth, or at the end of that
depth if fewer occur, the checker tries bounded shortcut repair and SAT
selection once. It then resumes family enumeration. These attempts share
a window of up to 250 ms for starting queries plus a one-second solver
margin, subject to the overall deadline. A successful repair or selection
keeps its own strategy label in `--stats`.

When a path lacks a rank, the checker uses its exact transition as a
refinement target. If all paths have ranks but the family search fails,
it looks for two exact steps whose endpoints lack a direct step. A
predicate may exclude the first or middle state. A missing shortcut
alone says nothing about reachability. Each predicate must hold at entry
and survive every exact back edge. After strengthening, both modes repeat
the complete proof search. The `failure refinements` statistic counts
these successful refinements.

This extra search requires an entry model and iterative ranking. It gets
one eighth of the remaining budget, capped at one second per obligation,
including retries. The following grammar rounds have the remaining
time. The same grammar can build finite-width sums and differences for
ranks and predicates. A strict comparison between successive values is
a rank check. An invariant instead compares a term with zero or a value
from a counterexample and requires initiation and preservation. This
grammar does not automatically widen arithmetic for mathematical sums.

The deadline is shared across the function's loop proofs and is checked
between candidates. An in-flight SAT query can finish past it. For a hard
process limit, use an external timeout. If the search reaches its deadline,
it reports `UNKNOWN (iterative ranking time budget exhausted)`. Unsupported
input, unresolved arithmetic checks, or an unremoved modeled self-loop
can return earlier. Statistics report the number of terms tried and the
deepest layer entered, including a partially searched final layer.

### Fast search

1. **Extract one iteration per loop.** After expanding supported helpers,
   `loop_model.cpp` groups backward edges by target and checks that their
   loop regions have supported control flow. For a single loop, it follows
   each guarded path from the head until the next visit or exit, substituting
   assignments in program order.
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
   from cycle witnesses. Both proof modes can also try ranked symbolic
   compositions of two witness-matching paths. Use `--no-shortcut-repair` to disable this extension.
   See the [project README](../../../README.md#how-we-find-the-order-for-the-affluence-list)
   for pseudocode and cache rules.

### Rank refinement

When the initial search fails, `ranking_synthesis.cpp` proposes terms from
guards and updates. Its generator list, `term_generators`, is the place to
add new term shapes. The current generators extract differences between
compared expressions and bit projections such as `x & 1u`. The search
checks strict progress on each proposed term, then tries lexicographic
pairs that include a derived term. The same SAT check verifies every
candidate over the complete relation it must rank.

If a whole path still has no rank, the analyzer tries dividing it into
states that satisfy a predicate and states that do not. Predicates come
from branch conditions, conditional expressions, and signs. It verifies
both ranks and checks that the two parts still cover the original path.
For a modeled self-loop, it can first try eliminating unreachable states
with guard facts and equalities checked on entry and every back edge.
This refinement requires a model of first arrival at the loop head, which
is currently available for the first loop when it has no inner loops.

The fallback considers up to 24 derived expressions and eight split
predicates. It uses at most 96 derived rank queries per rank search and
192 per pass over a loop model. A failed search can report a modeled
self-loop, a path for which it found no rank, or a family for which
composition failed. A modeled self-loop may be unreachable.

`--show-proof` prints the clauses in proof order, with their strict progress
conditions. `--check-transitivity` separately tests the full union of that
certificate, including self-compositions and both orders of every pair.

For `alternating.c`, the tool picks the exact negative branch first and a
widened positive branch second. For example, the first clause permits
`-3 → 2`, and the second permits `2 → -2`. The shortcut `-3 → -2` belongs
to neither clause. That explains the output `TERMINATING run` and
`transitive union: no` on the very same certificate.

## Loop facts and ablation

The general supporting-invariant search is implemented by
`collect_supporting_invariants` in [loop_facts.cpp](loop_facts.cpp), called
from `apply_loop_facts` for the first loop when an acyclic entry model is
available. It proposes integer comparisons with zero and pairwise relations
between same-typed variables. SAT checks each proposal at entry, then
iteratively removes facts that are not preserved by every modeled back edge
under the conjunction of the remaining facts. It applies the resulting
invariant to transitions and arithmetic checks. `--show-proof` prints it;
`--no-supporting-invariants` disables this provider. The search is limited
to eight loop variables.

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
remainder, bitwise operators, and arithmetic right, logical right, and left
shifts. The checker uses CBMC's target bit widths and shift semantics.
Negative or out-of-range shift counts and left shifts of negative signed
values can give `UNKNOWN` even with `--signed-overflow wrap`. Lean
certificate export uses the corresponding `BitVec` shift operators.

The tool checks CBMC's signed-overflow, zero-divisor, and undefined-shift assertions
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
analysis with `--no-sequential-loops`, which limits analysis to one loop head
even when a nested strategy is selected. Prefix facts are used when the first
region is a single loop. Subsequent regions start from arbitrary head states.

Overlapping loop regions, jumps into a loop interior, unsupported calls,
concurrency, indirect memory access in the loop, volatile loop variables,
and unresolved reads of iteration-local variables can produce `UNKNOWN`.
The CBMC C frontend recognizes names beginning with `nondet_` or
`__VERIFIER_nondet_`. The checker also recognizes the exact name `nondet`
by default. For additional names, pass `--nondet-function NAME` once
per exact name. This models a direct
call to a declaration with no available body, no parameters or arguments,
and an integer or Boolean return type. The option assumes each call
returns and has no side effects other than producing its result. The
checker replaces each call with an assignment of a fresh unconstrained
value of the declared type, or a skip if the result is discarded. A
function named `nondet` or explicitly named by this option is analyzed
normally if its body is available.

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

### Nested loops

Select a strategy with `--nested-loops compositional|cutpoints|off`. The
default is `compositional`. Both strategies accept structured scalar loop regions and
can use either affluence or `--require-transitivity`.

* **Compositional.** Generate a separate obligation for every loop, ordered
  from the innermost out. Each inner loop must terminate from head states
  satisfying any verified facts. Its summary preserves variables it cannot
  modify, assigns arbitrary values to the ones it can modify, and allows
  every structural exit. It retains a modified integer's zero value when
  SAT proves it for every edge to a given exit, or for every modeled exit
  path from heads that satisfy the verified facts.
  For each exit destination, guard comparisons between a modified integer and
  a preserved integer of the same type propose strict or non-strict bounds.
  SAT checks each bound against all modeled paths to the destination under
  the verified inner-head facts. The enclosing path snapshots the preserved
  value, propagates bounds through direct copies, and forgets the bounds
  of an overwritten or havoced variable. `--show-proof` lists the verified
  inequalities by exit location.
* **Cutpoints.** Analyze the paths between selected locations in the outer
  and inner loops together. Start with loop heads and move a cutpoint past
  simple exit guards when no jump bypasses the guards. Check that removing
  all the cutpoints leaves an acyclic control-flow graph. Each transition
  records its source and destination, and the model retains scalar locals
  that can be live across those transitions. The search tries a family
  grouped by source cutpoint and strict rank, retaining the set of
  destination cutpoints. SAT checks coverage and either affluent
  composition or transitivity. `--show-proof` displays the control location,
  and `--check-transitivity` tests the accepted union.

Both strategies start at the outer loop with arbitrary input values. In
compositional mode, the analyzer collects all modeled arrivals to each
inner loop during one enclosing iteration. It derives candidates from
enclosing guards and comparisons between same-typed integers, including
strict bounds and disequalities. It compares variables with zero and up
to eight integer constants from arrivals, guards and updates. SAT checks that
every arrival establishes each candidate and that their verified
conjunction is preserved by every inner back edge. Entry checking uses
the original conservative summaries for neighboring loops.
`--show-proof` prints the accepted inner-loop facts.
The refinement is limited to eight inner state variables and 16 paths
per observed arrival or exit location.

The cutpoint strategy
proposes guards from other locations and the same integer comparisons
at inner cutpoints. It removes each
candidate that fails an inductiveness check. This can preserve an enclosing
guard inside an inner loop, for example when it protects an update from
signed overflow. The path budget is 16 paths per obligation, shared by all
sources in a cutpoint model, and 4,096 visits per source.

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

If the initial path families fail, the tool tries scalar lexicographic pairs
with independent directions before attempting shortcut repair. A pair that
covers every loop step becomes one relation ordered by the strict
lexicographic rank. Disable all lexicographic synthesis with
`--no-lexicographic`. The pair search also uses expression generators
registered in `ranking_template_terms()`
in `relation_synthesis.cpp`. Disable those generators with
`--no-ranking-templates`. The registry currently produces unsigned terms of the form
`M = max(u, trunc_sub(v, c))`, with same-width variables and offsets 0, 1
and 2. Subtraction saturates at zero. For each eligible scalar secondary
rank `s`, it tests `M′ < M || (M′ = M && s′ < s)`.
The original CHOICE regression needs no annotations. The tool selects
`u = x`, `v = y`, `c = 1` and `s = x`. The resulting relation is transitive.
Optional shortcut queries use a one-second SAT limit where supported by the
backend. Interrupted queries abandon the candidate and leave other proofs
available to the search.
Use `--require-transitivity` to restrict accepted proofs to transitive
unions, and `--stats` to print candidate and solver counts and analysis time.

The CHOICE obligation test compares the extracted transition relation with a
separate specification over the full unsigned domain. It checks an explicit
ranking pair and validates concrete cycles in three nearby nonterminating
programs. The CLI regressions require UNKNOWN for all three.

### Cycles in the precedence graph

For the first failed family in a repair batch, affluence mode completes
the graph of missing compositions between distinct clauses if the family
has at most 12 members. This speculative pass shares the analysis deadline
and has a 1.25 s limit including the one-second SAT margin.

For each nontrivial strongly connected component (SCC), the checker
tries to rank the exact disjunction of its clauses. It first tries each
integer variable in either direction, then greedily builds a local
lexicographic rank unless `--no-lexicographic` is set. If this fails and
the loop has at most eight integer variables, the checker enumerates
pairwise sums and differences using CBMC's expression enumerator. It
tries each in both directions as a scalar rank and, when enabled, as
a lexicographic component. It retains any verified prefix and reconsiders
variables when a new component narrows the set of tied steps. All SCCs
share a budget of at most 96 rank queries. Every joint rank must hold
on its entire disjunction. The checker verifies that the new union
covers the old one and checks the resulting family again. A successful
merge is logged as `scc-merge`. This cannot repair a nontransitive
union, so transitivity mode skips it.

If merging fails, edges shared by several sampled cycles get priority
in an extra shortcut attempt when the graph has more cyclic edges than
the first cycle. One shortest return path per cyclic edge supplies the
samples. The original first-cycle repair remains available within the
deadline. `--no-shortcut-repair` disables both shortcut passes while
leaving SCC merging available. `--stats` reports SCC merge attempts
and cycle prioritizations. The regression `scc-ranking.c` includes
a scalar merge, a local lexicographic merge and a genuine execution cycle.

### SAT-guided family selection

In any round, affluence mode can ask SAT to select and
order clauses from the pool of exact, widened, and generalized ranked
relations it already considered. An uncovered transition requires some
selected clause to cover it. A missing shortcut requires dropping an
offending clause, reordering that pair, or selecting a clause that
covers the shortcut. Each proposed family still has to pass full
coverage and ordered composition checks. The selector retains the
first 64 distinct clauses and makes up to 32 proposals each time the pool
grows between calls. This cap does not limit ordinary family enumeration. It does not
generate new relations. Use `--no-family-selection` for an ablation and
`--stats` to see the number of selector queries.
