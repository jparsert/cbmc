function(affluence_case name status pattern)
  add_test(NAME affluent-termination-${name}
    COMMAND "${CMAKE_COMMAND}" "-DTOOL=$<TARGET_FILE:affluent-termination>"
      "-DINPUT=${CMAKE_CURRENT_SOURCE_DIR}/${name}.c" "-DOPTIONS=${ARGN}"
      "-DEXPECTED_STATUS=${status}" "-DEXPECTED_OUTPUT=${pattern}"
      -P "${CMAKE_CURRENT_SOURCE_DIR}/check.cmake")
  set_tests_properties(affluent-termination-${name}
    PROPERTIES LABELS "affluent-termination" TIMEOUT 30)
endfunction()

affluence_case(alternating 0 "transitive union: no" --function run --check-transitivity)
affluence_case(countdown 0 "transitive union: yes" --function run --check-transitivity)
affluence_case(main 0 "TERMINATING")
affluence_case(acyclic 0 "TERMINATING" --function run)
affluence_case(cycle 5 "no affluent ordering" --function run)
affluence_case(continue 5 "UNKNOWN" --function run)
affluence_case(wrap 5 "UNKNOWN" --function run)
affluence_case(nested 0 "nested loop strategy: compositional" --function run --show-proof)
function(nested_case name file entry strategy status pattern)
  add_test(NAME affluent-termination-nested-${name}
    COMMAND "${CMAKE_COMMAND}" "-DTOOL=$<TARGET_FILE:affluent-termination>"
      "-DINPUT=${CMAKE_CURRENT_SOURCE_DIR}/${file}.c"
      "-DOPTIONS=--function;${entry};--nested-loops;${strategy};${ARGN}"
      "-DEXPECTED_STATUS=${status}" "-DEXPECTED_OUTPUT=${pattern}"
      -P "${CMAKE_CURRENT_SOURCE_DIR}/check.cmake")
  set_tests_properties(affluent-termination-nested-${name}
    PROPERTIES LABELS affluent-termination TIMEOUT 30)
endfunction()
nested_case(metrics alternating run compositional 0
  "certificate metrics 1: rank symbols: 2, max rank arity: 1, transitive: no"
  --stats --also-check-transitive)
nested_case(metrics-positive countdown run compositional 0
  "transitive: yes" --stats --also-check-transitive)
nested_case(metrics-lex scalar-lexicographic run compositional 0
  "max rank arity: 2, transitive: yes"
  --stats --require-transitivity --no-ranking-templates)
nested_case(off nested run off 5 "nested or overlapping loops")
foreach(strategy IN ITEMS compositional cutpoints)
  nested_case(${strategy} nested run ${strategy} 0 "TERMINATING")
  foreach(entry IN ITEMS inner_cycle outer_cycle early_exit_cycle)
    nested_case(${strategy}-${entry} nested-cycles ${entry} ${strategy} 5
      "UNKNOWN")
  endforeach()
  nested_case(${strategy}-invalidated-guard nested-cycles invalidated_guard
    ${strategy} 5 "possible signed overflow")
endforeach()
nested_case(compositional-transitive nested run compositional 0
  "transitive union: yes" --require-transitivity)
nested_case(cutpoints-transitive nested-inner-progress run cutpoints 0
  "transitive union: yes" --require-transitivity)
nested_case(summary-exit-value nested-exit-value run compositional 0
  "TERMINATING")
nested_case(verified-entry-facts nested-entry-facts equal_counters compositional 0
  "inner loop entry facts" --show-proof)
nested_case(entry-facts-disabled nested-entry-facts equal_counters compositional 5
  "possible signed overflow" --no-inner-entry-facts)
nested_case(entry-bypass nested-entry-facts entry_bypass compositional 5
  "possible signed overflow")
nested_case(entry-not-inductive nested-entry-facts non_inductive compositional 5
  "possible signed overflow")
nested_case(summary-loses-progress nested-inner-progress run compositional 5
  "UNKNOWN")
nested_case(cutpoint-inner-progress nested-inner-progress run cutpoints 0
  "transitive union: no" --check-transitivity)
affluence_case(callee 5 "UNKNOWN" --function run)
affluence_case(signed-overflow 5 "reachability unconfirmed" --function run)
add_test(NAME affluent-termination-signed-wrap-exit
  COMMAND "${CMAKE_COMMAND}" "-DTOOL=$<TARGET_FILE:affluent-termination>"
    "-DINPUT=${CMAKE_CURRENT_SOURCE_DIR}/signed-overflow.c"
    "-DOPTIONS=--function;run;--signed-overflow;wrap"
    "-DEXPECTED_STATUS=0" "-DEXPECTED_OUTPUT=Arithmetic semantics: signed overflow wrap"
    -P "${CMAKE_CURRENT_SOURCE_DIR}/check.cmake")
set_tests_properties(affluent-termination-signed-wrap-exit PROPERTIES LABELS affluent-termination TIMEOUT 30)
affluence_case(signed-wrap-cycle 5 "UNKNOWN" --function run --signed-overflow wrap)
affluence_case(signed-division-overflow 5 "overflow" --function run --signed-overflow wrap)
add_test(NAME affluent-termination-wrap-remainder-overflow
  COMMAND "${CMAKE_COMMAND}" "-DTOOL=$<TARGET_FILE:affluent-termination>"
    "-DINPUT=${CMAKE_CURRENT_SOURCE_DIR}/signed-remainder-overflow.c"
    "-DOPTIONS=--function;run;--signed-overflow;wrap"
    "-DEXPECTED_STATUS=5" "-DEXPECTED_OUTPUT=overflow"
    -P "${CMAKE_CURRENT_SOURCE_DIR}/check.cmake")
set_tests_properties(affluent-termination-wrap-remainder-overflow PROPERTIES LABELS affluent-termination TIMEOUT 30)
affluence_case(break 0 "TERMINATING" --function run)
affluence_case(sequential 5 "UNKNOWN" --function run)
affluence_case(volatile 5 "UNKNOWN" --function run)
affluence_case(oostrom_cycle 5 "UNKNOWN" --function run)
affluence_case(oostrom_example17 5 "UNKNOWN" --function run)
affluence_case(oostrom_choice 0 "transitive union: yes" --function run --check-transitivity)
affluence_case(oostrom_example18_2 5 "UNKNOWN" --function run)
add_test(NAME affluent-termination-relation-oracle
  COMMAND python3 "${CMAKE_CURRENT_SOURCE_DIR}/check_relations.py")
set_tests_properties(affluent-termination-relation-oracle
  PROPERTIES LABELS "affluent-termination" TIMEOUT 30)
affluence_case(oostrom_example11 5 "UNKNOWN" --function run)
affluence_case(sum-rank 0 "rank: .*\\+" --function run --show-proof)
affluence_case(reset-rank 0 "run::x#next ≤ run::x" --function run --show-proof)
affluence_case(swap-cycle 5 "UNKNOWN" --function run)
affluence_case(choice-self 5 "UNKNOWN" --function run)
affluence_case(choice-pair 5 "UNKNOWN" --function run)
affluence_case(choice-mixed 5 "UNKNOWN" --function run)
if(enable_cbmc_tests)
  add_executable(choice-obligations choice_obligations.cpp)
  target_link_libraries(choice-obligations affluent-termination-lib)
  add_test(NAME affluent-termination-choice-obligations
    COMMAND choice-obligations "${CMAKE_CURRENT_SOURCE_DIR}")
  set_tests_properties(affluent-termination-choice-obligations
    PROPERTIES LABELS affluent-termination TIMEOUT 30)
endif()
add_test(NAME affluent-termination-choice-transitive
  COMMAND affluent-termination --function run --require-transitivity
    "${CMAKE_CURRENT_SOURCE_DIR}/oostrom_choice.c")
set_tests_properties(affluent-termination-choice-transitive PROPERTIES
  LABELS affluent-termination PASS_REGULAR_EXPRESSION "transitive union: yes")
affluence_case(loop-carried-choice 5 "modeled self-loop" --function run)
affluence_case(uninitialized-local 5 "uninitialized or unprojected loop local" --function run)

# These loops have nontransitive affluent certificates. A derived parity
# rank can also establish transitivity for parity-countdown.
foreach(name IN ITEMS reset-then-countdown parity-countdown countdown-then-alternate)
  affluence_case(${name} 0 "transitive union: no" --function run --check-transitivity)
  set(status 5)
  set(pattern "no transitive union")
  if(name STREQUAL "parity-countdown")
    set(status 0)
    set(pattern "transitive union: yes")
  endif()
  add_test(NAME affluent-termination-${name}-transitive
    COMMAND "${CMAKE_COMMAND}" "-DTOOL=$<TARGET_FILE:affluent-termination>"
      "-DINPUT=${CMAKE_CURRENT_SOURCE_DIR}/${name}.c"
      "-DOPTIONS=--function;run;--require-transitivity"
      "-DEXPECTED_STATUS=${status}" "-DEXPECTED_OUTPUT=${pattern}"
      -P "${CMAKE_CURRENT_SOURCE_DIR}/check.cmake")
  set_tests_properties(affluent-termination-${name}-transitive
    PROPERTIES LABELS affluent-termination TIMEOUT 30)
endforeach()

affluence_case(interval-bound 0 "loop-head interval:" --function run --show-proof --no-first-entry)
affluence_case(first-entry 0 "no feasible first back edge" --function run --show-proof --no-interval-facts)
affluence_case(first-entry-cycle 5 "UNKNOWN" --function run)
affluence_case(interval-cast-cycle 5 "UNKNOWN" --function run)
affluence_case(entry-overflow 5 "reachable signed overflow" --function run)
foreach(name IN ITEMS interval-bound first-entry)
  add_test(NAME affluent-termination-${name}-facts-off
    COMMAND "${CMAKE_COMMAND}" "-DTOOL=$<TARGET_FILE:affluent-termination>"
      "-DINPUT=${CMAKE_CURRENT_SOURCE_DIR}/${name}.c"
      "-DOPTIONS=--function;run;--no-interval-facts;--no-first-entry;--no-supporting-invariants"
      "-DEXPECTED_STATUS=5" "-DEXPECTED_OUTPUT=UNKNOWN"
      -P "${CMAKE_CURRENT_SOURCE_DIR}/check.cmake")
  set_tests_properties(affluent-termination-${name}-facts-off PROPERTIES LABELS affluent-termination TIMEOUT 30)
endforeach()
affluence_case(entry-alias-cycle 5 "UNKNOWN" --function run)

affluence_case(scalar-lexicographic 0 "transitive union: yes"
  --function run --require-transitivity --no-ranking-templates)
add_test(NAME affluent-termination-family-selection
  COMMAND "${CMAKE_COMMAND}" "-DTOOL=$<TARGET_FILE:affluent-termination>"
    "-DINPUT=${CMAKE_CURRENT_SOURCE_DIR}/scalar-lexicographic.c"
    "-DOPTIONS=--64;--function;run;--no-lexicographic;--stats"
    "-DEXPECTED_STATUS=0" "-DEXPECTED_OUTPUT=family selection queries: [1-9]"
    -P "${CMAKE_CURRENT_SOURCE_DIR}/check.cmake")
set_tests_properties(affluent-termination-family-selection
  PROPERTIES LABELS affluent-termination TIMEOUT 30)

foreach(name IN ITEMS scalar-lexicographic oostrom_choice)
  if(name STREQUAL "scalar-lexicographic")
    set(disable_flag --no-lexicographic --no-family-selection)
  else()
    set(disable_flag --no-ranking-templates)
  endif()
  add_test(NAME affluent-termination-${name}-search-disabled
    COMMAND "${CMAKE_COMMAND}" "-DTOOL=$<TARGET_FILE:affluent-termination>"
      "-DINPUT=${CMAKE_CURRENT_SOURCE_DIR}/${name}.c"
      "-DOPTIONS=--function;run;${disable_flag}"
      "-DEXPECTED_STATUS=5" "-DEXPECTED_OUTPUT=UNKNOWN"
      -P "${CMAKE_CURRENT_SOURCE_DIR}/check.cmake")
  set_tests_properties(affluent-termination-${name}-search-disabled PROPERTIES
    LABELS affluent-termination TIMEOUT 30)
endforeach()

# Known cycles must remain inconclusive unless the tool proves nontermination.
foreach(name IN ITEMS lexicographic-reset-cycle parity-unit-cycle sunset-cycle)
  foreach(mode IN ITEMS affluent transitive)
    set(mode_flags)
    if(mode STREQUAL "transitive")
      set(mode_flags --require-transitivity)
    endif()
    foreach(search IN ITEMS default no-lexicographic no-path-generalization no-ranking-templates)
      set(search_flags)
      if(NOT search STREQUAL "default")
        set(search_flags --${search})
      endif()
      set(test affluent-termination-${name}-${mode}-${search})
      add_test(NAME ${test}
        COMMAND "${CMAKE_COMMAND}" "-DTOOL=$<TARGET_FILE:affluent-termination>"
          "-DINPUT=${CMAKE_CURRENT_SOURCE_DIR}/${name}.c"
          "-DOPTIONS=--function;run;${mode_flags};${search_flags}"
          -DKNOWN_NONTERMINATING=ON -P "${CMAKE_CURRENT_SOURCE_DIR}/check.cmake")
      set_tests_properties(${test} PROPERTIES LABELS affluent-termination TIMEOUT 30)
    endforeach()
  endforeach()
endforeach()

affluence_case(shortcut-repair 0 "shortcut attempts: [1-9]"
  --function run --stats --check-transitivity)
add_test(NAME affluent-termination-shortcut-repair-disabled
  COMMAND "${CMAKE_COMMAND}" "-DTOOL=$<TARGET_FILE:affluent-termination>"
    "-DINPUT=${CMAKE_CURRENT_SOURCE_DIR}/shortcut-repair.c"
    "-DOPTIONS=--function;run;--no-shortcut-repair"
    "-DEXPECTED_STATUS=5" "-DEXPECTED_OUTPUT=UNKNOWN"
    -P "${CMAKE_CURRENT_SOURCE_DIR}/check.cmake")
set_tests_properties(affluent-termination-shortcut-repair-disabled PROPERTIES
  LABELS affluent-termination TIMEOUT 30)

affluence_case(helper-countdown 0 "TERMINATING run" --function run)
affluence_case(recursive-helper 5 "recursive call" --function run)
affluence_case(missing-helper 5 "function body unavailable" --function run)
affluence_case(sequential-loops 0 "loop 2 of 2" --function run
  --require-transitivity --show-proof)
affluence_case(sequential-loop-cycle 5 "modeled self-loop" --function run)
affluence_case(loop-interior-entry 5 "jump into loop interior" --function run)
foreach(name IN ITEMS helper-countdown sequential-loops)
  if(name STREQUAL "helper-countdown")
    set(disable_flag --no-inline-helpers)
  else()
    set(disable_flag --no-sequential-loops)
  endif()
  add_test(NAME affluent-termination-${name}-disabled
    COMMAND "${CMAKE_COMMAND}" "-DTOOL=$<TARGET_FILE:affluent-termination>"
      "-DINPUT=${CMAKE_CURRENT_SOURCE_DIR}/${name}.c"
      "-DOPTIONS=--function;run;${disable_flag}"
      "-DEXPECTED_STATUS=5" "-DEXPECTED_OUTPUT=UNKNOWN"
      -P "${CMAKE_CURRENT_SOURCE_DIR}/check.cmake")
  set_tests_properties(affluent-termination-${name}-disabled PROPERTIES
    LABELS affluent-termination TIMEOUT 30)
endforeach()

affluence_case(nondet-declaration 0 "transitive union: yes" --check-transitivity --no-inline-helpers)
affluence_case(nondet-countdown 0 "transitive union: yes" --function run --check-transitivity)
affluence_case(nondet-breaks-invariant 5 "modeled self-loop" --function run)

affluence_case(division-countdown 0 "TERMINATING run" --function run)
affluence_case(remainder-countdown 0 "TERMINATING run" --function run)
affluence_case(shift-countdown 0 "TERMINATING" --function run)
affluence_case(shift-invalid 5 "possible undefined shift" --function run
  --signed-overflow wrap)
affluence_case(zero-divisor-exit 5 "possible division or remainder by zero" --function run)
affluence_case(signed-remainder-overflow 5 "possible signed overflow" --function run)
add_test(NAME affluent-termination-supporting-invariants
  COMMAND "${CMAKE_COMMAND}" "-DTOOL=$<TARGET_FILE:affluent-termination>"
    "-DINPUT=${CMAKE_CURRENT_SOURCE_DIR}/supporting-invariants.c"
    "-DOPTIONS=--function;positive_counters;--signed-overflow;wrap;--show-proof"
    "-DEXPECTED_STATUS=0" "-DEXPECTED_OUTPUT=supporting invariants:"
    -P "${CMAKE_CURRENT_SOURCE_DIR}/check.cmake")
set_tests_properties(affluent-termination-supporting-invariants PROPERTIES LABELS affluent-termination TIMEOUT 30)
add_test(NAME affluent-termination-supporting-invariants-disabled
  COMMAND "${CMAKE_COMMAND}" "-DTOOL=$<TARGET_FILE:affluent-termination>"
    "-DINPUT=${CMAKE_CURRENT_SOURCE_DIR}/supporting-invariants.c"
    "-DOPTIONS=--function;positive_counters;--signed-overflow;wrap;--no-supporting-invariants"
    "-DEXPECTED_STATUS=5" "-DEXPECTED_OUTPUT=UNKNOWN"
    -P "${CMAKE_CURRENT_SOURCE_DIR}/check.cmake")
set_tests_properties(affluent-termination-supporting-invariants-disabled PROPERTIES LABELS affluent-termination TIMEOUT 30)
add_test(NAME affluent-termination-supporting-invariants-cycle
  COMMAND "${CMAKE_COMMAND}" "-DTOOL=$<TARGET_FILE:affluent-termination>"
    "-DINPUT=${CMAKE_CURRENT_SOURCE_DIR}/supporting-invariants.c"
    "-DOPTIONS=--function;becomes_stuck;--signed-overflow;wrap"
    -DKNOWN_NONTERMINATING=ON
    -P "${CMAKE_CURRENT_SOURCE_DIR}/check.cmake")
set_tests_properties(affluent-termination-supporting-invariants-cycle PROPERTIES LABELS affluent-termination TIMEOUT 30)

foreach(entry IN ITEMS bit_rank parity_rank split_sign guard_distance
    spurious_self_loop reachable_self_loop)
  set(status 0)
  set(pattern "TERMINATING ${entry}")
  set(extra)
  if(entry STREQUAL "parity_rank")
    set(extra --require-transitivity)
  elseif(entry STREQUAL "split_sign")
    set(pattern "split paths: [1-9]")
    set(extra --stats)
  elseif(entry STREQUAL "guard_distance")
    set(pattern "derived rank queries: [1-9][0-9]*, split paths: 0")
    set(extra --stats)
  elseif(entry STREQUAL "spurious_self_loop")
    set(pattern "ranking invariant:")
    set(extra --show-proof --no-supporting-invariants)
  elseif(entry STREQUAL "reachable_self_loop")
    set(status 5)
    set(pattern "modeled self-loop")
  endif()
  add_test(NAME affluent-termination-rank-refinement-${entry}
    COMMAND "${CMAKE_COMMAND}" "-DTOOL=$<TARGET_FILE:affluent-termination>"
      "-DINPUT=${CMAKE_CURRENT_SOURCE_DIR}/rank-refinement.c"
      "-DOPTIONS=--function;${entry};${extra}"
      "-DEXPECTED_STATUS=${status}" "-DEXPECTED_OUTPUT=${pattern}"
      -P "${CMAKE_CURRENT_SOURCE_DIR}/check.cmake")
  set_tests_properties(affluent-termination-rank-refinement-${entry}
    PROPERTIES LABELS affluent-termination TIMEOUT 30)
endforeach()
add_test(NAME affluent-termination-rank-refinement-disabled
  COMMAND "${CMAKE_COMMAND}" "-DTOOL=$<TARGET_FILE:affluent-termination>"
    "-DINPUT=${CMAKE_CURRENT_SOURCE_DIR}/rank-refinement.c"
    "-DOPTIONS=--function;bit_rank;--no-path-rank-refinement"
    "-DEXPECTED_STATUS=5" "-DEXPECTED_OUTPUT=no rank found for a feasible path"
    -P "${CMAKE_CURRENT_SOURCE_DIR}/check.cmake")
set_tests_properties(affluent-termination-rank-refinement-disabled
  PROPERTIES LABELS affluent-termination TIMEOUT 30)
foreach(mode IN ITEMS enabled disabled)
  set(options --function mixed_rank --no-lexicographic --no-path-rank-refinement --stats)
  set(queries "[1-9]")
  if(mode STREQUAL "disabled")
    list(APPEND options --no-family-selection)
    set(queries "0")
  endif()
  add_test(NAME affluent-termination-iterative-selection-${mode}
    COMMAND "${CMAKE_COMMAND}" "-DTOOL=$<TARGET_FILE:affluent-termination>"
      "-DINPUT=${CMAKE_CURRENT_SOURCE_DIR}/rank-refinement.c"
      "-DOPTIONS=${options}" -DUSE_DEFAULT_ITERATIVE_RANKING=ON
      "-DEXPECTED_STATUS=0"
      "-DEXPECTED_OUTPUT=iterative rank depth reached: 1, .*family selection queries: ${queries}"
      -P "${CMAKE_CURRENT_SOURCE_DIR}/check.cmake")
  set_tests_properties(affluent-termination-iterative-selection-${mode}
    PROPERTIES LABELS affluent-termination TIMEOUT 30)
endforeach()

# Seven initial families, 32 depth-zero combinations and the depth-one
# global proof account for 40 checks. Require additional checks during
# depth one. The soft time slices make the exact number machine-dependent.
set(budget_options --function run --require-transitivity --no-shortcut-repair
  --no-ranking-templates --no-path-rank-refinement --stats --iterative-ranking-seconds 20)
affluence_case(ranking-budget 0
  "families checked: (4[1-9]|[5-9][0-9]|[1-9][0-9][0-9]+), .*iterative rank depth reached: 1"
  ${budget_options} --no-path-generalization)

# A single substitution in the generalized family also gives a scalar proof.
add_test(NAME affluent-termination-ranking-budget-scalar
  COMMAND "${CMAKE_COMMAND}" "-DTOOL=$<TARGET_FILE:affluent-termination>"
    "-DINPUT=${CMAKE_CURRENT_SOURCE_DIR}/ranking-budget.c"
    "-DOPTIONS=${budget_options};--no-lexicographic"
    "-DEXPECTED_STATUS=0"
    "-DEXPECTED_OUTPUT=certificate strategy 1: iterative-ranking.*iterative rank depth reached: 0"
    -P "${CMAKE_CURRENT_SOURCE_DIR}/check.cmake")
set_tests_properties(affluent-termination-ranking-budget-scalar
  PROPERTIES LABELS affluent-termination TIMEOUT 30)

add_test(NAME affluent-termination-iterative-repair
  COMMAND "${CMAKE_COMMAND}" "-DTOOL=$<TARGET_FILE:affluent-termination>"
    "-DINPUT=${CMAKE_CURRENT_SOURCE_DIR}/rank-refinement.c"
    "-DOPTIONS=--function;iterative_repair;--no-lexicographic;--no-path-rank-refinement;--no-family-selection;--stats"
    -DUSE_DEFAULT_ITERATIVE_RANKING=ON
    "-DEXPECTED_STATUS=0" "-DEXPECTED_OUTPUT=certificate strategy 1: concrete-shortcut.*iterative rank depth reached: 1"
    -P "${CMAKE_CURRENT_SOURCE_DIR}/check.cmake")
set_tests_properties(affluent-termination-iterative-repair
  PROPERTIES LABELS affluent-termination TIMEOUT 30)

add_test(NAME affluent-termination-iterative-ranking
  COMMAND "${CMAKE_COMMAND}" "-DTOOL=$<TARGET_FILE:affluent-termination>"
    "-DINPUT=${CMAKE_CURRENT_SOURCE_DIR}/rank-refinement.c"
    "-DOPTIONS=--function;deeper_bit_rank;--require-transitivity;--no-path-rank-refinement;--stats"
    -DUSE_DEFAULT_ITERATIVE_RANKING=ON
    "-DEXPECTED_STATUS=0" "-DEXPECTED_OUTPUT=iterative rank depth reached: 1"
    -P "${CMAKE_CURRENT_SOURCE_DIR}/check.cmake")
set_tests_properties(affluent-termination-iterative-ranking
  PROPERTIES LABELS affluent-termination TIMEOUT 30)

affluence_case(overflow-relational 0 "loop-head relational facts:"
  --function run --show-proof --no-overflow-induction --no-supporting-invariants)
affluence_case(overflow-induction 0 "signed overflow ruled out by two-step induction"
  --function run --no-relational-facts --no-interval-facts --no-supporting-invariants)
foreach(name IN ITEMS overflow-relational overflow-induction)
  add_test(NAME affluent-termination-${name}-fallbacks-off
    COMMAND "${CMAKE_COMMAND}" "-DTOOL=$<TARGET_FILE:affluent-termination>"
      "-DINPUT=${CMAKE_CURRENT_SOURCE_DIR}/${name}.c"
      "-DOPTIONS=--function;run;--no-relational-facts;--no-overflow-induction;--no-interval-facts;--no-supporting-invariants"
      "-DEXPECTED_STATUS=5" "-DEXPECTED_OUTPUT=possible signed overflow"
      -P "${CMAKE_CURRENT_SOURCE_DIR}/check.cmake")
  set_tests_properties(affluent-termination-${name}-fallbacks-off PROPERTIES
    LABELS affluent-termination TIMEOUT 30)
endforeach()

affluence_case(symbolic-shortcut 0 "symbolic shortcut successes: [1-9]"
  --function run --stats --no-family-selection --no-path-rank-refinement)
affluence_case(symbolic-shortcut-transitive 0 "symbolic shortcut successes: [1-9]"
  --function run --stats --require-transitivity)
affluence_case(symbolic-shortcut-cycle 5 "UNKNOWN" --function run)
foreach(variant IN ITEMS singleton-only direct cycle-direct)
  set(input symbolic-shortcut)
  set(options --function run --stats --no-family-selection --no-path-rank-refinement)
  if(variant STREQUAL "singleton-only")
    list(APPEND options --no-symbolic-shortcuts)
    set(pattern "symbolic shortcut attempts: 0")
  else()
    list(APPEND options --require-transitivity)
    set(pattern "UNKNOWN")
    if(variant STREQUAL "cycle-direct")
      set(input symbolic-shortcut-cycle)
    else()
      set(pattern "symbolic shortcut attempts: [1-9]")
    endif()
  endif()
  add_test(NAME affluent-termination-symbolic-shortcut-${variant}
    COMMAND "${CMAKE_COMMAND}" "-DTOOL=$<TARGET_FILE:affluent-termination>"
      "-DINPUT=${CMAKE_CURRENT_SOURCE_DIR}/${input}.c" "-DOPTIONS=${options}"
      "-DEXPECTED_STATUS=5" "-DEXPECTED_OUTPUT=${pattern}"
      -P "${CMAKE_CURRENT_SOURCE_DIR}/check.cmake")
  set_tests_properties(affluent-termination-symbolic-shortcut-${variant}
    PROPERTIES LABELS affluent-termination TIMEOUT 30)
endforeach()

# Verify propagation through a copy, reversed comparisons, bypassed guards,
# overwritten values, and the difference between strict and non-strict bounds.
foreach(mode IN ITEMS affluence transitive)
  set(flags --show-proof)
  if(mode STREQUAL "transitive")
    list(APPEND flags --require-transitivity)
  endif()
  foreach(entry IN ITEMS run ascending)
    nested_case(exit-inequality-${mode}-${entry} nested-exit-inequality ${entry}
      compositional 0 "inner exit [0-9]+ inequality:" ${flags})
  endforeach()
  foreach(entry IN ITEMS early_break overwritten non_strict)
    nested_case(exit-inequality-${mode}-${entry} nested-exit-inequality ${entry}
      compositional 5 "UNKNOWN" ${flags})
  endforeach()
endforeach()
nested_case(exit-inequality-disabled nested-exit-inequality run compositional
  5 "UNKNOWN" --no-inner-exit-inequalities)

affluence_case(path-limit 5 "loop path limit reached" --function run)

foreach(mode IN ITEMS affluence transitive)
  set(flags)
  if(mode STREQUAL "transitive")
    set(flags --require-transitivity)
  endif()
  nested_case(positive-doubling-${mode} nested-entry-facts double_positive
    compositional 0 "inner loop entry facts" --show-proof ${flags})
  foreach(entry IN ITEMS failed_rank failed_composition)
    nested_case(refine-${mode}-${entry} rank-refinement ${entry}
      compositional 0 "failure refinements: [1-9]"
      --iterative-ranking-seconds 10 --stats ${flags})
  endforeach()
endforeach()
nested_case(positive-doubling-disabled nested-entry-facts double_positive
  compositional 5 "possible signed overflow" --no-inner-entry-facts)
nested_case(positive-doubling-disabled-wrap nested-entry-facts double_positive
  compositional 5 "modeled self-loop" --no-inner-entry-facts
  --signed-overflow wrap)

add_executable(affluent-precedence-graph precedence_graph.cpp)
target_link_libraries(affluent-precedence-graph affluent-termination-lib)
add_test(NAME affluent-termination-precedence-graph COMMAND affluent-precedence-graph)
set_tests_properties(affluent-termination-precedence-graph PROPERTIES LABELS affluent-termination)

function(scc_case name entry status pattern)
  set(options --function ${entry} --stats --check-transitivity --no-family-selection
    --no-path-rank-refinement --no-ranking-templates ${ARGN})
  add_test(NAME affluent-termination-scc-${name}
    COMMAND "${CMAKE_COMMAND}" "-DTOOL=$<TARGET_FILE:affluent-termination>"
      "-DINPUT=${CMAKE_CURRENT_SOURCE_DIR}/scc-ranking.c"
      "-DOPTIONS=${options}" "-DEXPECTED_STATUS=${status}"
      "-DEXPECTED_OUTPUT=${pattern}" -P "${CMAKE_CURRENT_SOURCE_DIR}/check.cmake")
  set_tests_properties(affluent-termination-scc-${name}
    PROPERTIES LABELS affluent-termination TIMEOUT 30)
endfunction()

scc_case(scalar scalar 0 "max rank arity: 1, transitive: no.*certificate strategy 1: scc-merge"
  --no-shortcut-repair --no-lexicographic)
scc_case(lex local_lex 0 "max rank arity: 2, transitive: no.*certificate strategy 1: scc-merge"
  --no-shortcut-repair)
scc_case(no-lex local_lex 5 "UNKNOWN.*SCC merge attempts: 1" --no-shortcut-repair --no-lexicographic)
scc_case(disabled local_lex 5 "UNKNOWN.*SCC merge attempts: 0" --no-shortcut-repair --no-scc-merging)
scc_case(transitive local_lex 5 "UNKNOWN.*SCC merge attempts: 0" --require-transitivity)
scc_case(cycle cycle 5 "UNKNOWN.*SCC merge attempts: 1")
scc_case(shared shared_edge 0 "cycle prioritizations: 1")
scc_case(first-cycle shared_edge 0 "cycle prioritizations: 0" --no-cycle-prioritization)
scc_case(sum sum_rank 0 "max rank arity: 1, transitive: no.*certificate strategy 1: scc-merge"
  --no-shortcut-repair --no-lexicographic)
scc_case(difference difference 0 "max rank arity: 1, transitive: no.*certificate strategy 1: scc-merge"
  --no-shortcut-repair --no-lexicographic)
scc_case(lex-sum lex_sum 0 "max rank arity: 2, transitive: no.*certificate strategy 1: scc-merge"
  --no-shortcut-repair)
scc_case(lex-sum-disabled lex_sum 5 "UNKNOWN.*SCC merge attempts: 1"
  --no-shortcut-repair --no-lexicographic)

add_executable(affluent-family-batches family_batches.cpp)
generic_includes(affluent-family-batches)
add_test(NAME affluent-termination-family-batches COMMAND affluent-family-batches)
set_tests_properties(affluent-termination-family-batches
  PROPERTIES LABELS affluent-termination TIMEOUT 10)
