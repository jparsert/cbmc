add_library(affluent-termination-lib
  inline_helpers.cpp
  lean_certificate.cpp
  loop_facts.cpp
  loop_model.cpp
  ranking_synthesis.cpp
  relation_synthesis.cpp
  cycle_synthesis.cpp
  symbolic_shortcuts.cpp
  relations.cpp
  affluence.cpp)
generic_includes(affluent-termination-lib)
target_link_libraries(affluent-termination-lib expression-synthesis analyses ansi-c goto-programs solvers langapi util)
add_executable(affluent-termination main.cpp)
target_link_libraries(affluent-termination affluent-termination-lib)
install(TARGETS affluent-termination DESTINATION ${CMAKE_INSTALL_BINDIR})
