// Author: OpenAI Codex
/// \file
/// Command line and human-readable proof output.

#include <util/config.h>
#include <util/std_code.h>
#include <util/std_expr.h>
#include <util/exit_codes.h>
#include <util/format_expr.h>
#include <util/namespace.h>
#include <util/options.h>
#include <util/parse_options.h>
#include <util/version.h>

#include <goto-programs/initialize_goto_model.h>

#include <ansi-c/ansi_c_language.h>
#include <ansi-c/gcc_version.h>
#include <ansi-c/goto-conversion/goto_check_c.h>
#include <langapi/mode.h>

#include "affluence.h"
#include "inline_helpers.h"
#include "lean_certificate.h"

#include <algorithm>
#include <charconv>
#include <list>
#include <chrono>
#include <fstream>
#include <iostream>

namespace
{
// Count expression-tree nodes, including operators, constants and variables.
// Repeated subexpressions count each time they occur in a clause.
std::size_t relation_symbols(const exprt &expression)
{
  std::size_t count = 1;
  for(const auto &operand : expression.operands())
    count += relation_symbols(operand);
  return count;
}

void print_certificate(
  const single_loop_modelt &loop,
  const affluence_certificatet &proof,
  bool show_proof)
{
  if(show_proof)
  {
    if(!loop.has_loop)
      std::cout << "acyclic control flow\n";
    else if(proof.relations.empty() && !loop.no_first_backedge)
      std::cout << "no feasible head-to-head step\n";
    for(std::size_t i = 0; i < proof.relations.size(); ++i)
    {
      const auto &relation = proof.relations[i];
      std::cout << "T" << i + 1 << " = " << format(relation.clause)
                << "\n   rank: " << format(relation.progress) << '\n';
    }
  }
  if(proof.transitive_union.has_value())
    std::cout << "transitive union: "
              << (*proof.transitive_union ? "yes" : "no") << '\n';
}

void lower_nondet_calls(goto_modelt &model, const std::list<std::string> &names)
{
  if(names.empty())
    return;

  auto &functions = model.goto_functions.function_map;
  for(auto &entry : functions)
    for(auto &instruction : entry.second.body.instructions)
    {
      if(
        !instruction.is_function_call() ||
        instruction.call_function().id() != ID_symbol ||
        !instruction.call_arguments().empty())
        continue;

      const auto &target = to_symbol_expr(instruction.call_function());
      const auto &name = target.identifier();
      if(std::find(names.begin(), names.end(), id2string(name)) == names.end())
        continue;

      const auto definition = functions.find(name);
      if(definition != functions.end() && definition->second.body_available())
        continue;

      const auto &signature = to_code_type(target.type());
      const auto &type = signature.return_type();
      if(
        ((!signature.parameters().empty() || signature.has_ellipsis()) &&
         !signature.is_KnR()) ||
        (type.id() != ID_signedbv && type.id() != ID_unsignedbv &&
         type.id() != ID_c_bool && type.id() != ID_bool))
        continue;

      const auto &lhs = instruction.call_lhs();
      if(lhs.is_nil())
      {
        instruction.turn_into_skip();
        continue;
      }

      const auto &location = instruction.source_location();
      exprt value = side_effect_expr_nondett(
        type.id() == ID_c_bool ? bool_typet() : type, location);
      if(value.type() != lhs.type())
        value = typecast_exprt(std::move(value), lhs.type());
      auto assignment = goto_programt::make_assignment(lhs, value, location);
      assignment.labels = instruction.labels;
      instruction.swap(assignment);
    }
}

class affluent_optionst : public parse_options_baset
{
public:
  affluent_optionst(int argc, const char **argv)
    : parse_options_baset(
        "(function):(nondet-function):(export-lean-certificate):(show-proof)"
        "(check-transitivity)(also-check-transitive)("
        "require-transitivity)("
        "no-interval-facts)(no-first-entry)(no-relational-facts)(no-overflow-"
        "induction)(no-inner-entry-facts)(no-inner-exit-inequalities)(no-supporting-invariants)(no-"
        "lexicographic)(no-path-"
        "generalization)(no-path-rank-refinement)(no-ranking-templates)"
        "(no-scc-merging)(no-cycle-prioritization)"
        "(no-shortcut-repair)(no-symbolic-shortcuts)(no-family-selection)(no-inline-"
        "helpers)(no-sequential-loops)(nested-loops):(stats)("
        "signed-overflow):(iterative-ranking-seconds):(version)(32)(64)",
        argc,
        argv,
        "affluent-termination")
  {
  }

  void help() override
  {
    std::cout
      << "Usage: affluent-termination [options] file.c\n"
      << "  --function NAME       analyze this function (default: main)\n"
      << "  --nondet-function NAME  model a declared integer choice (repeatable)\n"
      << "  --export-lean-certificate FILE  write a Lean proof for the model\n"
      << "  --show-proof          print the ordered relations (#next = "
         "post-state)\n"
      << "  --check-transitivity  test the union of the accepted relations\n"
      << "  --also-check-transitive  check unions after proof search\n"
      << "  --require-transitivity  search for a transitive union\n"
      << "  --no-interval-facts   disable loop-head interval bounds\n"
      << "  --no-first-entry      disable the first-iteration feasibility "
         "check\n"
      << "  --no-relational-facts  disable relational facts for overflow "
         "checks\n"
      << "  --no-overflow-induction  disable two-step overflow induction\n"
      << "  --no-supporting-invariants  disable loop-head fact search\n"
      << "  --no-inner-exit-inequalities  disable verified inner exit bounds\n"
      << "  --no-inner-entry-facts  disable inner-loop comparison synthesis\n"
      << "  --no-lexicographic   disable all lexicographic rank synthesis\n"
      << "  --no-path-generalization  disable unbounded scalar path widening\n"
      << "  --no-path-rank-refinement  disable derived ranks and path "
         "refinement\n"
      << "  --no-ranking-templates  disable compound ranking templates\n"
      << "  --no-symbolic-shortcuts  disable symbolic composition repair\n"
      << "  --no-scc-merging       disable joint ranking of cyclic components\n"
      << "  --no-cycle-prioritization  retain first-cycle shortcut order\n"
      << "  --no-shortcut-repair  disable witness-guided shortcut synthesis\n"
      << "  --no-family-selection  disable SAT-guided affluent family "
         "selection\n"
      << "  --no-inline-helpers  disable direct helper inlining\n"
      << "  --no-sequential-loops  limit analysis to a single loop head\n"
      << "  --nested-loops MODE  compositional (default), cutpoints, or off\n"
      << "  --stats               print synthesis counters and elapsed time\n"
      << "  --iterative-ranking-seconds N  analysis budget in seconds "
         "(default: 30, "
         "0 disables iterative ranking)\n"
      << "  --signed-overflow MODE  unknown (default) or wrap\n"
      << "  --32, --64            select CBMC's target word model\n"
      << "  --version             print the CBMC version\n";
  }

  int doit() override
  {
    if(cmdline.isset("version"))
    {
      std::cout << CBMC_VERSION << '\n';
      return CPROVER_EXIT_SUCCESS;
    }
    if(cmdline.args.size() != 1 || config.set(cmdline))
    {
      usage_error();
      return CPROVER_EXIT_USAGE_ERROR;
    }
    ui_message_handler.set_verbosity(messaget::M_WARNING);
    register_language(new_ansi_c_language);
    if(config.ansi_c.preprocessor == configt::ansi_ct::preprocessort::GCC)
    {
      gcc_versiont gcc;
      gcc.get("gcc");
      configure_gcc(gcc);
    }

    const auto function = cmdline.value_opt("function").value_or("main");
    unsigned iterative_seconds = 30;
    if(const auto value = cmdline.value_opt("iterative-ranking-seconds"))
    {
      const auto end = value->data() + value->size();
      const auto result =
        std::from_chars(value->data(), end, iterative_seconds);
      if(
        result.ec != std::errc{} || result.ptr != end ||
        iterative_seconds > 86400)
      {
        std::cerr
          << "Provide 0 to 86400 seconds for --iterative-ranking-seconds.\n";
        return CPROVER_EXIT_USAGE_ERROR;
      }
    }
    const auto nested_mode =
      cmdline.value_opt("nested-loops").value_or("compositional");
    nested_loop_strategyt nested = nested_loop_strategyt::compositional;
    if(nested_mode == "off")
      nested = nested_loop_strategyt::off;
    else if(nested_mode == "cutpoints")
      nested = nested_loop_strategyt::cutpoints;
    else if(nested_mode != "compositional")
    {
      std::cerr << "Invalid --nested-loops mode. Use off, compositional, or "
                   "cutpoints.\n";
      return CPROVER_EXIT_USAGE_ERROR;
    }
    const auto overflow_mode =
      cmdline.value_opt("signed-overflow").value_or("unknown");
    if(overflow_mode != "unknown" && overflow_mode != "wrap")
    {
      std::cerr << "Invalid --signed-overflow mode; use unknown or wrap\n";
      return CPROVER_EXIT_USAGE_ERROR;
    }
    std::cout << "Arithmetic semantics: signed overflow " << overflow_mode
              << '\n';
    optionst options;
    if(cmdline.isset("function"))
      options.set_option("function", function);
    auto model =
      initialize_goto_model(cmdline.args, ui_message_handler, options);
    options.set_option("signed-overflow-check", true);
    options.set_option("div-by-zero-check", true);
    options.set_option("undefined-shift-check", true);

    const namespacet ns(model.symbol_table);
    const affluence_obligationst solver(
      ns, ui_message_handler, cmdline.isset("require-transitivity"));
    const auto start = std::chrono::steady_clock::now();
    auto print_stats = [&]
    {
      if(cmdline.isset("stats"))
        std::cout << "rank pairs tried: " << solver.rank_pairs_tried
                  << ", SAT calls: " << solver.sat_queries
                  << ", solver seconds: " << solver.solver_time.count()
                  << ", failure refinements: " << solver.failure_refinements
                  << ", families checked: " << solver.families_checked
                  << ", derived rank queries: " << solver.derived_rank_queries
                  << ", split paths: " << solver.split_paths
                  << ", iterative rank terms: " << solver.iterative_rank_terms
                  << ", iterative rank depth reached: "
                  << solver.iterative_rank_depth
                  << ", composition queries: " << solver.composition_queries
                  << ", composition cache hits: "
                  << solver.composition_cache_hits
                  << ", shortcut attempts: " << solver.shortcut_attempts
                  << ", symbolic shortcut attempts: "
                  << solver.symbolic_shortcut_attempts
                  << ", symbolic shortcut successes: "
                  << solver.symbolic_shortcut_successes
                  << ", family selection queries: "
                  << solver.family_selection_queries << ", analysis seconds: "
                  << std::chrono::duration<double>(
                       std::chrono::steady_clock::now() - start)
                       .count()
                  << ", failed derived rank queries: "
                  << solver.derived_rank_counterexamples
                  << ", speculative queries abandoned: "
                  << solver.speculative_queries_abandoned
                  << ", SCC merge attempts: " << solver.scc_merge_attempts
                  << ", cycle prioritizations: " << solver.cycle_prioritizations
                  << '\n';
    };
    try
    {
      auto nondet_functions = cmdline.get_values("nondet-function");
      nondet_functions.push_back("nondet");
      lower_nondet_calls(model, nondet_functions);
      if(!cmdline.isset("no-inline-helpers"))
        inline_affluence_helpers(model, function, ui_message_handler);
      // Instrument the expanded body so helper arithmetic is checked too.
      goto_check_c(options, model, ui_message_handler);
      if(overflow_mode == "wrap")
      {
        // Preserve division and remainder overflow checks, which have no
        // chosen wraparound interpretation; discard only arithmetic checks.
        for(auto &entry : model.goto_functions.function_map)
          for(auto &instruction : entry.second.body.instructions)
            if(
              instruction.is_assert() &&
              instruction.source_location().get_property_class() == "overflow")
            {
              const auto comment =
                id2string(instruction.source_location().get_comment());
              if(
                comment.find("arithmetic overflow on signed division") != 0 &&
                comment.find("result of signed mod is not representable") != 0)
                instruction =
                  goto_programt::make_skip(instruction.source_location());
            }
      }
      model.goto_functions.update();
      auto loops = extract_affluence_loops(
        model,
        function,
        solver,
        {!cmdline.isset("no-interval-facts"),
         !cmdline.isset("no-first-entry"),
         !cmdline.isset("no-relational-facts"),
         !cmdline.isset("no-overflow-induction"),
         !cmdline.isset("no-inner-entry-facts"),
         !cmdline.isset("no-path-rank-refinement"),
         !cmdline.isset("no-supporting-invariants"),
         !cmdline.isset("no-inner-exit-inequalities")},
        !cmdline.isset("no-sequential-loops"),
        nested);
      if(loops.empty())
        loops.emplace_back();

      const affluence_search_optionst search{
        !cmdline.isset("no-lexicographic"),
        !cmdline.isset("no-path-generalization"),
        !cmdline.isset("no-ranking-templates"),
        !cmdline.isset("no-shortcut-repair"),
        !cmdline.isset("no-path-rank-refinement"),
        iterative_seconds
          ? std::optional<std::chrono::steady_clock::time_point>(
              start + std::chrono::seconds(iterative_seconds))
          : std::nullopt,
        !cmdline.isset("no-family-selection"),
        !cmdline.isset("no-symbolic-shortcuts"),
        !cmdline.isset("no-scc-merging"),
        !cmdline.isset("no-cycle-prioritization")};
      std::vector<affluence_certificatet> proofs;
      for(const auto &loop : loops)
        proofs.push_back(prove_by_affluence(
          loop, solver, cmdline.isset("check-transitivity"), search));

      if(cmdline.isset("stats"))
        std::cout << "search seconds: "
                  << std::chrono::duration<double>(
                       std::chrono::steady_clock::now() - start)
                       .count()
                  << '\n';

      // Keep portfolio diagnostics outside the shared search budget and
      // solver counters. The wall-clock limit still covers the full process.
      if(cmdline.isset("also-check-transitive") && !solver.transitive_only)
      {
        const affluence_obligationst diagnostic(ns, ui_message_handler);
        const auto begin = std::chrono::steady_clock::now();
        for(std::size_t i = 0; i < proofs.size(); ++i)
        {
          auto &proof = proofs[i];
          if(proof.transitive_union.has_value())
            continue;
          const loop_relation_spacet space(loops[i].variables);
          exprt::operandst clauses;
          for(const auto &relation : proof.relations)
            clauses.push_back(relation.clause);
          const auto joined = disjunction(clauses);
          diagnostic.try_speculative({}, [&] {
            proof.transitive_union = diagnostic.unsatisfiable(and_exprt(
              joined,
              space.on_middle_and_last(joined),
              not_exprt(space.on_first_and_last(joined))));
          });
        }
        if(cmdline.isset("stats"))
          std::cout << "diagnostic SAT calls: " << diagnostic.sat_queries
                    << ", diagnostic seconds: "
                    << std::chrono::duration<double>(
                         std::chrono::steady_clock::now() - begin)
                         .count()
                    << '\n';
      }

      if(const auto file = cmdline.value_opt("export-lean-certificate"))
      {
        const auto generated = lean_certificate(loops, proofs);
        std::ofstream output(*file);
        output << generated;
        output.close();
        if(!output)
          throw affluence_inconclusivet(
            "could not write Lean certificate: " + *file);
      }

      std::cout << "TERMINATING " << function << '\n';
      const bool show = cmdline.isset("show-proof");
      if(show && nested != nested_loop_strategyt::off)
        std::cout << "nested loop strategy: " << nested_mode << '\n';
      for(std::size_t i = 0; i < loops.size(); ++i)
      {
        const auto &loop = loops[i];
        if(loops.size() > 1 && (show || proofs[i].transitive_union.has_value()))
          std::cout << "loop " << i + 1 << " of " << loops.size() << '\n';
        if(show && !loop.interval_fact.is_true())
          std::cout << "loop-head interval: " << format(loop.interval_fact)
                    << '\n';
        if(show && !loop.relational_fact.is_true())
          std::cout << (loop.control_location ? "cutpoint invariants: "
                                              : "loop-head relational facts: ")
                    << format(loop.relational_fact) << '\n';
        if(show)
          for(const auto &entry : loop.exit_inequalities)
            std::cout << "inner exit " << entry.first << " inequality: "
                      << format(entry.second) << '\n';
        if(show && !loop.inner_entry_fact.is_true())
          std::cout << "inner loop entry facts: "
                    << format(loop.inner_entry_fact) << '\n';
        if(show && !loop.supporting_fact.is_true())
          std::cout << "supporting invariants: " << format(loop.supporting_fact)
                    << '\n';
        if(show && !proofs[i].ranking_invariant.is_true())
          std::cout << "ranking invariant: "
                    << format(proofs[i].ranking_invariant) << '\n';
        if(loop.overflow_proved_by_induction)
          std::cout << "signed overflow ruled out by two-step induction"
                    << (loops.size() > 1 ? " in loop " + std::to_string(i + 1)
                                         : "")
                    << '\n';
        if(show && loop.no_first_backedge)
          std::cout << "no feasible first back edge\n";
        if(show && loop.control_location)
          std::cout << "cutpoint state: " << format(*loop.control_location)
                    << " (GOTO location numbers)\n";
        print_certificate(loop, proofs[i], show);
      }
      if(cmdline.isset("stats"))
      {
        std::size_t total_relations = 0, total_symbols = 0;
        for(std::size_t i = 0; i < proofs.size(); ++i)
        {
          std::size_t symbols = 0;
          std::size_t rank_symbols = 0, max_arity = 0;
          for(const auto &relation : proofs[i].relations)
          {
            symbols += relation_symbols(relation.clause);
            std::vector<const exprt *> components;
            collect_rank_components(relation.progress, components);
            max_arity = std::max(max_arity, components.size());
            for(const auto *component : components)
              rank_symbols += relation_symbols(component->operands().at(1));
          }
          const auto transitive = proofs[i].transitive_union;
          const char *status = cmdline.isset("also-check-transitive")
                                 ? "unknown"
                                 : "unchecked";
          if(transitive.has_value())
            status = *transitive ? "yes" : "no";
          std::cout << "certificate metrics " << i + 1
                    << ": rank symbols: " << rank_symbols
                    << ", max rank arity: " << max_arity
                    << ", transitive: " << status << '\n';
          total_relations += proofs[i].relations.size();
          total_symbols += symbols;
          std::cout << "certificate obligation " << i + 1
                    << ": relations: " << proofs[i].relations.size()
                    << ", relation symbols: " << symbols << '\n';
          std::cout << "certificate strategy " << i + 1 << ": "
                    << proofs[i].strategy << '\n';
        }
        std::cout << "certificate relations: " << total_relations
                  << ", certificate relation symbols: " << total_symbols
                  << '\n';
      }
      print_stats();
      return CPROVER_EXIT_VERIFICATION_SAFE;
    }
    catch(const affluence_timeoutt &e)
    {
      std::cout << "TIMEOUT " << function << " (" << e.what() << ")\n";
      print_stats();
      return CPROVER_EXIT_VERIFICATION_INCONCLUSIVE;
    }
    catch(const affluence_inconclusivet &e)
    {
      std::cout << "UNKNOWN " << function << " (" << e.what() << ")\n";
      print_stats();
      return CPROVER_EXIT_VERIFICATION_INCONCLUSIVE;
    }
  }
};
} // namespace

int main(int argc, const char **argv)
{
  return affluent_optionst(argc, argv).main();
}
