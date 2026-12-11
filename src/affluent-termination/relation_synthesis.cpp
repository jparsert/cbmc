// Author: OpenAI Codex
/// \file
/// Enumerate finite-width ranking expressions and verify their strict order.

#include <util/arith_tools.h>

#include <goto-synthesizer/cegis_evaluator.h>
#include <goto-synthesizer/expr_enumerator.h>

#include "relations.h"

std::optional<exprt> affluence_obligationst::synthesize_progress(
  const exprt &step,
  const std::vector<symbol_exprt> &variables,
  const loop_relation_spacet &space) const
{
  expr_sett inputs;
  std::vector<exprt> symbols;
  for(const auto &v : variables)
    if(v.type().id() == ID_unsignedbv || v.type().id() == ID_signedbv)
    {
      inputs.insert(v);
      symbols.push_back(v);
      symbols.push_back(space.post_value(v));
    }

  // Bound the quadratic grammar before enumeration. Scalar proofs have
  // already been attempted even for functions exceeding this limit.
  if(inputs.size() > 8)
    return {};

  leaf_enumeratort leaves(inputs, ns);
  std::vector<cext> examples;
  for(const auto &op : {ID_plus, ID_minus})
  {
    binary_functional_enumeratort terms(op, leaves, leaves, ns);
    for(const auto &term : terms.enumerate(3))
    {
      // Simplification may rewrite x+x as a multiplication, outside the
      // contract evaluator's arithmetic fragment.
      if(term.id() != op)
        continue;
      for(const auto &order : {ID_lt, ID_gt})
      {
        binary_relation_exprt progress(space.post_value(term), order, term);
        cegis_evaluatort evaluator(progress, examples);
        bool rejected = false;
        for(const auto &example : examples)
          if(!evaluator.holds_on(example))
          {
            rejected = true;
            break;
          }
        if(rejected)
          continue;

        cext example(cext::violation_typet::cex_other);
        ++sat_queries;
        const auto start = std::chrono::steady_clock::now();
        auto result = cegis_verifiert::verify_relation(
          and_exprt(step, not_exprt(progress)), symbols, ns, messages, example);
        solver_time += std::chrono::steady_clock::now() - start;
        if(result == decision_proceduret::resultt::D_UNSATISFIABLE)
          return progress;
        if(result == decision_proceduret::resultt::D_ERROR)
          throw affluence_inconclusivet("relation verifier failed");
        if(example.loop_entry_values.size() == symbols.size())
          examples.push_back(std::move(example));
      }
    }
  }
  return {};
}

namespace
{
/// Enumerate max(u, max(v-c, 0)) using unsigned saturating subtraction.
void append_truncated_maxima(
  const std::vector<symbol_exprt> &variables,
  std::vector<exprt> &terms)
{
  for(const auto &u : variables)
    for(const auto &v : variables)
    {
      if(u == v || u.type() != v.type() || u.type().id() != ID_unsignedbv)
        continue;
      for(int offset : {0, 1, 2})
      {
        const exprt c = from_integer(offset, v.type());
        const if_exprt truncated(
          less_than_exprt(v, c), from_integer(0, v.type()), minus_exprt(v, c));
        terms.emplace_back(
          if_exprt(less_than_exprt(u, truncated), truncated, u));
      }
    }
}
} // namespace

std::vector<exprt>
ranking_template_terms(const std::vector<symbol_exprt> &variables)
{
  // Register generators here. Each appends finite-width integer terms, and
  // the caller checks their ranking obligations against the actual steps.
  using generatort =
    void (*)(const std::vector<symbol_exprt> &, std::vector<exprt> &);
  static const generatort generators[] = {append_truncated_maxima};
  std::vector<exprt> terms;
  for(auto generate : generators)
    generate(variables, terms);
  return terms;
}
