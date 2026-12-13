/// Translate the checker model into Lean's fixed-width bit-vector theory.

#include "lean_certificate.h"

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/expr_util.h>

#include <algorithm>
#include <limits>
#include <map>
#include <set>
#include <sstream>

namespace
{
[[noreturn]] void unsupported(const std::string &reason)
{
  throw affluence_inconclusivet("Lean certificate export: " + reason);
}

bool is_word(const typet &type)
{
  return type.id() == ID_signedbv || type.id() == ID_unsignedbv;
}

std::string width(const typet &type)
{
  if(!is_word(type))
    unsupported("unsupported type " + id2string(type.id()));
  return std::to_string(to_bitvector_type(type).get_width());
}

std::string lean_type(const typet &type)
{
  return type.id() == ID_bool ? "Bool" : "BitVec " + width(type);
}

using namest = std::map<exprt, std::string>;

std::string render(const exprt &e, const namest &names)
{
  const auto &id = e.id();
  if(e.is_true() || e.is_false())
    return e.is_true() ? "true" : "false";
  if(id == ID_symbol)
  {
    auto name = names.find(e);
    if(name == names.end())
      unsupported("symbol outside the modeled state");
    return name->second;
  }
  if(id == ID_constant && is_word(e.type()))
  {
    mp_integer value;
    if(to_integer(to_constant_expr(e), value))
      unsupported("invalid bit-vector constant");
    const auto w = to_bitvector_type(e.type()).get_width();
    if(value < 0)
      value += power(2, w);
    return "(" + integer2string(value) + "#" + width(e.type()) + ")";
  }

  std::vector<std::string> operands;
  for(const auto &operand : e.operands())
    operands.push_back(render(operand, names));

  const auto infix = [&](const std::string &op)
  {
    if(operands.empty())
      unsupported("missing operands for " + id2string(id));
    std::string result = operands.front();
    for(std::size_t i = 1; i < operands.size(); ++i)
      result = "(" + result + " " + op + " " + operands[i] + ")";
    return result;
  };
  if(id == ID_and)
    return infix("&&");
  if(id == ID_or)
    return infix("||");
  if(id == ID_not)
    return "(!" + operands.at(0) + ")";
  if(id == ID_implies)
    return "(!" + operands.at(0) + " || " + operands.at(1) + ")";
  if(id == ID_equal || id == ID_notequal)
    return infix(id == ID_equal ? "==" : "!=");
  if(id == ID_if)
    return "(if " + operands.at(0) + " then " + operands.at(1) + " else " +
           operands.at(2) + ")";
  if(id == ID_typecast)
  {
    const auto &from = e.operands().at(0).type();
    const auto &to = e.type();
    const auto &arg = operands.at(0);
    if(from == to)
      return arg;
    if(to.id() == ID_bool && is_word(from))
      return "(" + arg + " != 0#" + width(from) + ")";
    if(to.id() == ID_bool)
      unsupported("unsupported cast to Bool");
    if(from.id() == ID_bool)
      return "(if " + arg + " then 1#" + width(to) + " else 0#" + width(to) +
             ")";
    const auto method = from.id() == ID_signedbv ? "signExtend" : "setWidth";
    return "(BitVec." + std::string(method) + " " + width(to) + " " + arg + ")";
  }
  if(id == ID_lt || id == ID_le || id == ID_gt || id == ID_ge)
  {
    const bool swapped = id == ID_gt || id == ID_ge;
    const bool strict = id == ID_lt || id == ID_gt;
    const bool signed_word = e.operands().at(0).type().id() == ID_signedbv;
    return "(BitVec." + std::string(signed_word ? "s" : "u") +
           (strict ? "lt " : "le ") + operands.at(swapped ? 1 : 0) + " " +
           operands.at(swapped ? 0 : 1) + ")";
  }
  // Inferred loop-head facts may retain signed subtraction overflow tests.
  if(
    id == ID_overflow_minus && operands.size() == 2 &&
    e.operands()[0].type().id() == ID_signedbv &&
    e.operands()[0].type() == e.operands()[1].type())
    return "(BitVec.ssubOverflow " + operands[0] + " " + operands[1] + ")";
  // CBMC can also use arithmetic IDs for non-bit-vector expressions.
  if(!is_word(e.type()))
    unsupported("unsupported expression " + id2string(id));
  if(id == ID_plus)
    return infix("+");
  if(id == ID_minus)
    return infix("-");
  if(id == ID_mult)
    return infix("*");
  if(id == ID_unary_minus)
    return "(-" + operands.at(0) + ")";
  if(id == ID_bitnot)
    return "(~~~" + operands.at(0) + ")";
  if(id == ID_bitand)
    return infix("&&&");
  if(id == ID_bitor)
    return infix("|||");
  if(id == ID_bitxor)
    return infix("^^^");
  if(id == ID_shl || id == ID_lshr || id == ID_ashr)
  {
    const auto &distance = e.operands().at(1);
    // Match CBMC's constant-distance SAT encoding.
    if(distance.is_constant())
    {
      mp_integer count;
      if(to_integer(to_constant_expr(distance), count))
        unsupported("invalid shift distance");
      if(count < 0 || count > std::numeric_limits<signed>::max())
        return operands.at(0);
    }
    if(id == ID_ashr)
      return "(BitVec.sshiftRight' " + operands.at(0) + " " + operands.at(1) +
             ")";
    return infix(id == ID_shl ? "<<<" : ">>>");
  }
  if(id == ID_div || id == ID_mod)
  {
    if(e.type().id() == ID_signedbv)
      return "(BitVec." + std::string(id == ID_div ? "sdiv " : "srem ") +
             operands.at(0) + " " + operands.at(1) + ")";
    return infix(id == ID_div ? "/" : "%");
  }
  unsupported("unsupported expression " + id2string(id));
}

/// Convert the reported strict order to decrease in an unsigned word.
std::string rank(
  const exprt &progress,
  const loop_relation_spacet &space,
  const namest &names)
{
  if(progress.id() != ID_lt && progress.id() != ID_gt)
    unsupported("expected a strict scalar rank");
  const auto &term = progress.operands().at(1);
  if(
    !is_word(term.type()) ||
    space.post_value(term) != progress.operands().at(0))
    unsupported("expected a rank compared with its post-state value");
  auto value = render(term, names);
  if(term.type().id() == ID_signedbv)
  {
    const auto w = to_bitvector_type(term.type()).get_width();
    value = "(" + value + " ^^^ " + integer2string(power(2, w - 1)) + "#" +
            width(term.type()) + ")";
  }
  if(progress.id() == ID_gt)
    value = "(~~~" + value + ")";
  return value;
}

void emit_rank_proof(
  std::ostream &out,
  const exprt &progress,
  const loop_relation_spacet &space,
  const namest &names,
  std::size_t index)
{
  const auto suffix = std::to_string(index);
  const auto clause = "clause" + suffix;
  const auto base = "rank" + suffix;
  std::vector<const exprt *> components;
  collect_rank_components(progress, components);
  if(components.empty())
    unsupported("empty lexicographic rank");
  std::vector<std::string> ranks;
  for(const auto *component : components)
  {
    const auto name =
      components.size() == 1 ? base : base + "_" + std::to_string(ranks.size());
    const auto term = rank(*component, space, names);
    out << "\ndef " << name << " (x : State) : BitVec "
        << width(component->operands().at(1).type()) << " :=\n  " << term
        << '\n';
    ranks.push_back(name);
  }

  out << "\nprivate theorem wf" << suffix << " : Affluence.Terminates "
      << clause << " := by\n";
  if(ranks.size() == 1)
  {
    out << "  apply Affluence.terminates_of_rank (fun x => (" << base
        << " x).toNat)\n  intro x y h\n  change " << base << " y < " << base
        << " x\n  unfold " << clause << " at h\n  unfold " << base
        << "\n  bv_decide\n";
    return;
  }

  // Fold from the last component so the highest priority is outermost.
  std::string tuple = ranks.back() + " x";
  const std::string bitvec_wf = "Affluence.bitvec_lt_wellFounded";
  std::string wf = bitvec_wf;
  for(std::size_t i = ranks.size() - 1; i > 0; --i)
  {
    tuple = "(" + ranks[i - 1] + " x, " + tuple + ")";
    wf = "(Affluence.lex_wellFounded " + bitvec_wf + " " + wf + ")";
  }
  out << "  apply Affluence.terminates_of_wf_rank (fun x => " << tuple << ") "
      << wf << "\n  intro x y h\n  unfold " << clause
      << " at h\n  simp only [Prod.lex_def";
  for(const auto &name : ranks)
    out << ", " << name;
  out << "]\n  bv_decide\n";
}

// A negative literal may appear as either unary negation or its unsigned
// bit pattern. Normalize both in the proof, leaving the exported model intact.
void collect_neg_two_widths(const exprt &e, std::set<std::size_t> &widths)
{
  if(e.id() == ID_mult && is_word(e.type()))
  {
    const auto w = to_bitvector_type(e.type()).get_width();
    for(const auto &operand : e.operands())
    {
      if(operand.type() != e.type() || w < 3)
        continue;
      const bool negated = operand.id() == ID_unary_minus;
      const exprt &literal = negated ? operand.operands().at(0) : operand;
      mp_integer value;
      if(
        literal.is_constant() && !to_integer(to_constant_expr(literal), value) &&
        (negated ? value == 2 : value == -2 || value == power(2, w) - 2))
        widths.insert(w);
    }
  }
  for(const auto &operand : e.operands())
    collect_neg_two_widths(operand, widths);
}

void emit_loop(
  std::ostream &out,
  const single_loop_modelt &loop,
  const affluence_certificatet &proof,
  std::size_t index)
{
  const loop_relation_spacet space(loop.variables);
  namest names;
  out << "namespace Loop" << index << "\n\nstructure State where\n";
  if(loop.variables.empty())
    out << "  unused : Bool\n";
  for(std::size_t i = 0; i < loop.variables.size(); ++i)
  {
    const auto &v = loop.variables[i];
    const auto field = "v" + std::to_string(i);
    names.emplace(v, "x." + field);
    names.emplace(space.post_value(v), "y." + field);
    auto identifier = id2string(v.identifier());
    std::replace_if(
      identifier.begin(),
      identifier.end(),
      [](char c) { return c == '\n' || c == '\r'; },
      ' ');
    out << "  " << field << " : " << lean_type(v.type()) << " -- " << identifier
        << '\n';
  }

  exprt::operandst steps;
  for(auto path : loop.paths)
  {
    path.guard = conjunction(path.guard, proof.ranking_invariant);
    steps.push_back(space.exact_step(path));
  }
  out << "\ndef step (x y : State) : Prop :=\n  "
      << render(disjunction(steps), names) << " = true\n";

  std::set<std::size_t> neg_two_widths;
  for(const auto &step : steps)
    collect_neg_two_widths(step, neg_two_widths);

  const auto count = proof.relations.size();
  for(std::size_t i = 0; i < count; ++i)
  {
    const auto &relation = proof.relations[i];
    collect_neg_two_widths(relation.clause, neg_two_widths);
    out << "\ndef clause" << i << " (x y : State) : Prop :=\n  "
        << render(relation.clause, names) << " = true\n";
    emit_rank_proof(out, relation.progress, space, names, i);
  }
  out << "\ndef family : Affluence.Family State " << count << " :=\n";
  if(count == 0)
    out << "  fun i => Fin.elim0 i\n";
  else
  {
    out << "  fun i => ";
    for(std::size_t i = 0; i + 1 < count; ++i)
      out << "if i.val = " << i << " then clause" << i << " else ";
    out << "clause" << count - 1 << '\n';
  }

  out << "\ntheorem coverage : Affluence.Covers family step := by\n"
      << "  intro x y h\n"
      << "  simp [Affluence.union, Fin.exists_fin_succ, family]\n"
      << "  unfold step at h\n";
  for(std::size_t i = 0; i < count; ++i)
    out << "  unfold clause" << i << "\n";
  // Avoid bit-blasting a multiplication by a dense constant.
  if(!neg_two_widths.empty())
  {
    for(const auto w : neg_two_widths)
      out << "  have negTwo" << w << " : " << integer2string(power(2, w) - 2)
          << "#" << w << " = -(2#" << w << ") := by decide\n";
    out << "  simp only [";
    for(const auto w : neg_two_widths)
      out << "negTwo" << w << ", ";
    out << "BitVec.neg_mul, BitVec.mul_neg, BitVec.two_mul, BitVec.mul_two] at *\n";
  }
  out << "  bv_decide\n";

  out << "\ntheorem components : Affluence.DisjunctivelyWellFounded family := "
         "by\n"
      << "  unfold Affluence.DisjunctivelyWellFounded\n"
      << "  simp [Fin.forall_fin_succ, family";
  for(std::size_t i = 0; i < count; ++i)
    out << ", wf" << i;
  out << "]\n";

  out << "\ntheorem ordered : Affluence.IsAffluent family := by\n"
      << "  unfold Affluence.IsAffluent\n"
      << "  simp [Fin.forall_fin_succ, Fin.exists_fin_succ, Affluence.union, "
         "family]\n";
  if(count > 1)
  {
    out << "  repeat' apply And.intro\n"
        << "  all_goals intro x y z hj hi\n"
        << "  all_goals unfold";
    for(std::size_t i = 0; i < count; ++i)
      out << " clause" << i;
    out << " at *\n  all_goals bv_decide\n";
  }
  out << "\ntheorem terminates : Affluence.Terminates step :=\n"
      << "  Affluence.terminates_of_affluent_cover coverage components "
         "ordered\n\n"
      << "end Loop" << index << "\n\n";
}
} // namespace

std::string lean_certificate(
  const std::vector<single_loop_modelt> &loops,
  const std::vector<affluence_certificatet> &proofs)
{
  std::ostringstream out;
  out << "-- Generated from the checker model, including its inferred facts.\n"
      << "-- C-to-model correspondence is outside this certificate.\n"
      << "import Affluence\nimport Std.Tactic.BVDecide\n\n"
      << "set_option linter.unusedVariables false\n"
      << "set_option linter.unusedSimpArgs false\n\n"
      << "namespace AffluentCertificate\n";
  for(std::size_t i = 0; i < loops.size(); ++i)
    emit_loop(out, loops[i], proofs.at(i), i);
  out << "end AffluentCertificate\n";
  return out.str();
}
