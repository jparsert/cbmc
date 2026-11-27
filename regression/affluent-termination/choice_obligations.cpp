// Compare extracted paths with independently specified branch updates.
#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/cmdline.h>
#include <util/config.h>
#include <util/message.h>
#include <util/namespace.h>
#include <util/options.h>
#include <util/symbol_table.h>

#include <goto-programs/initialize_goto_model.h>

#include <affluent-termination/affluence.h>
#include <ansi-c/ansi_c_language.h>
#include <ansi-c/goto-conversion/goto_check_c.h>
#include <langapi/mode.h>

#include <iostream>

struct statet
{
  unsigned x, y;
};

struct choice_caset
{
  const char *name;
  // An empty witness designates the terminating reference program.
  std::vector<statet> cycle;
};

static bool check(
  const std::string &directory,
  const choice_caset &test,
  message_handlert &log)
{
  const auto file = directory + "/" + test.name + ".c";
  const bool original = test.cycle.empty();
  optionst options;
  options.set_option("function", "run");
  auto model = initialize_goto_model({file}, log, options);
  options.set_option("signed-overflow-check", true);
  goto_check_c(options, model, log);
  model.goto_functions.update();
  const namespacet ns(model.symbol_table);
  const affluence_obligationst solver(ns, log);
  const auto loop = extract_affluence_loops(model, "run", solver).at(0);
  const loop_relation_spacet space(loop.variables);
  const auto x = ns.lookup("run::x").symbol_expr();
  const auto y = ns.lookup("run::y").symbol_expr();
  exprt::operandst paths;
  for(const auto &path : loop.paths)
    paths.push_back(space.exact_step(path));
  const exprt actual = disjunction(paths);
  const auto zero = from_integer(0, x.type()), one = from_integer(1, x.type());
  const auto two = from_integer(2, x.type());
  const auto xp = space.post_value(x), yp = space.post_value(y);
  if(original)
  {
    const and_exprt a(equal_exprt(xp, minus_exprt(x, one)), equal_exprt(yp, x));
    const if_exprt sub2(less_than_exprt(y, two), zero, minus_exprt(y, two));
    const and_exprt b(
      equal_exprt(xp, sub2), equal_exprt(yp, plus_exprt(x, one)));
    const and_exprt expected(
      notequal_exprt(x, zero), notequal_exprt(y, zero), or_exprt(a, b));
    // Full-domain equivalence includes (3,4), y=1 and UINT_MAX wraparound.
    if(
      loop.variables.size() != 2 ||
      !solver.unsatisfiable(notequal_exprt(actual, expected)))
      return false;
  }
  // Check every witness edge, including the one returning to the start.
  for(std::size_t i = 0; i < test.cycle.size(); ++i)
  {
    const auto &from = test.cycle[i];
    const auto &to = test.cycle[(i + 1) % test.cycle.size()];
    const exprt edge = conjunction(
      {actual,
       equal_exprt(x, from_integer(from.x, x.type())),
       equal_exprt(y, from_integer(from.y, y.type())),
       equal_exprt(xp, from_integer(to.x, x.type())),
       equal_exprt(yp, from_integer(to.y, y.type()))});
    if(solver.unsatisfiable(edge))
      return false;
  }
  const if_exprt sub1(equal_exprt(y, zero), zero, minus_exprt(y, one));
  const if_exprt maximum(greater_than_exprt(x, sub1), x, sub1);
  return check_rank_pair(actual, maximum, x, space, solver, true).has_value() ==
         original;
}

// Strict generalization admits 10 -> 4 for a decrement by three while
// retaining the source guard and the equality for the untouched variable.
static bool check_generalization(message_handlert &log)
{
  const unsignedbv_typet type(32);
  const symbol_exprt x("x", type), y("y", type);
  const auto number = [&](int n) { return from_integer(n, type); };
  const loop_relation_spacet space({x, y});
  const auto xp = space.post_value(x), yp = space.post_value(y);
  iteration_patht path;
  path.guard = greater_than_or_equal_exprt(x, number(3));
  path.updates.set(x, minus_exprt(x, number(3)));
  const auto exact = space.exact_step(path);
  const auto widened = space.widened_step(path, {0, false});
  const auto generalized = space.generalized_step(path, {0, false});
  const auto shortcut =
    and_exprt(equal_exprt(x, number(10)), equal_exprt(xp, number(4)));
  const symbol_tablet symbols;
  const namespacet ns(symbols);
  const affluence_obligationst solver(ns, log);
  return solver.unsatisfiable(and_exprt(exact, not_exprt(generalized))) &&
         solver.unsatisfiable(and_exprt(widened, shortcut)) &&
         !solver.unsatisfiable(and_exprt(generalized, shortcut)) &&
         solver.unsatisfiable(and_exprt(
           generalized,
           or_exprt(
             not_exprt(path.guard),
             notequal_exprt(y, yp),
             not_exprt(less_than_exprt(xp, x)))));
}

int main(int argc, const char **argv)
{
  if(argc != 2)
    return 1;
  cmdlinet cmd;
  const char *args[] = {"choice-obligations", "--function", "run", nullptr};
  if(cmd.parse(3, args, "(function):"))
    return 1;
  if(config.set(cmd))
    return 1;
  register_language(new_ansi_c_language);
  stream_message_handlert log(std::cerr);
  if(!check_generalization(log))
  {
    std::cerr << "unexpected generalized path relation\n";
    return 1;
  }
  const std::vector<choice_caset> cases = {
    {"oostrom_choice", {}},
    {"choice-self", {{1, 1}}},
    {"choice-pair", {{3, 5}, {4, 4}}},
    {"choice-mixed", {{3, 4}, {2, 3}}}};
  for(const auto &test : cases)
    if(!check(argv[1], test, log))
    {
      std::cerr << "failed relation, cycle or supplied rank check for "
                << test.name << '\n';
      return 1;
    }
  return 0;
}
