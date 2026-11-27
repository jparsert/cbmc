#include "inline_helpers.h"

#include <goto-programs/goto_inline.h>
#include <goto-programs/goto_model.h>

#include "loop_model.h"

#include <map>
#include <set>

namespace
{
/// Count expanded instructions per call site to bound code duplication.
/// The active set rejects recursion before CBMC can replace a call with a skip.
std::size_t expanded_size(
  const goto_functionst &functions,
  const irep_idt &function,
  std::set<irep_idt> &active,
  std::map<irep_idt, std::size_t> &sizes)
{
  const auto cached = sizes.find(function);
  if(cached != sizes.end())
    return cached->second;
  if(!active.insert(function).second)
    throw affluence_inconclusivet("recursive call: " + id2string(function));
  const auto found = functions.function_map.find(function);
  if(found == functions.function_map.end() || !found->second.body_available())
    throw affluence_inconclusivet(
      "function body unavailable: " + id2string(function));

  const auto &body = found->second.body.instructions;
  std::size_t size = body.size();
  for(const auto &instruction : body)
    if(instruction.is_function_call())
    {
      const auto &target = instruction.call_function();
      if(target.id() != ID_symbol)
        throw affluence_inconclusivet("indirect function call");
      if(active.size() >= 32 || size > 4096)
        throw affluence_inconclusivet("helper inlining budget exceeded");
      size += expanded_size(
        functions, to_symbol_expr(target).identifier(), active, sizes);
      // Reserve space for the parameter assignments and lifetimes.
      size += 3 * instruction.call_arguments().size();
      if(size > 4096)
        throw affluence_inconclusivet("helper inlining budget exceeded");
    }
  active.erase(function);
  sizes.emplace(function, size);
  return size;
}
} // namespace

void inline_affluence_helpers(
  goto_modelt &model,
  const irep_idt &function,
  message_handlert &messages)
{
  std::set<irep_idt> active;
  std::map<irep_idt, std::size_t> sizes;
  expanded_size(model.goto_functions, function, active, sizes);
  if(sizes.size() > 1)
    goto_function_inline(model, function, messages);
}
