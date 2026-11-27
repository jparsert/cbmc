// Author: OpenAI Codex
/// \file
/// SAT verification over a symbolic pair of program states.

#include <util/arith_tools.h>

#include <solvers/flattening/bv_pointers.h>
#include <solvers/sat/satcheck.h>

#include "cegis_verifier.h"

decision_proceduret::resultt cegis_verifiert::verify_relation(
  const exprt &violation,
  const std::vector<exprt> &symbols,
  const namespacet &ns,
  message_handlert &messages,
  cext &example)
{
  satcheckt sat(messages);
  bv_pointerst bv(ns, sat, messages);
  bv.set_to_true(violation);
  const auto result = bv();
  if(result == decision_proceduret::resultt::D_SATISFIABLE)
    for(const auto &symbol : symbols)
    {
      const exprt value = bv.get(symbol);
      if(value.is_constant())
      {
        auto number = numeric_cast<mp_integer>(value);
        if(number)
          example.loop_entry_values.emplace(symbol, *number);
      }
    }
  return result;
}
