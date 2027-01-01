import GP041076FrameInventory
open Lean in
run_cmd do
  let env ← getEnv
  for (n, _) in env.constants.toList do
    if (`KnotHolonomy.Family.KnotNormalTwoFrame).isPrefixOf n ||
        (`KnotHolonomy.Family.KnotNormalFrame).isPrefixOf n then
      if !n.isInternal then logInfo m!"{n}"
