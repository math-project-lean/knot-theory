import GP041075FixedBaseReadbackV2
open Lean in
run_cmd do
  let env ← getEnv
  for (n, _) in env.constants.toList do
    if (`KnotHolonomy.ContractRevision20261109.SourceUnknotNormalCoordinates).isPrefixOf n then
      logInfo m!"{n}"
