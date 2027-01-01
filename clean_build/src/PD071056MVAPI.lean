import PD071056SupportExcisionV2
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05ActualSupportShortExact
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05SupportMayerVietorisTransport
#check KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05.actualSmallSupportRow_shortExact
#check KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05.actualAmbientSupportHomologyIso_hom
#print SeparatedNhds
open Lean Lean.Elab.Command in
run_cmd do
  let env ← getEnv
  for (n,_) in env.constants.toList do
    let s := n.toString
    if (s.splitOn "δ").length > 1 && (s.splitOn "natur").length > 1 && (s.splitOn "_proof_").length == 1 then
      logInfo m!"CONNECTING_API {n}: {(← Lean.getConstInfo n).type}"
open Lean Lean.Elab.Command in
run_cmd do
  let env ← getEnv
  for (n,_) in env.constants.toList do
    let s := n.toString
    if (s.splitOn "mapHomologicalComplex").length > 1 && ((s.splitOn "Exact").length > 1 || (s.splitOn "exact").length > 1 || (s.splitOn "Homology").length > 1 || (s.splitOn "Limit").length > 1) && (s.splitOn "_proof_").length == 1 then
      logInfo m!"DUAL_COMPLEX_API {n}: {(← Lean.getConstInfo n).type}"
