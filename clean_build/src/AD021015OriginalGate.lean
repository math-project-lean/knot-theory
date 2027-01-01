import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.AD01
set_option autoImplicit false
set_option debug.skipKernelTC false
#check KnotHolonomy.ContractRevision20261117.SourceForward0306.AD01Data.actual
open Lean Lean.Elab.Command in
run_cmd do
  let env ← getEnv
  for (n,_) in env.constants.toList do
    match env.getModuleIdxFor? n with
    | some idx =>
      let m := env.header.modules[idx.toNat]!.module.toString
      if m == "TauCeti.AlgebraicTopology.Singular.Subdivision.Homotopy" ||
         m == "TauCeti.AlgebraicTopology.Singular.Subdivision.Basic" ||
         m == "TauCeti.AlgebraicTopology.Singular.Subdivision.AffineChain" then
        if !n.toString.contains "_proof_" && !n.toString.contains "_private" then
          logInfo m!"ORIGINAL_PROVIDER {m}: {n}"
    | none => pure ()
