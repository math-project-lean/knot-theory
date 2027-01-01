import DG041024SupportPacket
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG04Reentry1025
open DG01 DG01.RationalCap PD03Reentry1024 DG04Reentry1024
/-- Same original PD02 and actual public PD03 on one ambient input. -/
theorem original_joint (Y : TopCat.{0}) (K L : Set Y)
    (hK : IsClosed K) (hL : IsClosed L) (p q : ℕ) :
    SupportPacket Y K L hK hL p q :=
  actual_support_packet Y K L hK hL p q
#print axioms original_joint
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG04Reentry1025
open Lean Lean.Elab.Command in
run_cmd do
  let env ← getEnv
  for (n,_) in env.constants.toList do
    if n.toString.endsWith ".OriginalSigma" || n.toString.endsWith ".ActualAuxiliaryDouble" then
      logInfo m!"ACTUAL_CARRIER {n}: {(← Lean.getConstInfo n).type}"
