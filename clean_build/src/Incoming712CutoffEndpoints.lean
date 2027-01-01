import Incoming712RawPhysicalPerturbation
noncomputable section
set_option autoImplicit false
open Set Function
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
theorem rawPieceCutoff_endpoints (c : ℝ→AxisNormalBox) :
    rawPieceCutoff c 0=c 0 ∧ rawPieceCutoff c 1=c 1 := by
  simp only [rawPieceCutoff,Function.comp_apply,Real.smoothTransition.zero,Real.smoothTransition.one,and_self]
theorem rawPieceCutoff_joined (c d : ℝ→AxisNormalBox) (h : c 1=d 0) :
    rawPieceCutoff c 1=rawPieceCutoff d 0 := by
  rw [(rawPieceCutoff_endpoints c).2,(rawPieceCutoff_endpoints d).1,h]
#print axioms rawPieceCutoff_endpoints
#print axioms rawPieceCutoff_joined
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
