import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
import Mathlib.Geometry.Manifold.VectorBundle.Hom
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13AdjointCartan
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- Actual smooth original endomorphism section acting on an original section.
No older unavailable helper and no completed Cartan flatness premise. -/
theorem actualAdjoint_action_smooth
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (s : OriginalSection S.bundle) (hs : SmoothOriginalSection S.bundle s) :
    SmoothOriginalSection S.bundle (fun q => AdjointFiber.toEnd _ (T q) (s q)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have hEnd := S.adjoint.inclusion_smooth.comp hT
  exact hEnd.clm_bundle_apply hs

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13AdjointCartan
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13AdjointCartan.actualAdjoint_action_smooth
