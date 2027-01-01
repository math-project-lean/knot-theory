import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13AdjointCartan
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

/-- D_X T smoothness is produced from the original native connection property,
not provided as an extra section-regularity premise. -/
theorem actualAdjoint_contraction_smooth
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (X : ASDConfiguration.VectorField (G := S.completion))
    (hX : ASDConfiguration.SmoothVectorField X) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    SmoothSection S.bundle S.adjoint (fun q => S.nativeAdjoint.val T q (X q)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : CovariantDerivative.ContMDiffCovariantDerivative S.nativeAdjoint.val ∞ :=
    S.nativeAdjoint.property.1
  exact KnotHolonomy.ContractRevision20261024.NativeCovariantAlongSmooth.covariantAlong_smooth
    (𝓡 4) S.nativeAdjoint.val hT hX

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13AdjointCartan
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13AdjointCartan.actualAdjoint_contraction_smooth
