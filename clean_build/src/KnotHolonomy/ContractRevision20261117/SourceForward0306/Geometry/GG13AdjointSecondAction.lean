import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13AdjointDerivatives
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13AdjointCartan
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

theorem actualOriginal_contraction_smooth
    (s : OriginalSection S.bundle) (hs : SmoothOriginalSection S.bundle s)
    (X : ASDConfiguration.VectorField (G := S.completion))
    (hX : ASDConfiguration.SmoothVectorField X) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    SmoothOriginalSection S.bundle (fun q => S.reference.val.val s q (X q)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := NativeCurvatureUniqueness.originalSmoothBundle S.bundle
  letI : CovariantDerivative.ContMDiffCovariantDerivative S.reference.val.val ∞ :=
    S.reference.val.property
  exact KnotHolonomy.ContractRevision20261024.NativeCovariantAlongSmooth.covariantAlong_smooth
    (𝓡 4) S.reference.val.val hs hX

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13AdjointCartan
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13AdjointCartan.actualOriginal_contraction_smooth
