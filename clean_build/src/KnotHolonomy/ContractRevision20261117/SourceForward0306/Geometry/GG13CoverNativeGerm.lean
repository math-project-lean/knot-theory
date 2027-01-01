import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNativeFirstOrder
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNativeDomain
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNative
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverFirstOrder
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

theorem actual_cover_gradient_germ (hS : S.GeometryConditions) (p : Completion.Surface d)
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (X : Fin 4 → ASDConfiguration.VectorField (G := S.completion))
    (hX : by
      letI := S.completion.ambientCharts
      letI := S.completion.ambientManifold
      exact ∀ᶠ q in 𝓝 (coverPoint nu (S.atlas.charts p).chart z), ∀ i,
        X i q = nativeFixedChartField (coverPoint nu (S.atlas.charts p).chart z) i q)
    (v : Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    actualCoverDirection (actualReferenceCoverCoefficients S hS p)
      (localLift S.bundle (S.atlas.charts p) T) v =ᶠ[𝓝 z.val]
      fun x => ∑ i : Fin 4,
        gradientCoefficient (coverCoordinates S p (coverPoint nu (S.atlas.charts p).chart z)) v i x •
        localLift S.bundle (S.atlas.charts p) (fun q => S.nativeAdjoint.val T q (X i q)) x := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let q := coverPoint nu (S.atlas.charts p).chart z
  have ht : Tendsto (coverBaseExtension S p q) (𝓝 z.val) (𝓝 q) := by
    have hc := (coverBaseExtension_smoothAt S p q z).continuousAt
    change Tendsto (coverBaseExtension S p q) (𝓝 z.val) (𝓝 (coverBaseExtension S p q z.val)) at hc
    rw [coverBaseExtension_apply S p q z] at hc
    exact hc
  have hg := ht hX
  have hd := (coverCoordinateDomain_open S p q).mem_nhds (coverCoordinateDomain_center S p z)
  filter_upwards [hg,hd] with x hx hdom
  have hc : coverPoint nu (S.atlas.charts p).chart ⟨x,hdom.1⟩ ∈ (extChartAt (𝓡 4) q).source := by
    rw [← coverBaseExtension_apply S p q ⟨x,hdom.1⟩]
    exact hdom.2
  have hx' : ∀ i, X i (coverPoint nu (S.atlas.charts p).chart ⟨x,hdom.1⟩) =
      nativeFixedChartField q i (coverPoint nu (S.atlas.charts p).chart ⟨x,hdom.1⟩) := by
    change ∀ i, X i (coverBaseExtension S p q x) = nativeFixedChartField q i (coverBaseExtension S p q x) at hx
    rw [coverBaseExtension_apply S p q ⟨x,hdom.1⟩] at hx
    exact hx
  exact actual_cover_coordinate_sum S hS p T hT q X ⟨x,hdom.1⟩ hc hx' v

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNative
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNative.actual_cover_gradient_germ
