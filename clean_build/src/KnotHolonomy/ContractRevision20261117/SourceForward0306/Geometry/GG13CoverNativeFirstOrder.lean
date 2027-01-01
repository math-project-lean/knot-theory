import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNativeCoordinates
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNativeExpansion
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNativeGradient
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverLiftSmooth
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

theorem actual_cover_coordinate_sum (hS : S.GeometryConditions) (p : Completion.Surface d)
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (q : ASDGeometry.Complement S.completion)
    (X : Fin 4 → ASDConfiguration.VectorField (G := S.completion))
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (hz : by
      letI := S.completion.ambientCharts
      letI := S.completion.ambientManifold
      exact coverPoint nu (S.atlas.charts p).chart z ∈ (extChartAt (𝓡 4) q).source)
    (hX : ∀ i, X i (coverPoint nu (S.atlas.charts p).chart z) =
      nativeFixedChartField q i (coverPoint nu (S.atlas.charts p).chart z))
    (v : Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    actualCoverDirection (actualReferenceCoverCoefficients S hS p)
      (localLift S.bundle (S.atlas.charts p) T) v z.val =
      ∑ i : Fin 4, gradientCoefficient (coverCoordinates S p q) v i z.val •
        localLift S.bundle (S.atlas.charts p)
          (fun r => S.nativeAdjoint.val T r (X i r)) z.val := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have he := fixedChart_tangent_expansion S q (coverPoint nu (S.atlas.charts p).chart z) hz
    (coverTangent nu (S.atlas.charts p).chart z v)
  have hv : coverTangent nu (S.atlas.charts p).chart z v =
      ∑ i : Fin 4, gradientCoefficient (coverCoordinates S p q) v i z.val •
        X i (coverPoint nu (S.atlas.charts p).chart z) := by
    simpa only [gradientCoefficient,coverCoordinates_fderiv S p q z hz v,hX] using he
  rw [actualCoverDirection_native S hS p T hT z v]
  simp only [actualPulledNativeDirection,dif_pos z.property]
  rw [hv,map_sum]
  simp only [map_smul,map_sum,localLift,dif_pos z.property]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNative
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNative.actual_cover_coordinate_sum
