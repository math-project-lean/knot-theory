import P044NativeSurface

/-! The actual lower colour-root character in every original surface
tangent pair. Fixedness is derived from the genuine full two-slot deck
law and true tangential derivatives, without a primitive-isotropy or
distinct-eigenvalue assumption. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044NativeSurface
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCliffordTrace SourceIdentityHeatCurvature SourceActualDeckCharacter SourceActualDeckCurvature
open KnotHolonomy.ContractRevision20261020 NativeCoverCoefficientCurvature NativeAxisCurvatureUniqueness
open KnotHolonomy.ContractRevision20261029.ActualTangentialNormalCover
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P044Recovery Geometry.GG17 Geometry.GG33Original
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
local notation "V2" => EuclideanSpace ℝ (Fin 2)

def surfaceCoefficient (s p : Completion.Surface d.disk) (v : Fin 2 → V2) : AdjointModel :=
  coverTensor S hS s (surfaceCoordinate x d n S s p)
    (fun j => surfaceCoordinateDerivative x d n S s p (v j))

theorem surfaceCoordinateDerivative_tangent (s p : Completion.Surface d.disk)
    (hp : Completion.surfaceMap d.disk p ∈ (S.atlas.charts s).chart.chart.target)
    (v : V2) : normalProjection (surfaceCoordinateDerivative x d n S s p v) = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  exact surface_normal_coordinates_tangent S.completion (S.atlas.charts s).chart p hp v

/-- Every integer original isotropy element fixes the actual curvature
of every pair of genuine surface tangent vectors. -/
theorem surfaceCoefficient_fixed (s p : Completion.Surface d.disk)
    (hp : Completion.surfaceMap d.disk p ∈ (S.atlas.charts s).chart.chart.target)
    (v : Fin 2 → V2) (k : ℤ) :
    (S.atlas.charts s).isotropy k (surfaceCoefficient x d n S hS s p v) =
      surfaceCoefficient x d n S hS s p v := by
  let z := surfaceCoordinate x d n S s p
  have hz : z ∈ uniformizingSource S.completion n (S.atlas.charts s).chart :=
    actualSurfaceCoordinates_mem_uniformizingSource S.completion n (S.atlas.charts s).chart p hp
  have h := axis_covariance S hS s k z hz (surfaceCoordinate_axis x d n S s p hp)
    (surfaceCoordinateDerivative x d n S s p (v 0))
    (surfaceCoordinateDerivative x d n S s p (v 1))
  rw [deckCoordinateCLM_apply, deckCoordinateCLM_apply,
    deck_axis_fixed n k _ (surfaceCoordinateDerivative_tangent x d n S s p hp (v 0)),
    deck_axis_fixed n k _ (surfaceCoordinateDerivative_tangent x d n S s p hp (v 1))] at h
  simpa only [surfaceCoefficient, coverTensor, Geometry.GG32Original.retainedBilinear,
    recoveredCoverTensor, uncurryModelTwo_apply] using h

theorem surfaceCoefficient_scalar (s p : Completion.Surface d.disk)
    (hp : Completion.surfaceMap d.disk p ∈ (S.atlas.charts s).chart.chart.target)
    (v : Fin 2 → V2) :
    modelMatrix (surfaceCoefficient x d n S hS s p v) 0 0 =
      nativeOriginalSurfaceCurvature x d n S hS p v :=
  all_chart_readback x d n S hS s p hp v

/-- The global original surface scalar is exactly half the colour-root
curvature in the original lower-root convention. -/
theorem surface_root_similarity (s p : Completion.Surface d.disk)
    (hp : Completion.surfaceMap d.disk p ∈ (S.atlas.charts s).chart.chart.target)
    (v : Fin 2 → V2) :
    complexRootFrame * adjointComplex (surfaceCoefficient x d n S hS s p v) * complexRootInverse =
      rootScaledCurvature (-(nativeOriginalSurfaceCurvature x d n S hS p v)) := by
  rw [← surfaceCoefficient_scalar x d n S hS s p hp v]
  exact actual_axis_curvature_similarity S.bundle (S.atlas.charts s)
    x.omega.property.1 x.omega.property.2 _
    (surfaceCoefficient_fixed x d n S hS s p hp v 1)

/-- The original unnormalized virtual character of the SAME actual
surface curvature, for every integer deck element. -/
theorem surface_root_character (s p : Completion.Surface d.disk)
    (hp : Completion.surfaceMap d.disk p ∈ (S.atlas.charts s).chart.chart.target)
    (v : Fin 2 → V2) (k : ℤ) :
    Matrix.trace (nativeIsotropyComplex S.bundle (S.atlas.charts s) k *
      adjointComplex (surfaceCoefficient x d n S hS s p v)) =
        virtualCurvatureCharacter (2 * (S.atlas.charts s).ell) (SourceActualDeckCharacter.angle n k)
          (-(nativeOriginalSurfaceCurvature x d n S hS p v)) := by
  rw [← surfaceCoefficient_scalar x d n S hS s p hp v]
  exact actual_axis_curvature_character S.bundle (S.atlas.charts s)
    x.omega.property.1 x.omega.property.2 k _
    (surfaceCoefficient_fixed x d n S hS s p hp v 1)

theorem surface_normalized_character (s p : Completion.Surface d.disk)
    (hp : Completion.surfaceMap d.disk p ∈ (S.atlas.charts s).chart.chart.target)
    (v : Fin 2 → V2) (k : ℤ) :
    (Complex.I / (2 * (Real.pi : ℂ))) *
      Matrix.trace (nativeIsotropyComplex S.bundle (S.atlas.charts s) k *
        adjointComplex (surfaceCoefficient x d n S hS s p v)) =
      4 * Complex.I * (Real.sin ((2 * (S.atlas.charts s).ell : ℕ) * SourceActualDeckCharacter.angle n k) : ℂ) *
        P044ColourAlgebra.cFormScalar (-(nativeOriginalSurfaceCurvature x d n S hS p v)) := by
  rw [surface_root_character x d n S hS s p hp v k]
  exact P044ColourAlgebra.normalized_virtual_curvature_character _ _ _

#print axioms surface_root_similarity
#print axioms surface_normalized_character
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044NativeSurface
