import KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarLaplacianHasItsActualProductSplit
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndSpatialTangent
import Pro002Resume.OriginalEndSmoothMap
import Pro002Resume.OriginalEndGeometryRegions

noncomputable section
open Set Function Bundle Manifold Filter
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndGeometryRegions
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open private bframe spatialLift SpatialConnectionData actual_end_spatial_geometry
  SpatialConnectionData.fields SpatialConnectionData.coefficients
  SpatialConnectionData.smooth SpatialConnectionData.liftGerm
  SpatialConnectionData.connection SpatialConnectionData.symmetric
  SpatialConnectionData.metricCompatibility
  cone_divergence_from_actual_spatial_connection from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarLaplacianHasItsActualProductSplit

namespace Pro002Resume.OriginalEndSpatialNativeConnection
universe u
variable {K : Representative} {disk : ImmersedDisk K}

/-- The parent's actual spatial lift is the literal original endVector;
the inherited boundary-complement inclusion has derivative identity. -/
theorem original_spatial_lift_is_the_actual_endVector
    (G : Completion.Geometry disk) (side : Bool)
    (tm : ↥Completion.PositiveTime)
    (b : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side))
    (hb : ASDGeometry.openEndMap (K := K) (d := disk) side (b.val,tm) ∉
      Set.range (Completion.surfaceMap disk))
    (w : TangentSpace (𝓡 3) b) :
    spatialLift G side tm b hb w =
      ASDGeometry.endVector G side (b.val,tm) hb (w,0) := by
  change ASDGeometry.endVector G side (b.val,tm) hb
    ((mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
        (ASDGeometry.endKnot (K := K) side) → ImmersedCobordism.UnitS3) b) w,0) = _
  rw [OriginalASDRegularSourcePRO002NativeEndSpatialTangent.same_original_boundary_inclusion_derivative_is_identity]
  rfl

/-- Original Raw product geometry supplies globally smooth native spatial
coordinate tests with their exact original endVector germs, the actual
Levi-Civita correction, and the same boundary metric compatibility. The
end regions are supplied internally by the original geometry. -/
theorem same_original_two_ends_supply_their_actual_spatial_connection_tests
    {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (side : Bool) (z₀ : Circle) (tm : ↥Completion.PositiveTime) (ht : 1 < tm.val)
    (y : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let P := ASDGeometry.Complement S.completion
    letI : IsManifold (𝓡 4) ∞ P := ASDGeometry.complementManifold S.completion
    let Kb := ASDGeometry.endKnot (K := K) side
    let B := KnotHolonomy.Family.KnotComplement.Complement Kb
    let q := actualEndSlice S.completion side tm
    ∃ (X : Fin 3 → CovariantSobolev.VectorField (n := 4) (M := P))
        (Γ : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ),
        (∀ j, ContMDiff (𝓡 4) (𝓡 4).tangent ∞
          (fun p => (⟨p,X j p⟩ : TangentBundle (𝓡 4) P))) ∧
        (∀ᶠ b in 𝓝 y, ∀ j : Fin 3,
          X j (q b) = ASDGeometry.endVector S.completion side (b.val,tm)
            (actual_boundary_cylinder_is_off_surface S.completion side (b,tm))
            (bframe Kb z₀ b j,0)) ∧
        (∀ i j, CovariantSobolev.leviCivitaFormula S.metricData.metric
          (X j) (X i) (q y) = ∑ k, Γ i j k • X k (q y)) ∧
        (∀ i j k, Γ i j k = Γ j i k) ∧
        (∀ i : Fin 3,
          Matrix.of ((mvfderiv (𝓡 3)
            (SphereIntegration.patchedConeCoordinateGram Kb (ν : ℝ) z₀) y)
            (bframe Kb z₀ y i)) =
            Γ i * SphereIntegration.patchedConeCoordinateGram Kb (ν : ℝ) z₀ y +
              SphereIntegration.patchedConeCoordinateGram Kb (ν : ℝ) z₀ y *
                (Γ i).transpose) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let P := ASDGeometry.Complement S.completion
  letI : IsManifold (𝓡 4) ∞ P := ASDGeometry.complementManifold S.completion
  let Kb := ASDGeometry.endKnot (K := K) side
  let B := KnotHolonomy.Family.KnotComplement.Complement Kb
  let q := actualEndSlice S.completion side tm
  obtain ⟨region,hOpen,hMembership⟩ :=
    original_Raw_geometry_has_its_same_open_end_regions S hGeom
  let hp : ∀ b : B, ASDGeometry.openEndMap (K := K) (d := disk) side (b.val,tm) ∉
      Set.range (Completion.surfaceMap disk) :=
    fun b => actual_boundary_cylinder_is_off_surface S.completion side (b,tm)
  let C := Classical.choice (actual_end_spatial_geometry S.completion ν S.metricData hGeom.metric.2.2
    side (region side) (hOpen side) (hMembership side) z₀ tm ht hp y)
  refine ⟨SpatialConnectionData.fields C, SpatialConnectionData.coefficients C,
    SpatialConnectionData.smooth C, ?_, SpatialConnectionData.connection C,
    SpatialConnectionData.symmetric C, SpatialConnectionData.metricCompatibility C⟩
  exact (SpatialConnectionData.liftGerm C).mono (fun b hb j => (hb j).trans
    (original_spatial_lift_is_the_actual_endVector
      S.completion side tm b (hp b) (bframe Kb z₀ b j)))

end Pro002Resume.OriginalEndSpatialNativeConnection

/- Existing exact boundary-coordinate and divergence APIs for the following
rank-one Hessian-row step. These prints add no new assumptions. -/
#print bframe
#print spatialLift
#check cone_divergence_from_actual_spatial_connection
