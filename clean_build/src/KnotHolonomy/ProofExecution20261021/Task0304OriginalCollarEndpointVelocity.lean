import KnotHolonomy.Geometry.SurfaceNativeDiskRecognition
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

universe u w
namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalCollarEndpointVelocity
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Geometry.SurfaceGenus
open KnotHolonomy.Geometry.SurfaceLocalGeometry
open KnotHolonomy.Geometry.SurfaceRelativeMorse
open KnotHolonomy.Geometry.SurfaceBoundaryAtlas
open KnotHolonomy.Geometry.SurfaceOuterCollarField
open KnotHolonomy.Geometry.SurfaceOuterCollar
open KnotHolonomy.Geometry.SurfaceNativeDiskRecognition

private theorem image_integral_curve_hasDerivWithinAt
    {M : Type u} [TopologicalSpace M] [ChartedSpace HalfPlane M]
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ContinuousSMul ℝ E]
    (F : M → E) (hF : ContMDiff boundaryModel 𝓘(ℝ, E) ∞ F)
    (W : (p : M) → TangentSpace boundaryModel p)
    (gamma : ℝ → M) (I : Set ℝ) (hgamma : IsMIntegralCurveOn gamma W I)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun r => F (gamma r))
      (mvfderiv boundaryModel F (gamma t) (W (gamma t))) I t := by
  have hd : MDifferentiableAt boundaryModel 𝓘(ℝ, E) F (gamma t) :=
    ContMDiffAt.mdifferentiableAt
      (I := boundaryModel) (I' := 𝓘(ℝ, E)) (hF (gamma t))
      (by norm_num : (∞ : ℕ∞ω) ≠ 0)
  have hcM := HasMFDerivAt.comp_hasMFDerivWithinAt t
    (MDifferentiableAt.hasMFDerivAt hd) (hgamma t ht)
  have hcF : HasFDerivWithinAt (fun r => F (gamma r))
      ((mvfderiv boundaryModel F (gamma t)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (W (gamma t)))) I t :=
    HasMFDerivWithinAt.hasFDerivWithinAt hcM
  have hc : HasDerivWithinAt (fun r => F (gamma r))
      (((mvfderiv boundaryModel F (gamma t)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (W (gamma t)))) 1) I t :=
    HasFDerivWithinAt.hasDerivWithinAt hcF
  convert! hc using 1
  change mvfderiv boundaryModel F (gamma t) (W (gamma t)) =
    mvfderiv boundaryModel F (gamma t) ((1 : ℝ) • W (gamma t))
  rw [one_smul]

theorem proper_slice_original_collar_endpoint_velocity
    (S : CompactOrientedSurface.{u}) (K : Representative)
    (v : ProperSliceSurface S K) (z : Circle) :
  let f := initialRelativeFunction (S := S.core.carrier)
  let bc := core_boundary_conditions S.core
  let p := S.boundary.map z
  let q : ↥(boundaryModel.boundary S.core.carrier) :=
    ⟨p, by rw [← S.boundary.wholeBoundary]; exact ⟨z, rfl⟩⟩
  HasDerivWithinAt
    (fun t : ℝ => v.embedding (curve f bc (q, t)))
    (mvfderiv boundaryModel v.embedding p (normalizedInwardField f bc p))
    (Icc 0 (collarWidth f bc)) 0 := by
  let f := initialRelativeFunction (S := S.core.carrier)
  let bc := core_boundary_conditions S.core
  let p := S.boundary.map z
  let q : ↥(boundaryModel.boundary S.core.carrier) :=
    ⟨p, by rw [← S.boundary.wholeBoundary]; exact ⟨z, rfl⟩⟩
  have hwidth : 0 < collarWidth f bc := (collarWidth_spec f bc).1
  have htime : 0 < uniformTime f bc := uniformTime_pos f bc
  have hsub : Icc (0 : ℝ) (collarWidth f bc) ⊆ Icc 0 (2 * uniformTime f bc) := by
    intro t ht
    refine ⟨ht.1, ?_⟩
    have hwidthTime := (collarWidth_spec f bc).2.1
    linarith [ht.2]
  have hgamma := (curve_isMIntegralCurveOn f bc q).mono hsub
  have ht0 : (0 : ℝ) ∈ Icc 0 (collarWidth f bc) := ⟨le_rfl, hwidth.le⟩
  have hvelocity := image_integral_curve_hasDerivWithinAt
    v.embedding v.embedding.contMDiff (normalizedInwardField f bc)
    (fun t => curve f bc (q, t)) (Icc 0 (collarWidth f bc)) hgamma ht0
  have hz : curve f bc (q, 0) = p :=
    KnotHolonomy.Geometry.SurfaceOuterCollar.curve_zero f bc q
  rw [hz] at hvelocity
  exact hvelocity

end KnotHolonomy.ProofExecution20261021.Task0304OriginalCollarEndpointVelocity
