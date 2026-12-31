import KnotHolonomy.ProofExecution20261021.Task0304PhysicalSeifertBoundaryChart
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

namespace KnotHolonomy.ProofExecution20261021.Task0304PhysicalSeifertCollarEndpointVelocity

open KnotHolonomy.Geometry
open SurfaceGenus SurfaceLocalGeometry SurfaceRelativeMorse SurfaceBoundaryAtlas
open SurfaceOuterCollarField SurfaceOuterCollar SurfaceNativeDiskRecognition
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open Task0304PhysicalCompactSeifertBundle Task0304PhysicalSeifertBoundaryChart

private theorem image_integral_curve_hasDerivWithinAt_of_mdifferentiableAt
    {M : Type u} [TopologicalSpace M] [ChartedSpace HalfPlane M]
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ContinuousSMul ℝ E]
    (F : M → E) (W : (p : M) → TangentSpace boundaryModel p)
    (gamma : ℝ → M) (I : Set ℝ)
    (hgamma : IsMIntegralCurveOn gamma W I)
    {t : ℝ} (ht : t ∈ I)
    (hD : MDifferentiableAt boundaryModel 𝓘(ℝ, E) F (gamma t)) :
    HasDerivWithinAt (fun r => F (gamma r))
      (mvfderiv boundaryModel F (gamma t) (W (gamma t))) I t := by
  have hcM := HasMFDerivAt.comp_hasMFDerivWithinAt t
    (MDifferentiableAt.hasMFDerivAt hD) (hgamma t ht)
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

theorem physical_seifert_original_collar_endpoint_velocity
    (m : ℕ) (hm : 0 < m) (z : Circle) :
  letI := positiveChartedSpace m hm
  letI := positive_isManifold m hm
  let SF := physicalPositiveSurface m hm
  let FF := physicalPositiveSeifertSurface m hm
  let f := initialRelativeFunction (S := SF.core.carrier)
  let bc := core_boundary_conditions SF.core
  let p := SF.boundary.map z
  let q : ↥(boundaryModel.boundary SF.core.carrier) :=
    ⟨p, by rw [← SF.boundary.wholeBoundary]; exact ⟨z, rfl⟩⟩
  HasDerivWithinAt
    (fun t : ℝ =>
      (FF.embedding (curve f bc (q, t)) : KnotHolonomy.Dots.SharedGeometry.E4))
    (mvfderiv boundaryModel
      (fun y : SF.core.carrier => (FF.embedding y : KnotHolonomy.Dots.SharedGeometry.E4))
      p (normalizedInwardField f bc p))
    (Icc 0 (collarWidth f bc)) 0 := by
  let _ := positiveChartedSpace m hm
  let _ := positive_isManifold m hm
  let _ : CompactSpace (PositiveCarrier m hm) := positiveCarrier_compactSpace m hm
  have hmap :
      (fun y : PositiveCarrier m hm =>
        ((physicalPositiveSeifertSurface m hm).embedding y :
          KnotHolonomy.Dots.SharedGeometry.E4)) =
      (fun y : PositiveCarrier m hm => OrientedSphereChart.ambientMap y.val) :=
    physical_seifert_ambient_map m hm
  have hFall : ∀ x : PositiveCarrier m hm,
      MDifferentiableAt boundaryModel 𝓘(ℝ, KnotHolonomy.Dots.SharedGeometry.E4)
        (fun y : PositiveCarrier m hm =>
          ((physicalPositiveSeifertSurface m hm).embedding y :
            KnotHolonomy.Dots.SharedGeometry.E4)) x := by
    rw [hmap]
    intro x
    have hJ : MDifferentiableAt boundaryModel 𝓘(ℝ, Space)
        (Subtype.val : PositiveCarrier m hm → Space) x :=
      (positiveInclusion_contMDiff m hm).mdifferentiableAt (by simp)
    exact (OrientedSphereChart.hasFDerivAt_ambientMap x.val).differentiableAt.comp_mdifferentiableAt hJ
  let SF := physicalPositiveSurface m hm
  let FF := physicalPositiveSeifertSurface m hm
  let f := initialRelativeFunction (S := SF.core.carrier)
  let bc := core_boundary_conditions SF.core
  let p := SF.boundary.map z
  let q : ↥(boundaryModel.boundary SF.core.carrier) :=
    ⟨p, by rw [← SF.boundary.wholeBoundary]; exact ⟨z, rfl⟩⟩
  have hFallOriginal : ∀ x : SF.core.carrier,
      MDifferentiableAt boundaryModel 𝓘(ℝ, KnotHolonomy.Dots.SharedGeometry.E4)
        (fun y : SF.core.carrier =>
          (FF.embedding y : KnotHolonomy.Dots.SharedGeometry.E4)) x := by
    change ∀ x : PositiveCarrier m hm,
      MDifferentiableAt boundaryModel 𝓘(ℝ, KnotHolonomy.Dots.SharedGeometry.E4)
        (fun y : PositiveCarrier m hm =>
          ((physicalPositiveSeifertSurface m hm).embedding y :
            KnotHolonomy.Dots.SharedGeometry.E4)) x
    exact hFall
  have hwidth : 0 < collarWidth f bc := (collarWidth_spec f bc).1
  have htime : 0 < uniformTime f bc := uniformTime_pos f bc
  have hsub : Icc (0 : ℝ) (collarWidth f bc) ⊆ Icc 0 (2 * uniformTime f bc) := by
    intro t ht
    refine ⟨ht.1, ?_⟩
    have hwidthTime := (collarWidth_spec f bc).2.1
    linarith [ht.2]
  have hgamma := (curve_isMIntegralCurveOn f bc q).mono hsub
  have ht0 : (0 : ℝ) ∈ Icc 0 (collarWidth f bc) := ⟨le_rfl, hwidth.le⟩
  have hvelocity := image_integral_curve_hasDerivWithinAt_of_mdifferentiableAt
    (fun y : SF.core.carrier => (FF.embedding y : KnotHolonomy.Dots.SharedGeometry.E4))
    (normalizedInwardField f bc) (fun t => curve f bc (q, t))
    (Icc 0 (collarWidth f bc)) hgamma ht0
    (hFallOriginal (curve f bc (q, 0)))
  have hz : curve f bc (q, 0) = p :=
    KnotHolonomy.Geometry.SurfaceOuterCollar.curve_zero f bc q
  rw [hz] at hvelocity
  exact hvelocity

end KnotHolonomy.ProofExecution20261021.Task0304PhysicalSeifertCollarEndpointVelocity
