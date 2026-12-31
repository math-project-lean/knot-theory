import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisOrientationSmooth
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisConnectedBall
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
open Set Filter Function Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFullAxisOrientationSmooth
open OriginalASDRegularSourcePRO002HigherFullAxisConnectedBall
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 140000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisOrientationExtension
universe u

/-- On every actual full-axis ball, the orientation sign in the original
physical Hodge row is one constant sign. The constant provides a smooth
extension across the normal axis. Neither positivity of the adapted chart
nor a preferred-frame measurability assumption is imposed. -/
theorem same_original_full_axis_hodge_sign_has_its_constant_smooth_extension
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface disk) (center : Model 4)
    (hCenter : ASDGeometry.normalProjection center = 0)
    (radius : ℝ) (hRadius : 0 < radius)
    (hBall : Metric.ball center radius ⊆
      ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    ∃ epsilon : ℝ, (epsilon = 1 ∨ epsilon = -1) ∧ epsilon ^ 2 = 1 ∧
      ContDiff ℝ ∞ (fun _ : Model 4 => epsilon) ∧
      ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
        z.val ∈ Metric.ball center radius →
        (if 0 < ASDGeometry.orientationForm S.completion
          (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)
          (fun i : Fin 4 => ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z
            (EuclideanSpace.single i 1)) then (1 : ℝ) else -1) = epsilon := by
  classical
  let C := S.atlas.charts s
  let D := Metric.ball center radius ∩
    {z : Model 4 | ASDGeometry.normalProjection z ≠ 0}
  let rho := actualFullAxisOrientation S.completion nu C.chart
  have hPath : IsPathConnected D :=
    same_actual_normal_axis_leaves_every_centered_ball_path_connected center hCenter radius hRadius
  have hCont : ContinuousOn rho D :=
    (same_actual_full_axis_orientation_is_smooth_off_its_normal_axis S.completion nu C.chart).continuousOn.mono
      (fun z hz => ⟨hBall hz.1,hz.2⟩)
  have hNonzero (z : Model 4) (hz : z ∈ D) : rho z ≠ 0 :=
    same_actual_full_axis_orientation_ne_zero S hGeom s z ⟨hBall hz.1,hz.2⟩
  obtain ⟨z0,hz0⟩ := hPath.nonempty
  have hSign (z : Model 4) (hz : z ∈ D) : 0 < rho z ↔ 0 < rho z0 := by
    constructor
    · intro hp
      by_contra hn
      have h0 : rho z0 < 0 := lt_of_le_of_ne (le_of_not_gt hn) (hNonzero z0 hz0)
      obtain ⟨w,hw,he⟩ := hPath.isConnected.isPreconnected.intermediate_value hz0 hz hCont
        (show (0 : ℝ) ∈ Icc (rho z0) (rho z) from ⟨h0.le,hp.le⟩)
      exact hNonzero w hw he
    · intro hp
      by_contra hn
      have h0 : rho z < 0 := lt_of_le_of_ne (le_of_not_gt hn) (hNonzero z hz)
      obtain ⟨w,hw,he⟩ := hPath.isConnected.isPreconnected.intermediate_value hz hz0 hCont
        (show (0 : ℝ) ∈ Icc (rho z) (rho z0) from ⟨h0.le,hp.le⟩)
      exact hNonzero w hw he
  let epsilon : ℝ := if 0 < rho z0 then 1 else -1
  refine ⟨epsilon,?_,?_,contDiff_const,?_⟩
  · by_cases h : 0 < rho z0 <;> simp [epsilon,h]
  · by_cases h : 0 < rho z0 <;> simp [epsilon,h]
  · intro z hz
    have hNormal : ∀ y ∈ ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart,
        ASDGeometry.normalProjection y ≠ 0 := by
      rw [same_actual_off_axis_source_is_the_original_source_minus_its_normal_axis]
      intro y hy
      exact hy.2
    have hzD : z.val ∈ D := ⟨hz,hNormal z.val z.property⟩
    rw [← same_actual_full_axis_orientation_is_the_literal_physical_orientation
      S.completion nu C.chart z]
    change (if 0 < rho z.val then (1 : ℝ) else -1) = epsilon
    by_cases h0 : 0 < rho z0
    · have hzPos : 0 < rho z.val := (hSign z.val hzD).mpr h0
      simp only [if_pos hzPos,epsilon,if_pos h0]
    · have hzNeg : ¬ 0 < rho z.val := fun h => h0 ((hSign z.val hzD).mp h)
      simp only [if_neg hzNeg,epsilon,if_neg h0]

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisOrientationExtension
