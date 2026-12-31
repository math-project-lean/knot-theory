import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 3000000

open Set MeasureTheory
open scoped ENNReal BigOperators
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
local notation "E4" => AffineSpace4

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSmallPhysicalWindowHasTheSameAffineDensityBound

/-- Only the density on the closed inner ball enters the choice of constant.
Restricting the original measure retains its values on the open inner ball. -/
private theorem flat_inner_ball_le_physical
    (c : E4) (R : ℝ) (d : E4 → ℝ) (hR : 0 < R)
    (hd : ContinuousOn d (Metric.closedBall c (R / 2)))
    (hp : ∀ x ∈ Metric.closedBall c (R / 2), 0 < d x) :
    let D := Metric.ball c (R / 2)
    let η := (volume.restrict (Metric.ball c R)).withDensity (fun x => ENNReal.ofReal (d x))
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ volume.restrict D ≤ A • η := by
  intro D η
  have hD : MeasurableSet D := Metric.isOpen_ball.measurableSet
  have hsub : D ⊆ Metric.ball c R := Metric.ball_subset_ball (half_lt_self hR).le
  obtain ⟨x, hx, hmin⟩ :=
    (isCompact_closedBall c (R / 2)).exists_isMinOn
      ⟨c, Metric.mem_closedBall_self (half_pos hR).le⟩ hd
  let m := ENNReal.ofReal (d x)
  have hm : m ≠ 0 := (ENNReal.ofReal_pos.mpr (hp x hx)).ne'
  have hr : η.restrict D =
      (volume.restrict D).withDensity (fun y => ENNReal.ofReal (d y)) := by
    unfold η
    rw [restrict_withDensity hD, Measure.restrict_restrict_of_subset hsub]
  have hl : m • volume.restrict D ≤ η.restrict D := by
    rw [hr, ← withDensity_const m]
    apply withDensity_mono
    exact (ae_restrict_mem hD).mono fun y hy =>
      ENNReal.ofReal_le_ofReal (hmin (Metric.ball_subset_closedBall hy))
  have hbound : m • volume.restrict D ≤ η := hl.trans Measure.restrict_le_self
  refine ⟨m⁻¹, ENNReal.inv_ne_top.mpr hm, ?_⟩
  calc
    volume.restrict D = m⁻¹ • (m • volume.restrict D) := by
      rw [smul_smul, ENNReal.inv_mul_cancel hm ENNReal.ofReal_ne_top, one_smul]
    _ ≤ m⁻¹ • η := by gcongr

/-- The same determinant and density minimum work for every test set.
The set and its affine image need no measurability hypotheses. -/
theorem one_small_physical_window_has_the_same_affine_density_bound :
  ∀ (c : E4) (R : ℝ) (d : E4 → ℝ) (b : E4) (L : E4 ≃L[ℝ] E4),
    0 < R →
    ContinuousOn d (Metric.closedBall c (R / 2)) →
    (∀ x ∈ Metric.closedBall c (R / 2), 0 < d x) →
    let α := actualAffineCoordinateEquiv b L
    let Ω := Metric.ball c R
    let η := (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (d x))
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ V : Set E4,
      α '' V ⊆ Metric.ball c (R / 2) →
      Measure.map α (volume.restrict V) ≤ C • η := by
  intro c R d b L hR hd hp α Ω η
  obtain ⟨A, hA, hflat⟩ := flat_inner_ball_le_physical c R d hR hd hp
  let J := ENNReal.ofReal (|LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹)
  let e := α.toMeasurableEquiv
  have hvol : Measure.map e (volume : Measure E4) = J • volume :=
    same_affine_coordinate_pushes_volume_by_its_original_determinant b L
  refine ⟨J * A, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA, ?_⟩
  intro V hV
  have hr := (e.restrict_map (volume : Measure E4) (e '' V)).symm
  rw [Set.preimage_image_eq _ e.injective, hvol, Measure.restrict_smul] at hr
  have hsmall : volume.restrict (α '' V) ≤ A • η :=
    (Measure.restrict_mono_set volume hV).trans hflat
  calc
    Measure.map α (volume.restrict V) = J • volume.restrict (α '' V) := hr
    _ ≤ J • (A • η) := by gcongr
    _ = (J * A) • η := smul_smul J A η

private theorem checkedExpected :
  ∀ (c : E4) (R : ℝ) (d : E4 → ℝ) (b : E4) (L : E4 ≃L[ℝ] E4),
    0 < R →
    ContinuousOn d (Metric.closedBall c (R / 2)) →
    (∀ x ∈ Metric.closedBall c (R / 2), 0 < d x) →
    let α := actualAffineCoordinateEquiv b L
    let Ω := Metric.ball c R
    let η := (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (d x))
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ V : Set E4,
      α '' V ⊆ Metric.ball c (R / 2) →
      Measure.map α (volume.restrict V) ≤ C • η := one_small_physical_window_has_the_same_affine_density_bound

end KnotHolonomy.ProofExecution20261113.OriginalOneSmallPhysicalWindowHasTheSameAffineDensityBound
