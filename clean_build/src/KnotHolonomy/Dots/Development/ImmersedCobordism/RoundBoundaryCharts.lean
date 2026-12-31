import KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceChartOperations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Actual ambient half-space charts on either side of a round sphere -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal RealInnerProductSpace
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas

/-- The derivative of the actual squared-distance defining function. -/
theorem shiftedNormSq_hasFDerivAt (n : ℕ) (c p : EN (1 + n)) :
    HasFDerivAt (fun x : EN (1 + n) => ‖x - c‖ ^ 2) (2 • innerSL ℝ (p - c)) p := by
  simpa only [ContinuousLinearMap.comp_id] using!
    ((hasFDerivAt_id p).sub_const c).norm_sq

/-- The squared-distance differential is nonzero at every positive-radius sphere point. -/
theorem shiftedNormSq_fderiv_ne_zero (n : ℕ) (c p : EN (1 + n)) {R : ℝ}
    (hR : 0 < R) (hp : p ∈ Metric.sphere c R) :
    fderiv ℝ (fun x : EN (1 + n) => ‖x - c‖ ^ 2) p ≠ 0 := by
  intro hz
  have hnorm : ‖p - c‖ = R := by simpa only [Metric.mem_sphere, dist_eq_norm] using hp
  rw [(shiftedNormSq_hasFDerivAt n c p).fderiv] at hz
  have hval := congrArg (fun L : EN (1 + n) →L[ℝ] ℝ => L (p - c)) hz
  have hnormsq : inner ℝ (p - c) (p - c) = R ^ 2 := by rw [real_inner_self_eq_norm_sq, hnorm]
  simp only [two_smul, add_apply, zero_apply, innerSL_apply_apply] at hval
  rw [hnormsq] at hval
  nlinarith

/-- Exact regular half-space charts for the inside of an actual positive-radius sphere. -/
theorem exists_round_inside_chart (n : ℕ) (c p : EN (1 + n)) {R : ℝ}
    (hR : 0 < R) (hp : p ∈ Metric.sphere c R) :
    ∃ q : AmbientHalfspaceChart (Metric.closedBall c R), p ∈ q.ambient.source := by
  let f : EN (1 + n) → ℝ := fun x => R ^ 2 - ‖x - c‖ ^ 2
  have hf : ContDiff ℝ ∞ f := contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq (𝕜 := ℝ))
  have hreg : fderiv ℝ f p ≠ 0 := by
    have hd := (shiftedNormSq_hasFDerivAt n c p).const_sub (R ^ 2)
    intro hz
    have hn := shiftedNormSq_fderiv_ne_zero n c p hR hp
    rw [(shiftedNormSq_hasFDerivAt n c p).fderiv] at hn
    rw [hd.fderiv] at hz
    exact hn (neg_eq_zero.mp hz)
  have heq : {x | 0 ≤ f x} = Metric.closedBall c R := by
    ext x
    change 0 ≤ R ^ 2 - ‖x - c‖ ^ 2 ↔ dist x c ≤ R
    rw [dist_eq_norm]
    constructor <;> intro h <;> nlinarith [norm_nonneg (x - c)]
  obtain ⟨q, hq⟩ := exists_superlevel_chart n f p hf hreg
  rw [← heq]
  exact ⟨q, hq⟩

/-- Exact regular half-space charts for the outside of an actual positive-radius sphere. -/
theorem exists_round_outside_chart (n : ℕ) (c p : EN (1 + n)) {R : ℝ}
    (hR : 0 < R) (hp : p ∈ Metric.sphere c R) :
    ∃ q : AmbientHalfspaceChart (Metric.ball c R)ᶜ, p ∈ q.ambient.source := by
  let f : EN (1 + n) → ℝ := fun x => ‖x - c‖ ^ 2 - R ^ 2
  have hf : ContDiff ℝ ∞ f := ((contDiff_id.sub contDiff_const).norm_sq (𝕜 := ℝ)).sub contDiff_const
  have hreg : fderiv ℝ f p ≠ 0 := by
    have hd := (shiftedNormSq_hasFDerivAt n c p).sub_const (R ^ 2)
    rw [hd.fderiv]
    simpa only [(shiftedNormSq_hasFDerivAt n c p).fderiv] using
      shiftedNormSq_fderiv_ne_zero n c p hR hp
  have heq : {x | 0 ≤ f x} = (Metric.ball c R)ᶜ := by
    ext x
    change 0 ≤ ‖x - c‖ ^ 2 - R ^ 2 ↔ ¬ dist x c < R
    rw [dist_eq_norm, not_lt]
    constructor <;> intro h <;> nlinarith [norm_nonneg (x - c)]
  obtain ⟨q, hq⟩ := exists_superlevel_chart n f p hf hreg
  rw [← heq]
  exact ⟨q, hq⟩

end KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas
