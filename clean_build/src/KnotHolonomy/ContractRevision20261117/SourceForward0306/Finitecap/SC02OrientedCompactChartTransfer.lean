import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.IF02
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC02
local notation "E" => EuclideanSpace ℝ (Fin 4)

/-- Algebraic identity for the literal determinant calibration of the
native preferred chart orientation. A reflected chart is not discarded. -/
theorem calibrated_abs_det (s t D : ℝ)
    (hs : s ^ 2 = 1) (ht : t ^ 2 = 1) (h : 0 < t * D * s) :
    s * D = |D| * t := by
  have hs' : s = 1 ∨ s = -1 := by
    have he : (s - 1) * (s + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp he with h0 | h0
    · left; linarith
    · right; linarith
  have ht' : t = 1 ∨ t = -1 := by
    have he : (t - 1) * (t + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp he with h0 | h0
    · left; linarith
    · right; linarith
  rcases hs' with rfl | rfl <;> rcases ht' with rfl | rfl <;> norm_num at h ⊢
  · rw [abs_of_pos h]
  · rw [abs_of_neg (by linarith)]
    ring
  · rw [abs_of_neg (by linarith)]
  · rw [abs_of_pos (by linarith)]

theorem calibratedCompactChart_integral
    (T : OpenPartialHomeomorph E E) (K : Set E) (hK : IsCompact K) (hKs : K ⊆ T.source)
    (D : E → E →L[ℝ] E)
    (hD : ∀ x ∈ K, HasFDerivAt T (D x) x)
    (s t : E → ℝ) (a b : E → ℂ)
    (hs : ∀ x ∈ K, s x ^ 2 = 1) (ht : ∀ x ∈ K, t (T x) ^ 2 = 1)
    (hp : ∀ x ∈ K, 0 < t (T x) * (D x).det * s x)
    (ha : ∀ x ∈ K, a x = (D x).det • b (T x)) :
    (∫ y in T '' K, t y • b y ∂volume) = ∫ x in K, s x • a x ∂volume := by
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hK.measurableSet
    (fun x hx => (hD x hx).hasFDerivWithinAt) (T.injOn.mono hKs)]
  apply setIntegral_congr_fun hK.measurableSet
  intro x hx
  dsimp only
  rw [ha x hx,smul_smul,smul_smul,calibrated_abs_det _ _ _ (hs x hx) (ht x hx) (hp x hx)]

#print axioms calibratedCompactChart_integral
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC02
