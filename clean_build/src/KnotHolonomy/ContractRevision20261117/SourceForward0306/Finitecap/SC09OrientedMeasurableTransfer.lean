import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC02OrientedCompactChartTransfer
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
open SC02

/-- Change of variables on a measurable overlap with only a within
derivative. In particular the domain may meet the cap boundary. The
determinant sign follows from the actual chart calibrations. -/
theorem calibratedMeasurableTransfer
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (T : E → E) (K : Set E) (hK : MeasurableSet K) (hT : InjOn T K)
    (D : E → E →L[ℝ] E) (hD : ∀ x ∈ K, HasFDerivWithinAt T (D x) K x)
    (s t : E → ℝ) (a b : E → ℂ)
    (hs : ∀ x ∈ K, s x ^ 2 = 1) (ht : ∀ x ∈ K, t (T x) ^ 2 = 1)
    (hp : ∀ x ∈ K, 0 < t (T x) * (D x).det * s x)
    (ha : ∀ x ∈ K, a x = (D x).det • b (T x)) :
    (∫ y in T '' K, t y • b y ∂μ) = ∫ x in K, s x • a x ∂μ := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul μ hK hD hT]
  apply setIntegral_congr_fun hK
  intro x hx
  dsimp only
  rw [ha x hx,smul_smul,smul_smul,calibrated_abs_det _ _ _ (hs x hx) (ht x hx) (hp x hx)]

#print axioms calibratedMeasurableTransfer
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
