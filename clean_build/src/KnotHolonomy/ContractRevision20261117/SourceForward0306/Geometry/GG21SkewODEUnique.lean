import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ScalarODEUnique
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
open Set MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21SkewODEUnique

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise norm-square cancellation for the real skew connection ODE.
No continuity or Lipschitz hypothesis on the coefficient is introduced. -/
theorem squaredDistance_hasDerivAt_zero
    (A : ℝ → E →L[ℝ] E) (f g : ℝ → E) (t : ℝ)
    (hf : HasDerivAt f (-(A t (f t))) t)
    (hg : HasDerivAt g (-(A t (g t))) t)
    (hskew : ∀ x y : E, inner ℝ (A t x) y + inner ℝ x (A t y) = 0) :
    HasDerivAt (fun s => inner ℝ (f s - g s) (f s - g s)) 0 t := by
  have hu : HasDerivAt (fun s => f s - g s) (-(A t (f t - g t))) t := by
    convert hf.sub hg using 1 <;> simp only [map_sub] <;> abel
  have h := HasDerivAt.inner ℝ hu hu
  have hs := hskew (f t - g t) (f t - g t)
  have hz : inner ℝ (f t - g t) (-(A t (f t - g t))) +
      inner ℝ (-(A t (f t - g t))) (f t - g t) = 0 := by
    simp only [inner_neg_right, inner_neg_left]
    linarith
  simpa only [hz] using h

/-- Closed-interval uniqueness for actual differentiable curves with the same
initial value. The ODE and skewness are required only on that interval, not
silently extended to every real time. -/
theorem eqOn_Icc_of_skew_ODE
    (A : ℝ → E →L[ℝ] E) (f g : ℝ → E) (a b : ℝ)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (-(A t (f t))) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (-(A t (g t))) t)
    (hskew : ∀ t ∈ Icc a b, ∀ x y : E,
      inner ℝ (A t x) y + inner ℝ x (A t y) = 0)
    (hinit : f a = g a) : EqOn f g (Icc a b) := by
  intro t ht
  let H : ℝ → ℝ := fun s => inner ℝ (f s - g s) (f s - g s)
  have hderiv (s : ℝ) (hs : s ∈ uIcc a t) : HasDerivAt H 0 s := by
    rw [uIcc_of_le ht.1] at hs
    have hsb : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
    exact squaredDistance_hasDerivAt_zero A f g s (hf s hsb) (hg s hsb) (hskew s hsb)
  have hi : (∫ s in a..t, (0 : ℝ)) = H t - H a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const : Continuous (fun _ : ℝ => (0 : ℝ))).intervalIntegrable a t)
  have ha : H a = 0 := by simp [H, hinit]
  have hz : H t = 0 := by simpa only [intervalIntegral.integral_zero, ha, sub_zero] using hi.symm
  have hn : ‖f t - g t‖ ^ 2 = 0 := by
    simpa only [H, real_inner_self_eq_norm_sq] using hz
  have he : f t - g t = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (f t - g t)])
  exact sub_eq_zero.mp he

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21SkewODEUnique
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21SkewODEUnique.squaredDistance_hasDerivAt_zero
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21SkewODEUnique.eqOn_Icc_of_skew_ODE
