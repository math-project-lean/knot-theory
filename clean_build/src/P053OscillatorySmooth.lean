import P053SmoothIntegral
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open MeasureTheory Filter Set Function
open scoped Topology ContDiff BigOperators

namespace P053.OscillatorySmooth

variable {d r : ℕ}
abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Fibre (r : ℕ) := EuclideanSpace ℂ (Fin r)

/-- Derivative bounds for a unit-modulus exponential of the actual linear
Fourier phase. Each order is finite. -/
theorem phase_jet_bound (L : Point d →L[ℝ] ℂ)
    (hunit : ∀ x, ‖Complex.exp (L x)‖ = 1) (n : ℕ) (x : Point d) :
    ‖iteratedFDeriv ℝ n (fun y => Complex.exp (L y)) x‖ ≤ ‖L‖^n := by
  have hs : ContDiff ℝ ∞ (fun y => Complex.exp (L y)) := L.contDiff.cexp
  induction n with
  | zero => simp only [norm_iteratedFDeriv_zero,hunit,pow_zero,le_refl]
  | succ n ih =>
      let T : ℂ →L[ℝ] (Point d →L[ℝ] ℂ) :=
        (ContinuousLinearMap.toSpanSingleton ℂ L).restrictScalars ℝ
      have hd : fderiv ℝ (fun y => Complex.exp (L y)) =
          T ∘ (fun y => Complex.exp (L y)) := by
        funext y
        exact (L.hasFDerivAt.cexp).fderiv
      rw [← norm_iteratedFDeriv_fderiv,hd]
      calc
        _ ≤ ‖T‖ * ‖iteratedFDeriv ℝ n (fun y => Complex.exp (L y)) x‖ :=
          T.norm_iteratedFDeriv_comp_left hs.contDiffAt (by simp)
        _ ≤ ‖L‖ * ‖L‖^n := by
          simpa only [T,ContinuousLinearMap.norm_restrictScalars,
            ContinuousLinearMap.norm_toSpanSingleton] using
            mul_le_mul_of_nonneg_left ih (norm_nonneg T)
        _ = ‖L‖^(n+1) := by rw [pow_succ]; ring

def majorant (C B : ℝ) (n : ℕ) (f : Point d → Fibre r) (ξ : Point d) : ℝ :=
  ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * C^i * B * (‖ξ‖^i * ‖f ξ‖)

theorem majorant_integrable (C B : ℝ) (n : ℕ)
    (f : SchwartzMap (Point d) (Fibre r)) : Integrable (majorant C B n f) := by
  unfold majorant
  apply integrable_finset_sum
  intro i hi
  exact (f.integrable_pow_mul volume i).const_mul ((n.choose i : ℝ) * C^i * B)

/-- Smoothness of the original oscillatory integral follows from spatial
symbol estimates with a separately chosen constant for every finite order.
The bound on the phase is polynomial in frequency and is absorbed by the
literal Schwartz input. -/
theorem integral_contDiff
    (phase : Point d → Point d → ℂ)
    (hp : ContDiff ℝ ∞ (Function.uncurry phase))
    (C : ℝ) (hC : 0 ≤ C)
    (hpj : ∀ n x ξ, ‖iteratedFDeriv ℝ n (fun y => phase y ξ) x‖ ≤
      (C * ‖ξ‖)^n)
    (a : Point d → Point d → (Fibre r →L[ℝ] Fibre r))
    (ha : ContDiff ℝ ∞ (Function.uncurry a))
    (haj : ∀ N : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ n ≤ N, ∀ x ξ, ‖iteratedFDeriv ℝ n (fun y => a y ξ) x‖ ≤ B)
    (f : SchwartzMap (Point d) (Fibre r)) :
    ContDiff ℝ ∞ (fun x => ∫ ξ, phase x ξ • a x ξ (f ξ)) := by
  let kernel : Point d → Point d → Fibre r := fun x ξ => phase x ξ • a x ξ (f ξ)
  have hk : ContDiff ℝ ∞ (Function.uncurry kernel) :=
    hp.smul (ha.clm_apply (f.smooth'.comp contDiff_snd))
  apply SmoothIntegral.contDiff_integral kernel
  · intro ξ
    exact hk.comp (contDiff_id.prodMk contDiff_const)
  · intro n x
    exact ((SmoothIntegral.partial_jet_smooth kernel hk n).continuous.comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · intro n
    obtain ⟨B,hB,hbound⟩ := haj n
    refine ⟨majorant C B n f,majorant_integrable C B n f,?_⟩
    intro x ξ
    have hpξ : ContDiff ℝ ∞ (fun y => phase y ξ) :=
      hp.comp (contDiff_id.prodMk contDiff_const)
    have haξ : ContDiff ℝ ∞ (fun y => a y ξ) :=
      ha.comp (contDiff_id.prodMk contDiff_const)
    have hv : ContDiff ℝ ∞ (fun y => a y ξ (f ξ)) :=
      haξ.clm_apply contDiff_const
    apply (norm_iteratedFDeriv_smul_le hpξ hv x (by simp : (n : ℕ∞ω) ≤ ∞)).trans
    apply Finset.sum_le_sum
    intro i hi
    have hj : ‖iteratedFDeriv ℝ (n-i) (fun y => a y ξ (f ξ)) x‖ ≤ ‖f ξ‖ * B := by
      apply (norm_iteratedFDeriv_clm_apply_const haξ.contDiffAt (by simp)).trans
      exact mul_le_mul_of_nonneg_left (hbound (n-i) (Nat.sub_le _ _) x ξ) (norm_nonneg _)
    calc
      _ ≤ (n.choose i : ℝ) * (C*‖ξ‖)^i * (‖f ξ‖*B) := by
        gcongr
        exact hpj i x ξ
      _ = (n.choose i : ℝ) * C^i * B * (‖ξ‖^i * ‖f ξ‖) := by
        rw [mul_pow]
        ring

end P053.OscillatorySmooth
