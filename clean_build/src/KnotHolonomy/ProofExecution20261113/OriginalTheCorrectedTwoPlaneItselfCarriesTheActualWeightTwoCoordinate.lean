import KnotHolonomy.ProofExecution20261113.OriginalSplitCircleForcesItsActualChargeTwoKernel
import KnotHolonomy.ProofExecution20261113.OriginalPositiveCoulombStabilizationSuppliesItsWeightTwoDisk

noncomputable section
open private splitCharacter from KnotHolonomy.ProofExecution20261113.OriginalSplitCircleForcesItsActualChargeTwoKernel
open private chargeTwoCoordinate from KnotHolonomy.ProofExecution20261113.OriginalPositiveCoulombStabilizationSuppliesItsWeightTwoDisk
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 35000000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheCorrectedTwoPlaneItselfCarriesTheActualWeightTwoCoordinate

universe u

private theorem interpolateAction {A : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (P J : A →L[ℝ] A) (ρ : ℂ → A →L[ℝ] A)
    (hρ : ∀ w : ℂ, ‖w‖ = 1 → ∀ x,
      ρ w x = x - P x + (w*w).re • P x + (w*w).im • J x)
    (w : ℂ) (hw : ‖w‖ = 1) (x : A) :
    ρ w x = (w.re ^ 2 - 3/4 * w.re * w.im) • ρ 1 x +
      (w.im ^ 2 - 4/3 * w.re * w.im) • ρ Complex.I x +
      (25/12 * w.re * w.im) • ρ (⟨3/5,4/5⟩ : ℂ) x := by
  let c : ℂ := ⟨3/5,4/5⟩
  have hc : ‖c‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    change Real.sqrt ((3/5)*(3/5)+(4/5)*(4/5)) = 1
    rw [show (3/5:ℝ)*(3/5)+(4/5)*(4/5) = 1 by norm_num, Real.sqrt_one]
  have hn : w.re ^ 2 + w.im ^ 2 = 1 := by
    rw [pow_two, pow_two, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw, one_pow]
  have hform : ρ w x = (w.re ^ 2 + w.im ^ 2) • (x - P x) +
      (w*w).re • P x + (w*w).im • J x := by
    rw [hn, one_smul, hρ w hw]
  rw [hform, hρ 1 norm_one, hρ Complex.I Complex.norm_I, hρ (⟨3/5,4/5⟩ : ℂ) hc]
  simp only [Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im]
  all_goals module

private theorem kernelCharacter {A B : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (T : A →L[ℝ] B) (P J : A →L[ℝ] A) (ρ : ℂ → A →L[ℝ] A)
    (hm : ∀ w v : Circle, ∀ x, ρ (w * v : Circle) x = ρ w (ρ v x))
    (hρ : ∀ w : ℂ, ‖w‖ = 1 → ∀ x,
      ρ w x = x - P x + (w*w).re • P x + (w*w).im • J x)
    (hdim : Module.finrank ℝ T.ker = 2)
    (hK : ∀ x, T x = 0 → P x = x ∧ T (J x) = 0) :
    ∃ e : T.ker ≃L[ℝ] ℂ,
      ∀ w : Circle, ∀ z : ℂ, ρ w (e.symm z).val = (e.symm ((w : ℂ)^2 * z)).val := by
  let _ : FiniteDimensional ℝ T.ker := Module.finite_of_finrank_pos (by rw [hdim]; decide)
  let e₀ : T.ker ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofFinrankEq
    (hdim.trans Complex.finrank_real_complex.symm)
  have hk (w : ℂ) (hw : ‖w‖ = 1) (x : T.ker) : ρ w x.val ∈ T.ker := by
    obtain ⟨hp,hj⟩ := hK x.val x.property
    rw [hρ w hw, hp, sub_self, zero_add]
    have hj' : J x.val ∈ T.ker := hj
    exact T.ker.add_mem (T.ker.smul_mem _ x.property) (T.ker.smul_mem _ hj')
  have hid (x : A) : ρ 1 x = x := by
    rw [hρ 1 norm_one]
    simp
  have hfix (x : T.ker) (hx : ρ Complex.I x.val = x.val) : x = 0 := by
    have hp := (hK x.val x.property).1
    rw [hρ Complex.I Complex.norm_I, hp, Complex.I_mul_I] at hx
    have hneg : -x.val = x.val := by simpa using hx
    have hz : (2 : ℝ) • x.val = 0 := by
      rw [two_smul]
      exact (congrArg (fun y => y + x.val) hneg.symm).trans (neg_add_cancel x.val)
    exact Subtype.ext ((smul_eq_zero.mp hz).resolve_left (by norm_num))
  exact splitCharacter T.ker e₀ ρ hm hk hid hfix (interpolateAction P J ρ hρ)

theorem the_corrected_two_plane_itself_carries_the_actual_weight_two_coordinate :
    ∀ (A B : Type u) [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
      [NormedAddCommGroup B] [NormedSpace ℝ B]
      (T : A →L[ℝ] B) (P J : A →L[ℝ] A) (ρ : ℂ → A →L[ℝ] A),
    Continuous (fun p : Circle × A => ρ p.1 p.2) →
    (∀ w v : Circle, ∀ x, ρ (w * v : Circle) x = ρ w (ρ v x)) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x, ρ w x = x - P x + (w*w).re • P x + (w*w).im • J x) →
    Module.finrank ℝ T.ker = 2 →
    (∀ x, T x = 0 → P x = x ∧ T (J x) = 0) →
    ∃ e : T.ker ≃L[ℝ] ℂ,
      (∀ w : Circle, ∀ z : ℂ, ρ w (e.symm z).val = (e.symm ((w : ℂ)^2 * z)).val) ∧
      ∃ κ : A →L[ℝ] ℂ, (∀ z, κ (e.symm z).val = z) ∧
        (∀ w : ℂ, ‖w‖ = 1 → ∀ a, κ (ρ w a) = w^2 * κ a) := by
  intro A B _ _ _ _ _ T P J ρ hc hm hρ hdim hK
  obtain ⟨e,he⟩ := kernelCharacter T P J ρ hm hρ hdim hK
  exact ⟨e,he,chargeTwoCoordinate T.ker T.isClosed_ker e ρ hc hm he⟩

private theorem checkedExpected :
  ∀ (A B : Type u) [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
      [NormedAddCommGroup B] [NormedSpace ℝ B]
      (T : A →L[ℝ] B) (P J : A →L[ℝ] A) (ρ : ℂ → A →L[ℝ] A),
    Continuous (fun p : Circle × A => ρ p.1 p.2) →
    (∀ w v : Circle, ∀ x, ρ (w * v : Circle) x = ρ w (ρ v x)) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x, ρ w x = x - P x + (w*w).re • P x + (w*w).im • J x) →
    Module.finrank ℝ T.ker = 2 →
    (∀ x, T x = 0 → P x = x ∧ T (J x) = 0) →
    ∃ e : T.ker ≃L[ℝ] ℂ,
      (∀ w : Circle, ∀ z : ℂ, ρ w (e.symm z).val = (e.symm ((w : ℂ)^2 * z)).val) ∧
      ∃ κ : A →L[ℝ] ℂ, (∀ z, κ (e.symm z).val = z) ∧
        (∀ w : ℂ, ‖w‖ = 1 → ∀ a, κ (ρ w a) = w^2 * κ a) := the_corrected_two_plane_itself_carries_the_actual_weight_two_coordinate.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheCorrectedTwoPlaneItselfCarriesTheActualWeightTwoCoordinate
