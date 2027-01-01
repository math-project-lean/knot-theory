import KnotHolonomy.ContractRevision20261020.NativeMoserExponents
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Moment estimates used by the actual integer tensor powers. Every
quantity on the right is a previously finite moment of the SAME scalar
norm or the SAME first derivative. The base measure may be infinite. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped Topology ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeMoserMomentBounds
open NativeMoserExponents

theorem nativeRpow_between_two (x : ℝ≥0∞) (s q : ℝ) (hs : 2 ≤ s) (hsq : s ≤ q) :
    x^s ≤ x^(2 : ℕ) + x^q := by
  by_cases hx : x ≤ 1
  · have h : x^s ≤ x^(2 : ℕ) := by
      simpa only [ENNReal.rpow_ofNat] using ENNReal.rpow_le_rpow_of_exponent_ge hx hs
    exact h.trans le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_le (le_of_not_ge hx) hsq).trans le_add_self

variable {X : Type*} [MeasurableSpace X] (mu : Measure X)

theorem nativeMoment_between_unit_bounds (N : X → ℝ≥0∞) (hN : AEMeasurable N mu)
    (q s : ℝ) (hs : 2 ≤ s) (hsq : s ≤ q)
    (h2 : (∫⁻ x, N x ^ (2 : ℕ) ∂mu) ≤ 1)
    (hq : (∫⁻ x, N x ^ q ∂mu) ≤ 1) :
    (∫⁻ x, N x ^ s ∂mu) ≤ 2 := by
  calc
    _ ≤ ∫⁻ x, N x ^ (2 : ℕ) + N x ^ q ∂mu :=
      lintegral_mono (fun x => nativeRpow_between_two (N x) s q hs hsq)
    _ = (∫⁻ x, N x ^ (2 : ℕ) ∂mu) + ∫⁻ x, N x ^ q ∂mu :=
      lintegral_add_left' (hN.pow_const 2) _
    _ ≤ 1+1 := add_le_add h2 hq
    _ = 2 := by norm_num

theorem nativeGradientMoment_unit_bound (N D : X → ℝ≥0∞)
    (hN : AEMeasurable N mu) (hD : AEMeasurable D mu) (q : ℝ) (m : ℕ)
    (hmlo : 2 ≤ (8/3 : ℝ) * m) (hmhi : (8/3 : ℝ) * m ≤ q)
    (h2 : (∫⁻ x, N x ^ (2 : ℕ) ∂mu) ≤ 1)
    (hq : (∫⁻ x, N x ^ q ∂mu) ≤ 1)
    (hD8 : (∫⁻ x, D x ^ (8 : ℕ) ∂mu) ≤ 1) :
    (∫⁻ x, N x ^ (2*m) * D x ^ (2 : ℕ) ∂mu) ≤ 2 := by
  have hpq : Real.HolderConjugate (4/3 : ℝ) 4 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq mu hpq
    (hN.pow_const (2*m)) (hD.pow_const (2 : ℕ))
  have hNpow (x : X) : (N x ^ (2*m))^(4/3 : ℝ) = N x ^ ((8/3 : ℝ)*m) := by
    rw [← ENNReal.rpow_natCast (N x) (2*m),← ENNReal.rpow_mul]
    congr 1
    push_cast
    ring
  have hDpow (x : X) : (D x ^ (2 : ℕ))^(4 : ℝ) = D x ^ (8 : ℕ) := by
    rw [← ENNReal.rpow_natCast (D x) 2,← ENNReal.rpow_mul]
    norm_num
  simp only [Pi.mul_apply,hNpow,hDpow] at h
  have hn : (∫⁻ x, N x ^ ((8/3 : ℝ)*m) ∂mu)^(1/(4/3 : ℝ)) ≤ 2 := by
    calc
      _ ≤ (2 : ℝ≥0∞)^(1/(4/3 : ℝ)) := ENNReal.rpow_le_rpow
        (nativeMoment_between_unit_bounds mu N hN q _ hmlo hmhi h2 hq) (by norm_num)
      _ ≤ (2 : ℝ≥0∞)^(1 : ℝ) :=
        ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := ENNReal.rpow_one _
  have hd : (∫⁻ x, D x ^ (8 : ℕ) ∂mu)^(1/(4 : ℝ)) ≤ 1 :=
    ENNReal.rpow_le_one hD8 (by norm_num)
  exact h.trans (by
    calc
      _ ≤ 2 * (∫⁻ x, D x ^ (8 : ℕ) ∂mu)^(1/(4 : ℝ)) := _root_.mul_le_mul_left hn _
      _ ≤ 2*1 := _root_.mul_le_mul_right hd 2
      _ = 2 := mul_one _)

theorem nativePowerEnergy_unit_bound (N D : X → ℝ≥0∞)
    (hN : AEMeasurable N mu) (hD : AEMeasurable D mu) (q : ℝ) (m : ℕ)
    (hzeroLo : 2 ≤ (2*(m+1) : ℕ)) (hzeroHi : (2*(m+1) : ℕ) ≤ q)
    (hmlo : 2 ≤ (8/3 : ℝ) * m) (hmhi : (8/3 : ℝ) * m ≤ q)
    (h2 : (∫⁻ x, N x ^ (2 : ℕ) ∂mu) ≤ 1)
    (hq : (∫⁻ x, N x ^ q ∂mu) ≤ 1)
    (hD8 : (∫⁻ x, D x ^ (8 : ℕ) ∂mu) ≤ 1) (C : ℝ≥0∞) :
    (∫⁻ x, N x^(2*(m+1)) + C * N x^(2*m) * D x ^ (2 : ℕ) ∂mu) ≤ 2+C*2 := by
  have hz : (∫⁻ x, N x^(2*(m+1)) ∂mu) ≤ 2 := by
    simpa only [ENNReal.rpow_natCast] using nativeMoment_between_unit_bounds mu N hN q
      (2*(m+1) : ℕ) (by exact_mod_cast hzeroLo) hzeroHi h2 hq
  have hg := nativeGradientMoment_unit_bound mu N D hN hD q m hmlo hmhi h2 hq hD8
  calc
    _ = (∫⁻ x, N x^(2*(m+1)) ∂mu) + C * ∫⁻ x, N x^(2*m) * D x^(2 : ℕ) ∂mu := by
      rw [lintegral_add_left' (hN.pow_const (2*(m+1)))]
      simp only [mul_assoc]
      congr 1
      exact lintegral_const_mul'' C
        (show AEMeasurable (fun x => N x^(2*m) * D x^(2 : ℕ)) mu from
          (hN.pow_const (2*m)).mul (hD.pow_const (2 : ℕ)))
    _ ≤ 2+C*2 := add_le_add hz (_root_.mul_le_mul_right hg C)

theorem nativeMoserNext_unit_power_bound (N D : X → ℝ≥0∞)
    (hN : AEMeasurable N mu) (hD : AEMeasurable D mu) (n : ℕ) (B : ℝ≥0∞)
    (h2 : (∫⁻ x, N x^(2 : ℕ) ∂mu) ≤ 1)
    (hq : (∫⁻ x, N x^(4*nativeMoserPower n) ∂mu) ≤ 1)
    (hD8 : (∫⁻ x, D x^(8 : ℕ) ∂mu) ≤ 1)
    (hpower : ∀ m : ℕ, (∫⁻ x, N x^(4*(m+1)) ∂mu) ≤ B *
      (∫⁻ x, N x^(2*(m+1)) + ENNReal.ofReal (2*(1+(m : ℝ)^2)) *
        N x^(2*m) * D x^(2 : ℕ) ∂mu)^2) :
    (∫⁻ x, N x^(4*nativeMoserPower (n+1)) ∂mu) ≤ B *
      (2 + ENNReal.ofReal (2*(1+((nativeMoserPower (n+1)-1 : ℕ) : ℝ)^2)) * 2)^2 := by
  let m := nativeMoserPower (n+1)-1
  have hsucc : m+1 = nativeMoserPower (n+1) := by
    have h := nativeMoserPower_two_le (n+1)
    dsimp only [m]
    omega
  have hbudget := nativeMoserPower_next_budget n
  have hq' : (∫⁻ x, N x^((4*nativeMoserPower n : ℕ) : ℝ) ∂mu) ≤ 1 := by
    simpa only [ENNReal.rpow_natCast] using hq
  have henergy := nativePowerEnergy_unit_bound mu N D hN hD
    (4*nativeMoserPower n : ℕ) m (by simpa only [hsucc] using hbudget.1)
    (by exact_mod_cast (by simpa only [hsucc] using hbudget.2.1))
    hbudget.2.2.1 hbudget.2.2.2 h2 hq' hD8 (ENNReal.ofReal (2*(1+(m : ℝ)^2)))
  have h := (hpower m).trans (_root_.mul_le_mul_right (ENNReal.pow_le_pow_left henergy) B)
  simpa only [hsucc,m] using h

end KnotHolonomy.ContractRevision20261020.NativeMoserMomentBounds
