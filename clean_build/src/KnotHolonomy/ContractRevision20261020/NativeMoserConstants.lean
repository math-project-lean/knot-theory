import KnotHolonomy.ContractRevision20261020.NativeMoserScaling

/-! A fixed finite constant absorbs the polynomial coefficients of the
actual tensor power rule. The accumulated power remains at most two;
there is no loss depending on the ultimate Lebesgue exponent. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped Topology ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeMoserConstants
open NativeMoserExponents NativeMoserMomentBounds NativeMoserScaling

def nativeMoserConstant (B : ℝ≥0∞) : ℝ≥0∞ := 256+100*B

theorem nativeMoserConstant_ge (B : ℝ≥0∞) : 256 ≤ nativeMoserConstant B := le_self_add

theorem nativeMoserConstant_one_le (B : ℝ≥0∞) : 1 ≤ nativeMoserConstant B :=
  (by norm_num : (1 : ℝ≥0∞) ≤ 256).trans (nativeMoserConstant_ge B)

theorem nativeMoserConstant_pos (B : ℝ≥0∞) : 0 < nativeMoserConstant B :=
  lt_of_lt_of_le (by norm_num) (nativeMoserConstant_one_le B)

theorem nativeMoserConstant_lt_top (B : ℝ≥0∞) (hB : B < ⊤) : nativeMoserConstant B < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨by norm_num,ENNReal.mul_lt_top (by norm_num) hB⟩

theorem nativeMoserCoefficient_bound (m : ℕ) :
    (2+ENNReal.ofReal (2*(1+(m : ℝ)^2))*2)^2 ≤
      100 * ((m+1 : ℕ) : ℝ≥0∞)^4 := by
  have hc : (2 : ℝ)*(1+(m : ℝ)^2) = ((2*(1+m^2) : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hc,ENNReal.ofReal_natCast]
  have hnat : (2+2*(1+m^2)*2)^2 ≤ 100*(m+1)^4 := by
    have hsmall : 2+2*(1+m^2)*2 ≤ 10*(m+1)^2 := by
      have heq : 10*(m+1)^2 = (2+2*(1+m^2)*2)+(6*m^2+20*m+4) := by ring
      rw [heq]
      omega
    calc
      _ ≤ (10*(m+1)^2)^2 := Nat.pow_le_pow_left hsmall 2
      _ = _ := by ring
  exact_mod_cast hnat

theorem nativeMoserNext_coefficient_bound (B : ℝ≥0∞) (n : ℕ) :
    B * (2+ENNReal.ofReal
      (2*(1+((nativeMoserPower (n+1)-1 : ℕ) : ℝ)^2))*2)^2 ≤
      (nativeMoserConstant B)^(n+2) := by
  have hs : nativeMoserPower (n+1)-1+1 = nativeMoserPower (n+1) := by
    have h := nativeMoserPower_two_le (n+1)
    omega
  have hc : (2+ENNReal.ofReal
      (2*(1+((nativeMoserPower (n+1)-1 : ℕ) : ℝ)^2))*2)^2 ≤
      100*(nativeMoserPower (n+1) : ℝ≥0∞)^4 := by
    simpa only [hs] using nativeMoserCoefficient_bound (nativeMoserPower (n+1)-1)
  have htNat : nativeMoserPower (n+1)^4 ≤ 256^(n+1) := by
    calc
      _ ≤ (4^(n+1))^4 := Nat.pow_le_pow_left (nativeMoserPower_upper_next n) 4
      _ = _ := by
        rw [← pow_mul,Nat.mul_comm (n+1) 4,pow_mul]
        norm_num
  have ht : (nativeMoserPower (n+1) : ℝ≥0∞)^4 ≤ (256 : ℝ≥0∞)^(n+1) := by
    exact_mod_cast htNat
  have ht' := ht.trans (ENNReal.pow_le_pow_left (nativeMoserConstant_ge B))
  have hB : 100*B ≤ nativeMoserConstant B := le_add_self
  calc
    _ ≤ B * (100*(nativeMoserPower (n+1) : ℝ≥0∞)^4) := _root_.mul_le_mul_right hc B
    _ = (100*B)*(nativeMoserPower (n+1) : ℝ≥0∞)^4 := by ac_rfl
    _ ≤ nativeMoserConstant B * (nativeMoserPower (n+1) : ℝ≥0∞)^4 :=
      _root_.mul_le_mul_left hB _
    _ ≤ nativeMoserConstant B * (nativeMoserConstant B)^(n+1) :=
      _root_.mul_le_mul_right ht' _
    _ = (nativeMoserConstant B)^(n+2) := (pow_succ' (nativeMoserConstant B) (n+1)).symm

def nativeMoserScale (B : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  (nativeMoserConstant B)^(nativeMoserExponentSum n)

theorem nativeMoserScale_one_le (B : ℝ≥0∞) (n : ℕ) : 1 ≤ nativeMoserScale B n := by
  simpa only [nativeMoserScale,ENNReal.one_rpow] using ENNReal.rpow_le_rpow
    (nativeMoserConstant_one_le B) (nativeMoserExponentSum_nonneg n)

theorem nativeMoserScale_ne_zero (B : ℝ≥0∞) (n : ℕ) : nativeMoserScale B n ≠ 0 :=
  (lt_of_lt_of_le (by norm_num) (nativeMoserScale_one_le B n)).ne'

theorem nativeMoserScale_lt_top (B : ℝ≥0∞) (hB : B < ⊤) (n : ℕ) : nativeMoserScale B n < ⊤ :=
  ENNReal.rpow_lt_top_of_nonneg (nativeMoserExponentSum_nonneg n) (nativeMoserConstant_lt_top B hB).ne

theorem nativeMoserScale_bound (B : ℝ≥0∞) (n : ℕ) :
    nativeMoserScale B n ≤ (nativeMoserConstant B)^2 := by
  simpa only [nativeMoserScale,ENNReal.rpow_ofNat] using ENNReal.rpow_le_rpow_of_exponent_le
    (nativeMoserConstant_one_le B) (nativeMoserExponentSum_le_two n)

theorem nativeMoserScale_succ_power (B : ℝ≥0∞) (hB : B < ⊤) (n : ℕ) :
    (nativeMoserScale B n)^(4*nativeMoserPower (n+1)) * (nativeMoserConstant B)^(n+2) =
      (nativeMoserScale B (n+1))^(4*nativeMoserPower (n+1)) := by
  have hM0 := (nativeMoserConstant_pos B).ne'
  have hMt := (nativeMoserConstant_lt_top B hB).ne
  have hq : (4 * nativeMoserPower (n+1) : ℝ) ≠ 0 := by
    have ht := nativeMoserPower_two_le (n+1)
    positivity
  unfold nativeMoserScale
  rw [← ENNReal.rpow_mul_natCast,← ENNReal.rpow_natCast (nativeMoserConstant B) (n+2),
    ← ENNReal.rpow_add _ _ hM0 hMt,← ENNReal.rpow_mul_natCast]
  congr 1
  simp only [nativeMoserExponentSum,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  rw [add_mul,div_mul_cancel₀ _ hq]

end KnotHolonomy.ContractRevision20261020.NativeMoserConstants
