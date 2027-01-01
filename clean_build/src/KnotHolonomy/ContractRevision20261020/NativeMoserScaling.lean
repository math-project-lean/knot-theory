import KnotHolonomy.ContractRevision20261020.NativeMoserMomentBounds
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Exact simultaneous scaling of a scalar tensor norm and its SAME
derivative norm. The actual power-energy inequality is homogeneous of
degree 4(m+1), so normalizing cannot change its geometric constant. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped Topology ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeMoserScaling

variable {X : Type*} [MeasurableSpace X] (mu : Measure X)

theorem nativeMoment_scale (N : X → ℝ≥0∞) (hN : AEMeasurable N mu) (c : ℝ≥0∞) (p : ℕ) :
    (∫⁻ x, (c * N x)^p ∂mu) = c^p * ∫⁻ x, N x^p ∂mu := by
  simp only [mul_pow]
  exact lintegral_const_mul'' (c^p) (hN.pow_const p)

theorem nativeMoment_normalize (N : X → ℝ≥0∞) (hN : AEMeasurable N mu)
    (A : ℝ≥0∞) (hA0 : A ≠ 0) (hAtop : A ≠ ⊤) (p : ℕ)
    (hp : (∫⁻ x, N x^p ∂mu) ≤ A^p) :
    (∫⁻ x, (A⁻¹ * N x)^p ∂mu) ≤ 1 := by
  rw [nativeMoment_scale mu N hN]
  calc
    _ ≤ (A⁻¹)^p * A^p := _root_.mul_le_mul_right hp _
    _ = 1 := by rw [← mul_pow,ENNReal.inv_mul_cancel hA0 hAtop,one_pow]

theorem nativeMoment_unnormalize (N : X → ℝ≥0∞) (hN : AEMeasurable N mu)
    (A : ℝ≥0∞) (hA0 : A ≠ 0) (hAtop : A ≠ ⊤) (p : ℕ) (C : ℝ≥0∞)
    (hp : (∫⁻ x, (A⁻¹ * N x)^p ∂mu) ≤ C) :
    (∫⁻ x, N x^p ∂mu) ≤ A^p * C := by
  calc
    _ = A^p * ∫⁻ x, (A⁻¹ * N x)^p ∂mu := by
      rw [nativeMoment_scale mu N hN,← mul_assoc,← mul_pow,
        ENNReal.mul_inv_cancel hA0 hAtop,one_pow,one_mul]
    _ ≤ _ := _root_.mul_le_mul_right hp _

theorem nativePowerInequality_scale (N D : X → ℝ≥0∞)
    (hN : AEMeasurable N mu) (hD : AEMeasurable D mu) (B c : ℝ≥0∞)
    (hpower : ∀ m : ℕ, (∫⁻ x, N x^(4*(m+1)) ∂mu) ≤ B *
      (∫⁻ x, N x^(2*(m+1)) + ENNReal.ofReal (2*(1+(m : ℝ)^2)) *
        N x^(2*m) * D x^(2 : ℕ) ∂mu)^2) :
    ∀ m : ℕ, (∫⁻ x, (c*N x)^(4*(m+1)) ∂mu) ≤ B *
      (∫⁻ x, (c*N x)^(2*(m+1)) + ENNReal.ofReal (2*(1+(m : ℝ)^2)) *
        (c*N x)^(2*m) * (c*D x)^(2 : ℕ) ∂mu)^2 := by
  intro m
  let C := ENNReal.ofReal (2*(1+(m : ℝ)^2))
  let energy := fun x => N x^(2*(m+1)) + C * N x^(2*m) * D x^(2 : ℕ)
  have he : AEMeasurable energy mu :=
    (hN.pow_const (2*(m+1))).add
      ((aemeasurable_const.mul (hN.pow_const (2*m))).mul (hD.pow_const (2 : ℕ)))
  have hpoint (x : X) :
      (c*N x)^(2*(m+1)) + C * (c*N x)^(2*m) * (c*D x)^(2 : ℕ) =
        c^(2*(m+1)) * energy x := by
    dsimp only [energy]
    simp only [mul_pow,show 2*(m+1)=2*m+2 by omega,pow_add,mul_add]
    ring
  have henergy : (∫⁻ x, (c*N x)^(2*(m+1)) + C * (c*N x)^(2*m) *
      (c*D x)^(2 : ℕ) ∂mu) = c^(2*(m+1)) * ∫⁻ x, energy x ∂mu := by
    simp only [hpoint]
    exact lintegral_const_mul'' _ he
  change (∫⁻ x, (c*N x)^(4*(m+1)) ∂mu) ≤ B *
    (∫⁻ x, (c*N x)^(2*(m+1)) + C * (c*N x)^(2*m) * (c*D x)^(2 : ℕ) ∂mu)^2
  rw [henergy,nativeMoment_scale mu N hN]
  calc
    _ ≤ c^(4*(m+1)) * (B * (∫⁻ x, energy x ∂mu)^2) :=
      _root_.mul_le_mul_right (hpower m) _
    _ = _ := by
      rw [mul_pow,← pow_mul,show 2*(m+1)*2=4*(m+1) by omega]
      ring

theorem nativeAE_le_one_of_unit_moments (N : X → ℝ≥0∞) (hN : AEMeasurable N mu)
    (p : ℕ → ℕ) (hp : Tendsto p atTop atTop)
    (hbound : ∀ n, (∫⁻ x, N x^(p n) ∂mu) ≤ 1) :
    ∀ᵐ x ∂mu, N x ≤ 1 := by
  have hf : ∀ n, AEMeasurable (fun x => N x^(p n)) mu := fun n => hN.pow_const (p n)
  have hF : (∫⁻ x, atTop.liminf (fun n => N x^(p n)) ∂mu) ≤ 1 :=
    (lintegral_liminf_le' hf).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall hbound))
  have hfinite := ae_lt_top' (AEMeasurable.liminf hf) (hF.trans_lt (by norm_num : (1 : ℝ≥0∞) < ⊤)).ne
  filter_upwards [hfinite] with x hx
  by_contra h
  have ht : Tendsto (fun n => N x^(p n)) atTop (𝓝 (⊤ : ℝ≥0∞)) :=
    (ENNReal.tendsto_pow_atTop_nhds_top_iff.mpr (lt_of_not_ge h)).comp hp
  rw [ht.liminf_eq] at hx
  exact lt_irrefl _ hx

theorem nativeAE_le_of_moment_bounds (N : X → ℝ≥0∞) (hN : AEMeasurable N mu)
    (p : ℕ → ℕ) (hp : Tendsto p atTop atTop)
    (A : ℝ≥0∞) (hA0 : A ≠ 0) (hAtop : A ≠ ⊤)
    (hbound : ∀ n, (∫⁻ x, N x^(p n) ∂mu) ≤ A^(p n)) :
    ∀ᵐ x ∂mu, N x ≤ A := by
  have hunit := nativeAE_le_one_of_unit_moments mu (fun x => A⁻¹*N x)
    (aemeasurable_const.mul hN) p hp
    (fun n => nativeMoment_normalize mu N hN A hA0 hAtop (p n) (hbound n))
  filter_upwards [hunit] with x hx
  calc
    N x = A * (A⁻¹*N x) := by rw [← mul_assoc,ENNReal.mul_inv_cancel hA0 hAtop,one_mul]
    _ ≤ A*1 := _root_.mul_le_mul_right hx A
    _ = A := mul_one _

end KnotHolonomy.ContractRevision20261020.NativeMoserScaling
