import KnotHolonomy.ContractRevision20261020.NativeLocalSobolevFour

/-!
Integral-power form of the genuine four-dimensional scalar cutoff
Sobolev inequality. The complete differentiated product appears before
any estimate, and its energy is confined to the actual cutoff support.
-/
noncomputable section
set_option autoImplicit false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal NNReal

namespace KnotHolonomy.ContractRevision20261020.NativeScalarCutoffIntegral
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open NativeCovariantCalculus

/-- The Euclidean scalar inequality in the fourth-power form consumed
by the actual physical patch energy estimate. -/
theorem nativeLocalCutoff_lintegral_four_le
    (U : Set (Model 4)) (hU : IsOpen U) (f : Model 4 → ℝ)
    (hf : ContDiffOn ℝ ∞ f U) (ψ : Model 4 → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ)
    (hsub : tsupport ψ ⊆ U) :
    (∫⁻ z, ‖ψ z * f z‖ₑ^4) ≤
      (nativeFourSobolevConstant : ℝ≥0∞)^4 *
        (∫⁻ z, ‖fderiv ℝ (fun y => ψ y * f y) z‖ₑ^2)^2 := by
  have hproduct := nativeLocalCutoff_contDiff U hU f hf ψ hψ hsub
  have h4 : (eLpNorm (fun z => ψ z * f z) 4 volume)^4 =
      ∫⁻ z, ‖ψ z * f z‖ₑ^(4 : ℕ) := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := (4 : ℝ≥0))
      (by norm_num) hproduct.continuous.aestronglyMeasurable
  have h2 : (eLpNorm (fderiv ℝ (fun y => ψ y * f y)) 2 volume)^2 =
      ∫⁻ z, ‖fderiv ℝ (fun y => ψ y * f y) z‖ₑ^(2 : ℕ) := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0))
      (by norm_num) (hproduct.continuous_fderiv (by simp)).aestronglyMeasurable
  have h := nativeLocalCutoff_eLpNorm_four_le U hU f hf ψ hψ hsupp hsub
  calc
    _ = (eLpNorm (fun z => ψ z * f z) 4 volume)^4 := h4.symm
    _ ≤ ((nativeFourSobolevConstant : ℝ≥0∞) *
        eLpNorm (fderiv ℝ (fun y => ψ y * f y)) 2 volume)^4 := ENNReal.pow_le_pow_left h
    _ = (nativeFourSobolevConstant : ℝ≥0∞)^4 *
        ((eLpNorm (fderiv ℝ (fun y => ψ y * f y)) 2 volume)^2)^2 := by ring
    _ = _ := by rw [h2]

/-- The actual differentiated cutoff product vanishes outside its
closed support, so the controlling energy is restricted to that same set. -/
theorem nativeScalarCutoff_derivative_lintegral_le
    (f ψ : Model 4 → ℝ) (H : Model 4 → ℝ≥0∞)
    (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hbound : ∀ z ∈ tsupport ψ,
      ‖fderiv ℝ (fun y => ψ y * f y) z‖ₑ^2 ≤ C * H z) :
    (∫⁻ z, ‖fderiv ℝ (fun y => ψ y * f y) z‖ₑ^2) ≤
      C * ∫⁻ z in tsupport ψ, H z := by
  have hs : Function.support (fun z =>
      ‖fderiv ℝ (fun y => ψ y * f y) z‖ₑ^2) ⊆ tsupport ψ := by
    intro z hz
    by_contra hn
    apply hz
    change ‖fderiv ℝ (fun y => ψ y * f y) z‖ₑ^2 = 0
    rw [nativeLocalCutoff_fderiv_zero f ψ z hn,← ofReal_norm]
    simp only [norm_zero,ENNReal.ofReal_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)]
  calc
    _ = ∫⁻ z in tsupport ψ, ‖fderiv ℝ (fun y => ψ y * f y) z‖ₑ^2 :=
      (setLIntegral_eq_of_support_subset hs).symm
    _ ≤ ∫⁻ z in tsupport ψ, C * H z := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (isClosed_tsupport ψ).measurableSet] with z hz
      exact hbound z hz
    _ = _ := lintegral_const_mul' _ _ hC

/-- A pointwise estimate of the complete cutoff derivative produces
the precise quadratic restricted-energy form, without assuming an Lp
bound for the scalar field or discarding either derivative term. -/
theorem nativeLocalCutoff_lintegral_four_le_restricted_energy
    (U : Set (Model 4)) (hU : IsOpen U) (f : Model 4 → ℝ)
    (hf : ContDiffOn ℝ ∞ f U) (ψ : Model 4 → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ)
    (hsub : tsupport ψ ⊆ U) (H : Model 4 → ℝ≥0∞)
    (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hbound : ∀ z ∈ tsupport ψ,
      ‖fderiv ℝ (fun y => ψ y * f y) z‖ₑ^2 ≤ C * H z) :
    (∫⁻ z, ‖ψ z * f z‖ₑ^4) ≤
      ((nativeFourSobolevConstant : ℝ≥0∞)^4 * C ^ 2) *
        (∫⁻ z in tsupport ψ, H z)^2 := by
  have hsob := nativeLocalCutoff_lintegral_four_le U hU f hf ψ hψ hsupp hsub
  have hd := nativeScalarCutoff_derivative_lintegral_le f ψ H C hC hbound
  calc
    _ ≤ (nativeFourSobolevConstant : ℝ≥0∞)^4 *
        (∫⁻ z, ‖fderiv ℝ (fun y => ψ y * f y) z‖ₑ^2)^2 := hsob
    _ ≤ (nativeFourSobolevConstant : ℝ≥0∞)^4 *
        (C * ∫⁻ z in tsupport ψ, H z)^2 :=
      _root_.mul_le_mul_right (ENNReal.pow_le_pow_left hd) _
    _ = _ := by ring

end KnotHolonomy.ContractRevision20261020.NativeScalarCutoffIntegral
