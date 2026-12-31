import KnotHolonomy.ProofExecution20261113.OriginalOneFixedCutAndTheTwoActualEndInversesRecoverTheSameNativeSource
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Filter Function
open Pro002V004.OriginalActualCutoffLocalSlot
open scoped Topology BigOperators

open KnotHolonomy.ProofExecution20261113.OriginalOneFixedCutAndTheTwoActualEndInversesRecoverTheSameNativeSource

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameLowPreimageNeedsOnlyDominatedErrorsOnTheTwoEnds

section
variable {P : Type} [MeasurableSpace P] {μ : Measure P}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem normSquareIntegral (a : Lp F 2 μ) :
    (∫ p, ‖a p‖ ^ 2 ∂μ) = ‖a‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq a, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

/-- Apply dominated convergence to representatives of genuine L²
differences. Neither h nor any field used to derive the bound must
be measurable. -/
private theorem dominatedErrors
    (h : P → ℝ) (a : ℕ → Lp F 2 μ) (b : Lp F 2 μ)
    (g : P → ℝ) (hg : MemLp g 2 μ)
    (herr : ∀ n : ℕ, ∀ᵐ p ∂μ, (h p < (n : ℝ) + 2 → a n p = b p) ∧
      ‖a n p - b p‖ ≤ g p) :
    Tendsto a atTop (𝓝 b) := by
  let d : ℕ → Lp F 2 μ := fun n => a n - b
  let q : ℕ → P → ℝ := fun n p => ‖d n p‖ ^ 2
  have hd (n : ℕ) : ∀ᵐ p ∂μ,
      (h p < (n : ℝ) + 2 → d n p = 0) ∧ ‖d n p‖ ≤ g p := by
    filter_upwards [herr n, Lp.coeFn_sub (a n) b] with p he hs
    change d n p = a n p - b p at hs
    rw [hs]
    exact ⟨fun hp => sub_eq_zero.mpr (he.1 hp), he.2⟩
  have hm (n : ℕ) : AEStronglyMeasurable (q n) μ :=
    (Lp.memLp (d n)).norm.integrable_sq.aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ p ∂μ, ‖q n p‖ ≤ g p ^ 2 := by
    filter_upwards [hd n] with p hp
    change ‖‖d n p‖ ^ 2‖ ≤ g p ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hp.2 2
  have hlim : ∀ᵐ p ∂μ, Tendsto (fun n => q n p) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [ae_all_iff.mpr hd] with p hp
    obtain ⟨N, hN⟩ := exists_nat_gt (h p)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hlt : h p < (n : ℝ) + 2 :=
      lt_trans (lt_of_lt_of_le hN (Nat.cast_le.mpr hn))
        (lt_add_of_pos_right _ zero_lt_two)
    change (0 : ℝ) = ‖d n p‖ ^ 2
    rw [(hp n).1 hlt, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  have hi : Tendsto (fun n => ∫ p, q n p ∂μ) atTop (𝓝 (0 : ℝ)) := by
    simpa only [integral_zero] using
      (tendsto_integral_of_dominated_convergence (F := q) (f := fun _ => (0 : ℝ))
        (fun p => g p ^ 2) hm hg.integrable_sq hb hlim)
  have hs : Tendsto (fun n => ‖d n‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    apply hi.congr'
    exact Eventually.of_forall fun n => normSquareIntegral (d n)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hs.sqrt

private theorem cutoffErrors
    (h : P → ℝ) (a : ℕ → Lp F 2 μ) (z : Lp F 2 μ) (κ : ℕ → P → ℝ)
    (hCut : ∀ (n : ℕ) (p : P), h p < (n : ℝ) + 2 → κ n p = 1)
    (hValue : ∀ n, ⇑(a n) =ᵐ[μ] fun p => κ n p • z p)
    (hRange : ∀ (n : ℕ) (p : P), 0 ≤ κ n p ∧ κ n p ≤ 1) :
    Tendsto a atTop (𝓝 z) := by
  apply dominatedErrors h a z (fun p => ‖z p‖) (Lp.memLp z).norm
  intro n
  filter_upwards [hValue n] with p hp
  change a n p = κ n p • z p at hp
  rw [hp]
  constructor
  · intro hlt
    rw [hCut n p hlt, one_smul]
  · obtain ⟨h0, h1⟩ := hRange n p
    have he : κ n p • z p - z p = (κ n p - 1) • z p := by
      rw [sub_smul, one_smul]
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr h1),
      neg_sub]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ h0)

end

theorem the_same_low_preimage_needs_only_dominated_errors_on_the_two_ends :
    ∀ (P : Type) [MeasurableSpace P] (μ : Measure P),
      let F := EuclideanSpace ℝ (Fin 12)
      let H := Lp F 2 μ
      ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
        (value P₀ : X →L[ℝ] H), Injective value →
      ∀ (h : P → ℝ) (B : Set P), (∃ b : ℝ, ∀ p ∈ B, h p ≤ b) →
      ∀ (χ : Bool → P → ℝ), (∀ p, 3 ≤ h p → ∃ e, χ e p = 1 ∧ χ (!e) p = 0) →
      ∀ (XL YL : Bool → Type)
        [∀ e, NormedAddCommGroup (XL e)] [∀ e, NormedSpace ℝ (XL e)]
        [∀ e, NormedAddCommGroup (YL e)] [∀ e, NormedSpace ℝ (YL e)]
        (Pi : ∀ e, XL e →L[ℝ] YL e) (Ai : ∀ e, YL e →L[ℝ] XL e)
        (sIn : ∀ e, X →L[ℝ] XL e) (sOut : ∀ e, XL e →L[ℝ] X)
        (tIn : ∀ e, H →L[ℝ] YL e) (tOut : ∀ e, YL e →L[ℝ] H)
        (readL : ∀ e, XL e →L[ℝ] H) (readN : ∀ e, YL e →L[ℝ] H)
        (Jg : Bool → X →L[ℝ] H) (Jh : ∀ e, XL e →L[ℝ] H)
        (Dg : ∀ e, H →L[ℝ] YL e) (Dh : Bool → H →L[ℝ] H),
        (∀ e, LocalRows μ value P₀ (χ e) B (Pi e) (sIn e) (sOut e) (tIn e)
          (tOut e) (readL e) (readN e) (Jg e) (Jh e) (Dg e) (Dh e)) →
        (∀ e, (Ai e).comp (Pi e) = ContinuousLinearMap.id ℝ (XL e)) →
        let R := ∑ e : Bool, (sOut e).comp ((Ai e).comp (tIn e))
        ∀ (x : ℕ → X) (z f : H) (κ : ℕ → P → ℝ),
          (∀ (n : ℕ) (p : P), h p < (n : ℝ) + 2 → κ n p = 1) →
          (∀ n, ⇑(value (x n)) =ᵐ[μ] fun p => κ n p • z p) →
          (∀ (n : ℕ) (p : P), 0 ≤ κ n p ∧ κ n p ≤ 1) →
          ∀ C : ℝ, 0 ≤ C →
          (∀ n : ℕ, ∀ᵐ p ∂μ, (h p < (n : ℝ) + 2 → P₀ (x n) p = f p) ∧
            ‖P₀ (x n) p - f p‖ ≤ ‖f p‖ + C * ‖z p‖) →
          ∃ N : ℕ,
            let w := x N + R (f - P₀ (x N))
            (∀ n ≥ N, x n = x N + R (P₀ (x n) - P₀ (x N))) ∧
            Tendsto x atTop (𝓝 w) ∧ P₀ w = f ∧ value w = z := by
  intro P _ μ F H X _ _ value P₀ hInject h B hB χ hEnds XL YL _ _ _ _
    Pi Ai sIn sOut tIn tOut readL readN Jg Jh Dg Dh rows hInv R
    x z f κ hCut hValue hRange C _hC herr
  have hg : MemLp (fun p => ‖f p‖ + C * ‖z p‖) 2 μ :=
    (Lp.memLp f).norm.add ((Lp.memLp z).norm.const_mul C)
  have hP : Tendsto (fun n => P₀ (x n)) atTop (𝓝 f) :=
    dominatedErrors h (fun n => P₀ (x n)) f _ hg herr
  have hV : Tendsto (fun n => value (x n)) atTop (𝓝 z) :=
    cutoffErrors h (fun n => value (x n)) z κ hCut hValue hRange
  exact one_fixed_cut_and_the_two_actual_end_inverses_recover_the_same_native_source
    P μ X value P₀ hInject h B hB χ hEnds XL YL Pi Ai sIn sOut tIn tOut
    readL readN Jg Jh Dg Dh rows hInv x z f κ hCut hValue hP hV

private theorem checkedExpected :
  ∀ (P : Type) [MeasurableSpace P] (μ : Measure P),
      let F := EuclideanSpace ℝ (Fin 12)
      let H := Lp F 2 μ
      ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
        (value P₀ : X →L[ℝ] H), Injective value →
      ∀ (h : P → ℝ) (B : Set P), (∃ b : ℝ, ∀ p ∈ B, h p ≤ b) →
      ∀ (χ : Bool → P → ℝ), (∀ p, 3 ≤ h p → ∃ e, χ e p = 1 ∧ χ (!e) p = 0) →
      ∀ (XL YL : Bool → Type)
        [∀ e, NormedAddCommGroup (XL e)] [∀ e, NormedSpace ℝ (XL e)]
        [∀ e, NormedAddCommGroup (YL e)] [∀ e, NormedSpace ℝ (YL e)]
        (Pi : ∀ e, XL e →L[ℝ] YL e) (Ai : ∀ e, YL e →L[ℝ] XL e)
        (sIn : ∀ e, X →L[ℝ] XL e) (sOut : ∀ e, XL e →L[ℝ] X)
        (tIn : ∀ e, H →L[ℝ] YL e) (tOut : ∀ e, YL e →L[ℝ] H)
        (readL : ∀ e, XL e →L[ℝ] H) (readN : ∀ e, YL e →L[ℝ] H)
        (Jg : Bool → X →L[ℝ] H) (Jh : ∀ e, XL e →L[ℝ] H)
        (Dg : ∀ e, H →L[ℝ] YL e) (Dh : Bool → H →L[ℝ] H),
        (∀ e, LocalRows μ value P₀ (χ e) B (Pi e) (sIn e) (sOut e) (tIn e)
          (tOut e) (readL e) (readN e) (Jg e) (Jh e) (Dg e) (Dh e)) →
        (∀ e, (Ai e).comp (Pi e) = ContinuousLinearMap.id ℝ (XL e)) →
        let R := ∑ e : Bool, (sOut e).comp ((Ai e).comp (tIn e))
        ∀ (x : ℕ → X) (z f : H) (κ : ℕ → P → ℝ),
          (∀ (n : ℕ) (p : P), h p < (n : ℝ) + 2 → κ n p = 1) →
          (∀ n, ⇑(value (x n)) =ᵐ[μ] fun p => κ n p • z p) →
          (∀ (n : ℕ) (p : P), 0 ≤ κ n p ∧ κ n p ≤ 1) →
          ∀ C : ℝ, 0 ≤ C →
          (∀ n : ℕ, ∀ᵐ p ∂μ, (h p < (n : ℝ) + 2 → P₀ (x n) p = f p) ∧
            ‖P₀ (x n) p - f p‖ ≤ ‖f p‖ + C * ‖z p‖) →
          ∃ N : ℕ,
            let w := x N + R (f - P₀ (x N))
            (∀ n ≥ N, x n = x N + R (P₀ (x n) - P₀ (x N))) ∧
            Tendsto x atTop (𝓝 w) ∧ P₀ w = f ∧ value w = z := the_same_low_preimage_needs_only_dominated_errors_on_the_two_ends

end KnotHolonomy.ProofExecution20261113.OriginalTheSameLowPreimageNeedsOnlyDominatedErrorsOnTheTwoEnds
