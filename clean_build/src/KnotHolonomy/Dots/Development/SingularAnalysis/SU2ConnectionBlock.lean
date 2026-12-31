import KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneFormSobolev
import KnotHolonomy.Dots.Development.SingularAnalysis.SU2HolderBracket

/-!
# Literal normalized Coulomb/selfdual connection block

The sixteen actual su(2) commutators occupy the agreed four rows. A proved
pointwise factor-four bound uses the exact Hilbert form/coefficient norms.
This is a lower-order coefficient block, not a treatment of the singular 1/r
reference connection as an unweighted L4 field.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open scoped Matrix Matrix.Norms.Elementwise InnerProductSpace

namespace KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm
open SU2HilbertTrace

/-- The actual zeroth-order terms of d*_A plus sqrt(2) d+_A, in the fixed oriented rows. -/
def connectionBlock (A a : RealForm) : RealForm :=
  WithLp.toLp 2
    ![-SU2HolderBracket.bracket (A 0) (a 0) - SU2HolderBracket.bracket (A 1) (a 1) -
        SU2HolderBracket.bracket (A 2) (a 2) - SU2HolderBracket.bracket (A 3) (a 3),
      SU2HolderBracket.bracket (A 0) (a 1) - SU2HolderBracket.bracket (A 1) (a 0) +
        SU2HolderBracket.bracket (A 2) (a 3) - SU2HolderBracket.bracket (A 3) (a 2),
      SU2HolderBracket.bracket (A 0) (a 2) - SU2HolderBracket.bracket (A 2) (a 0) +
        SU2HolderBracket.bracket (A 3) (a 1) - SU2HolderBracket.bracket (A 1) (a 3),
      SU2HolderBracket.bracket (A 0) (a 3) - SU2HolderBracket.bracket (A 3) (a 0) +
        SU2HolderBracket.bracket (A 1) (a 2) - SU2HolderBracket.bracket (A 2) (a 1)]

private theorem norm_four_sum_sq_le (p q r s : HilbertSU2) :
    ‖p + q + r + s‖ ^ 2 ≤ 4 * (‖p‖ ^ 2 + ‖q‖ ^ 2 + ‖r‖ ^ 2 + ‖s‖ ^ 2) := by
  have h1 := norm_add_le p q
  have h2 := norm_add_le (p + q) r
  have h3 := norm_add_le (p + q + r) s
  have h : ‖p + q + r + s‖ ≤ ‖p‖ + ‖q‖ + ‖r‖ + ‖s‖ := by linarith
  have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h
  nlinarith [sq_nonneg (‖p‖ - ‖q‖), sq_nonneg (‖p‖ - ‖r‖), sq_nonneg (‖p‖ - ‖s‖),
    sq_nonneg (‖q‖ - ‖r‖), sq_nonneg (‖q‖ - ‖s‖), sq_nonneg (‖r‖ - ‖s‖)]

/-- The four rows use each ordered pair of form indices once. -/
theorem connectionBlock_norm_sq_le_sum (A a : RealForm) :
    ‖connectionBlock A a‖ ^ 2 ≤
      4 * ∑ i : Fin 4, ∑ j : Fin 4, ‖SU2HolderBracket.bracket (A i) (a j)‖ ^ 2 := by
  let b : Fin 4 → Fin 4 → HilbertSU2 := fun i j => SU2HolderBracket.bracket (A i) (a j)
  have h0 : ‖connectionBlock A a 0‖ ^ 2 ≤ 4 * (‖b 0 0‖ ^ 2 + ‖b 1 1‖ ^ 2 + ‖b 2 2‖ ^ 2 + ‖b 3 3‖ ^ 2) := by
    change ‖-b 0 0 - b 1 1 - b 2 2 - b 3 3‖ ^ 2 ≤ _
    simpa only [sub_eq_add_neg, norm_neg] using norm_four_sum_sq_le (-b 0 0) (-b 1 1) (-b 2 2) (-b 3 3)
  have h1 : ‖connectionBlock A a 1‖ ^ 2 ≤ 4 * (‖b 0 1‖ ^ 2 + ‖b 1 0‖ ^ 2 + ‖b 2 3‖ ^ 2 + ‖b 3 2‖ ^ 2) := by
    change ‖b 0 1 - b 1 0 + b 2 3 - b 3 2‖ ^ 2 ≤ _
    simpa only [sub_eq_add_neg, norm_neg] using norm_four_sum_sq_le (b 0 1) (-b 1 0) (b 2 3) (-b 3 2)
  have h2 : ‖connectionBlock A a 2‖ ^ 2 ≤ 4 * (‖b 0 2‖ ^ 2 + ‖b 2 0‖ ^ 2 + ‖b 3 1‖ ^ 2 + ‖b 1 3‖ ^ 2) := by
    change ‖b 0 2 - b 2 0 + b 3 1 - b 1 3‖ ^ 2 ≤ _
    simpa only [sub_eq_add_neg, norm_neg] using norm_four_sum_sq_le (b 0 2) (-b 2 0) (b 3 1) (-b 1 3)
  have h3 : ‖connectionBlock A a 3‖ ^ 2 ≤ 4 * (‖b 0 3‖ ^ 2 + ‖b 3 0‖ ^ 2 + ‖b 1 2‖ ^ 2 + ‖b 2 1‖ ^ 2) := by
    change ‖b 0 3 - b 3 0 + b 1 2 - b 2 1‖ ^ 2 ≤ _
    simpa only [sub_eq_add_neg, norm_neg] using norm_four_sum_sq_le (b 0 3) (-b 3 0) (b 1 2) (-b 2 1)
  rw [PiLp.norm_sq_eq_of_L2]
  change (∑ i : Fin 4, ‖connectionBlock A a i‖ ^ 2) ≤ 4 * ∑ i : Fin 4, ∑ j : Fin 4, ‖b i j‖ ^ 2
  simp only [Fin.sum_univ_four]
  nlinarith

/-- Quantitative pointwise bound in the actual invariant Hilbert coefficient norm. -/
theorem norm_connectionBlock_le (A a : RealForm) : ‖connectionBlock A a‖ ≤ 4 * ‖A‖ * ‖a‖ := by
  have hb (i j : Fin 4) : ‖SU2HolderBracket.bracket (A i) (a j)‖ ^ 2 ≤
      4 * ‖A i‖ ^ 2 * ‖a j‖ ^ 2 := by
    have h := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_adjoint_apply_le (A i) (a j))
    simpa only [SU2HolderBracket.bracket_apply, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using h
  have hs : (∑ i : Fin 4, ∑ j : Fin 4, ‖SU2HolderBracket.bracket (A i) (a j)‖ ^ 2) ≤
      4 * ‖A‖ ^ 2 * ‖a‖ ^ 2 := by
    calc
      _ ≤ ∑ i : Fin 4, ∑ j : Fin 4, 4 * ‖A i‖ ^ 2 * ‖a j‖ ^ 2 :=
        Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => hb i j))
      _ = 4 * (∑ i : Fin 4, ‖A i‖ ^ 2) * ∑ j : Fin 4, ‖a j‖ ^ 2 := by
        simp only [Fin.sum_univ_four]
        ring
      _ = _ := by rw [← PiLp.norm_sq_eq_of_L2, ← PiLp.norm_sq_eq_of_L2]
  have hr := connectionBlock_norm_sq_le_sum A a
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith

/-- Real bilinearity of the literal sixteen-term block. -/
def connectionBlockLinear : RealForm →ₗ[ℝ] RealForm →ₗ[ℝ] RealForm where
  toFun A := {
    toFun := connectionBlock A
    map_add' a b := by
      apply PiLp.ext; intro i; fin_cases i <;> simp [connectionBlock, map_add] <;> abel
    map_smul' c a := by
      apply PiLp.ext; intro i; fin_cases i <;> simp [connectionBlock, map_smul, smul_add, smul_sub] }
  map_add' A B := by
    apply LinearMap.ext; intro a
    apply PiLp.ext; intro i; fin_cases i <;> simp [connectionBlock, map_add] <;> abel
  map_smul' c A := by
    apply LinearMap.ext; intro a
    apply PiLp.ext; intro i; fin_cases i <;> simp [connectionBlock, map_smul, smul_add, smul_sub]

def connectionBlockBilinear : RealForm →L[ℝ] RealForm →L[ℝ] RealForm :=
  connectionBlockLinear.mkContinuous₂ 4 norm_connectionBlock_le

@[simp] theorem connectionBlockBilinear_apply (A a : RealForm) :
    connectionBlockBilinear A a = connectionBlock A a := rfl

theorem norm_connectionBlockBilinear_le : ‖connectionBlockBilinear‖ ≤ 4 :=
  LinearMap.mkContinuous₂_norm_le _ (by norm_num) _

end KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm
