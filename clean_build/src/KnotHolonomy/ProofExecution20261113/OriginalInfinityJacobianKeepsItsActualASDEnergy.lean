import KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive
import KnotHolonomy.FullContracts20261013.ASDGeometry

noncomputable section
open Set Matrix
open scoped _root_.Topology ContDiff BigOperators InnerProductSpace RealInnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalInfinityJacobianKeepsItsActualASDEnergy

universe u
open RoundS4CyclicGeometry (E4)
open S4StereographicTransitionPositive (jacobian)
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond complementaryPair)

def ExpectedActualInfinityJacobianKeepsItsSameASDEnergy : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x : E4) (F : Fin 4 → Fin 4 → V),
    let M := jacobian x
    let scale := (‖x‖ ^ 2)⁻¹
    let G := fun i j : Fin 4 => ∑ a, ∑ b, (M a i * M b j) • F a b
    let energy := fun H : Fin 4 → Fin 4 → V =>
      ∑ p : Fin 6, ‖H (pairFirst p) (pairSecond p)‖ ^ 2
    let asd := fun H : Fin 4 → Fin 4 → V =>
      ∀ p : Fin 6, H (pairFirst p) (pairSecond p) +
        H (pairFirst (complementaryPair p)) (pairSecond (complementaryPair p)) = 0
    x ≠ 0 → Mᵀ * M = scale ^ 2 • (1 : Matrix (Fin 4) (Fin 4) ℝ) →
    (∀ i j, F i j = -F j i) →
    (∀ i j, G i j = -G j i) ∧ energy G = scale ^ 4 * energy F ∧ (asd F → asd G)


private theorem sumFour {A : Type*} [AddCommMonoid A] (f : Fin 4 → A) :
    (∑ i, f i) = f 0 + (f 1 + (f 2 + f 3)) := by
  simp [Fin.sum_univ_succ]

private theorem sumSix {A : Type*} [AddCommMonoid A] (f : Fin 6 → A) :
    (∑ i, f i) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) := by
  simp [Fin.sum_univ_succ]

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private def pull (M : Matrix (Fin 4) (Fin 4) ℝ) (F : Fin 4 → Fin 4 → V) :
    Fin 4 → Fin 4 → V := fun i j => ∑ a, ∑ b, (M a i * M b j) • F a b

private theorem skewDiagonal (F : Fin 4 → Fin 4 → V)
    (hF : ∀ i j, F i j = -F j i) (i : Fin 4) : F i i = 0 := by
  have h : (2 : ℝ) • F i i = 0 := by
    rw [two_smul]
    exact (eq_neg_iff_add_eq_zero.mp (hF i i))
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

private theorem pullSkew (M : Matrix (Fin 4) (Fin 4) ℝ) (F : Fin 4 → Fin 4 → V)
    (hF : ∀ i j, F i j = -F j i) (i j : Fin 4) : pull M F i j = -pull M F j i := by
  unfold pull
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  rw [hF a b, smul_neg, mul_comm]

private theorem rowGram (M : Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ)
    (hdet : IsUnit M.det) (h : Mᵀ * M = s • (1 : Matrix (Fin 4) (Fin 4) ℝ)) :
    M * Mᵀ = s • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  calc
    _ = M * (Mᵀ * M) * M⁻¹ := by
      rw [← Matrix.mul_assoc M Mᵀ M, Matrix.mul_assoc (M * Mᵀ) M,
        Matrix.mul_nonsing_inv M hdet, Matrix.mul_one]
    _ = _ := by
      rw [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_nonsing_inv M hdet]

private theorem oneSlotEnergy (M : Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ)
    (h : M * Mᵀ = s • (1 : Matrix (Fin 4) (Fin 4) ℝ)) (f : Fin 4 → V) :
    (∑ i, ‖∑ a, M a i • f a‖ ^ 2) = s * ∑ a, ‖f a‖ ^ 2 := by
  classical
  have hgram (a b : Fin 4) : (∑ i, M a i * M b i) = if a = b then s else 0 := by
    have hab := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A a b) h
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, mul_ite] using hab
  calc
    _ = ∑ i, ∑ a, ∑ b, (M a i * M b i) * ⟪f b, f a⟫_ℝ := by
      simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
        real_inner_smul_right, mul_assoc]
    _ = ∑ a, ∑ b, (∑ i, M a i * M b i) * ⟪f b, f a⟫_ℝ := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ a, s * ‖f a‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro a _
      simp [hgram, ite_mul]
    _ = _ := (Finset.mul_sum ..).symm

/-- Apply the row Gram identity to the two tensor slots in turn. -/
private theorem fullPullEnergy (M : Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ)
    (h : M * Mᵀ = s • (1 : Matrix (Fin 4) (Fin 4) ℝ)) (F : Fin 4 → Fin 4 → V) :
    (∑ i, ∑ j, ‖pull M F i j‖ ^ 2) = s ^ 2 * (∑ a, ∑ b, ‖F a b‖ ^ 2) := by
  let A : Fin 4 → Fin 4 → V := fun i b => ∑ a, M a i • F a b
  have hpair (i j : Fin 4) : pull M F i j = ∑ b, M b j • A i b := by
    unfold pull A
    rw [Finset.sum_comm]
    simp only [Finset.smul_sum, smul_smul, mul_comm (M _ j)]
  calc
    _ = ∑ i, s * (∑ b, ‖A i b‖ ^ 2) := by
      simp only [hpair, oneSlotEnergy M s h]
    _ = s * (∑ b, ∑ i, ‖A i b‖ ^ 2) := by
      rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
    _ = s * (∑ b, s * (∑ a, ‖F a b‖ ^ 2)) := by
      change s * (∑ b, ∑ i, ‖∑ a, M a i • F a b‖ ^ 2) = _
      simp only [oneSlotEnergy M s h]
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_comm (f := fun b a => ‖F a b‖ ^ 2), pow_two, mul_assoc]

private theorem fullEnergyTwiceSix (F : Fin 4 → Fin 4 → V)
    (hF : ∀ i j, F i j = -F j i) :
    (∑ i, ∑ j, ‖F i j‖ ^ 2) =
      2 * (∑ p : Fin 6, ‖F (pairFirst p) (pairSecond p)‖ ^ 2) := by
  simp only [sumFour, sumSix]
  change
    (‖F 0 0‖ ^ 2 + (‖F 0 1‖ ^ 2 + (‖F 0 2‖ ^ 2 + ‖F 0 3‖ ^ 2))) +
    ((‖F 1 0‖ ^ 2 + (‖F 1 1‖ ^ 2 + (‖F 1 2‖ ^ 2 + ‖F 1 3‖ ^ 2))) +
    ((‖F 2 0‖ ^ 2 + (‖F 2 1‖ ^ 2 + (‖F 2 2‖ ^ 2 + ‖F 2 3‖ ^ 2))) +
    (‖F 3 0‖ ^ 2 + (‖F 3 1‖ ^ 2 + (‖F 3 2‖ ^ 2 + ‖F 3 3‖ ^ 2))))) =
    2 * (‖F 0 1‖ ^ 2 + (‖F 0 2‖ ^ 2 + (‖F 0 3‖ ^ 2 +
      (‖F 2 3‖ ^ 2 + (‖F 3 1‖ ^ 2 + ‖F 1 2‖ ^ 2)))))
  simp only [skewDiagonal F hF, norm_zero, zero_pow (by decide : 2 ≠ 0),
    hF 1 0, hF 2 0, hF 2 1, hF 3 0, hF 1 3, hF 3 2, norm_neg]
  ring

private def reflectionSign (i : Fin 4) : ℝ := if i = 0 then -1 else 1

/-- The Householder matrix multiplied by the squared radius. -/
private def unscaledHouseholder (x : E4) (q : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun a i => (if a = i then q else 0) - 2 * x a * x i

private theorem actualJacobianEntry (x : E4) (hx : x ≠ 0) (a i : Fin 4) :
    jacobian x a i = ((‖x‖ ^ 2)⁻¹) ^ 2 * reflectionSign a *
      unscaledHouseholder x (‖x‖ ^ 2) a i := by
  have hq : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hderiv := S4StereographicTransitionPositive.transition_derivative_positive x hx
  rw [hderiv.2.2.1, hderiv.2.1]
  fin_cases a <;> fin_cases i <;>
    simp [reflectionSign, unscaledHouseholder, RoundS4CyclicGeometry.reflectFirst,
      S4StereographicMetric.basis, PiLp.inner_apply] <;>
    field_simp
  all_goals ring

private def reflectedSlots (A B C : V) : Fin 4 → Fin 4 → V :=
  ![![0, -A, -B, -C], ![A, 0, -C, B], ![B, C, 0, -A], ![C, -B, A, 0]]

private theorem reflectedASDCoordinates (F : Fin 4 → Fin 4 → V)
    (hF : ∀ i j, F i j = -F j i)
    (hASD : ∀ p : Fin 6, F (pairFirst p) (pairSecond p) +
      F (pairFirst (complementaryPair p)) (pairSecond (complementaryPair p)) = 0)
    (a b : Fin 4) :
    (reflectionSign a * reflectionSign b) • F a b =
      reflectedSlots (F 0 1) (F 0 2) (F 0 3) a b := by
  have h23 : F 2 3 = -F 0 1 := eq_neg_of_add_eq_zero_right (hASD 0)
  have h31 : F 3 1 = -F 0 2 := eq_neg_of_add_eq_zero_right (hASD 1)
  have h12 : F 1 2 = -F 0 3 := eq_neg_of_add_eq_zero_right (hASD 2)
  fin_cases a <;> fin_cases b <;>
    simp [reflectionSign, reflectedSlots, skewDiagonal F hF,
      hF 1 0, hF 2 0, hF 3 0, hF 3 2, hF 1 3, hF 2 1, h23, h31, h12]

/-- The three complementary sums on the reflected self-dual coordinate array. -/
private theorem householderReflectsDuality (x : E4) (A B C : V) :
    let P := pull (unscaledHouseholder x (‖x‖ ^ 2)) (reflectedSlots A B C)
    P 0 1 + P 2 3 = 0 ∧ P 0 2 + P 3 1 = 0 ∧ P 0 3 + P 1 2 = 0 := by
  have hq : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 := by
    simp [PiLp.norm_sq_eq_of_L2, sumFour, Real.norm_eq_abs, sq_abs]
    ring
  dsimp only
  rw [hq]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [pull, sumFour, unscaledHouseholder, reflectedSlots] <;>
    norm_num <;> module

private theorem actualPullPreservesASD (x : E4) (hx : x ≠ 0) (F : Fin 4 → Fin 4 → V)
    (hF : ∀ i j, F i j = -F j i)
    (hASD : ∀ p : Fin 6, F (pairFirst p) (pairSecond p) +
      F (pairFirst (complementaryPair p)) (pairSecond (complementaryPair p)) = 0) :
    ∀ p : Fin 6, pull (jacobian x) F (pairFirst p) (pairSecond p) +
      pull (jacobian x) F (pairFirst (complementaryPair p))
        (pairSecond (complementaryPair p)) = 0 := by
  let K := unscaledHouseholder x (‖x‖ ^ 2)
  let P := pull K (reflectedSlots (F 0 1) (F 0 2) (F 0 3))
  let s := (‖x‖ ^ 2)⁻¹
  have hK (a i : Fin 4) : jacobian x a i = s ^ 2 * reflectionSign a * K a i :=
    actualJacobianEntry x hx a i
  have hP (i j : Fin 4) : pull (jacobian x) F i j = s ^ 4 • P i j := by
    change pull (jacobian x) F i j =
      s ^ 4 • pull K (reflectedSlots (F 0 1) (F 0 2) (F 0 3)) i j
    simp only [pull, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [hK, hK, ← reflectedASDCoordinates F hF hASD a b, smul_smul, smul_smul]
    congr 1
    ring
  have ⟨h01, h02, h03⟩ := householderReflectsDuality x (F 0 1) (F 0 2) (F 0 3)
  have hslots (p : Fin 6) :
      P (pairFirst p) (pairSecond p) +
        P (pairFirst (complementaryPair p)) (pairSecond (complementaryPair p)) = 0 := by
    fin_cases p
    · exact h01
    · exact h02
    · exact h03
    · exact (add_comm _ _).trans h01
    · exact (add_comm _ _).trans h02
    · exact (add_comm _ _).trans h03
  intro p
  rw [hP, hP, ← smul_add, hslots p, smul_zero]

theorem the_actual_infinity_jacobian_keeps_its_same_asd_energy :
    ExpectedActualInfinityJacobianKeepsItsSameASDEnergy.{u} := by
  intro V _ _ x F M scale G energy asd hx hGram hF
  have hG : ∀ i j, G i j = -G j i := pullSkew M F hF
  have hdet : IsUnit M.det := by
    have hpos := (S4StereographicTransitionPositive.transition_derivative_positive x hx).2.2.2.2
    exact isUnit_iff_ne_zero.mpr (ne_of_gt hpos)
  have hrow := rowGram M (scale ^ 2) hdet hGram
  have henergy : energy G = scale ^ 4 * energy F := by
    have hfull := fullPullEnergy M (scale ^ 2) hrow F
    change (∑ i, ∑ j, ‖G i j‖ ^ 2) = (scale ^ 2) ^ 2 * (∑ i, ∑ j, ‖F i j‖ ^ 2) at hfull
    rw [fullEnergyTwiceSix G hG, fullEnergyTwiceSix F hF] at hfull
    change 2 * energy G = (scale ^ 2) ^ 2 * (2 * energy F) at hfull
    nlinarith only [hfull]
  exact ⟨hG, henergy, actualPullPreservesASD x hx F hF⟩

end KnotHolonomy.ProofExecution20261113.OriginalInfinityJacobianKeepsItsActualASDEnergy
