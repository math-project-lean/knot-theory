import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E06WeakJets
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2

namespace KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedFourierRadialWeight

private theorem nativeInner_basisCoordinate (d : ℕ) (ξ : NativeE d) (i : Fin d) :
    inner ℝ ξ (EuclideanSpace.basisFun (Fin d) ℝ i) = ξ i := by
  classical
  simp [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.basisFun_apply, dotProduct]

private theorem angularMultiplier_normSq (w : ℝ) :
    ‖(2 * (Real.pi : ℂ) * Complex.I) * (w : ℂ)‖ ^ 2 = (4 * Real.pi ^ 2) * w ^ 2 := by
  have he :
      (2 * (Real.pi : ℂ) * Complex.I) * (w : ℂ) =
        ((2 * Real.pi * w : ℝ) : ℂ) * Complex.I := by
    push_cast <;> ring
  rw [he,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  ring

private theorem complexProd_normSq {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∏ j ∈ s, f j‖ ^ 2 = ∏ j ∈ s, ‖f j‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj,Finset.prod_insert hj,norm_mul,mul_pow,ih]

private theorem orderedProd_sum (d k : ℕ) (x : Fin d → ℝ) :
    (∑ a : Fin k → Fin d, ∏ j : Fin k, x (a j)) = (∑ i : Fin d, x i)^k := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    let e : (Fin (k+1) → Fin d) ≃ Fin d × (Fin k → Fin d) :=
      { toFun := fun a => (a 0,Fin.tail a)
        invFun := fun b => Fin.cons b.1 b.2
        left_inv := by
          intro a
          funext j
          refine Fin.cases ?_ (fun l => ?_) j
          · simp
          · simp [Fin.tail]
        right_inv := by
          intro a
          apply Prod.ext
          · simp
          · funext j
            simp [Fin.tail] }
    calc
      _ = ∑ b : Fin d × (Fin k → Fin d), (x b.1 * (∏ j : Fin k, x (b.2 j))) := by
        apply Fintype.sum_equiv e
        intro a
        rw [Fin.prod_univ_succ] <;> rfl
      _ = (∑ i : Fin d, x i) * (∑ b : Fin k → Fin d, ∏ j : Fin k, x (b j)) := by
        rw [Fintype.sum_prod_type,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum]
      _ = _ := by rw [ih,pow_succ']

private theorem radialWeights_compare (m : ℕ) (c t : ℝ) (hc : 1 ≤ c) (ht : 0 ≤ t) :
    let B : ℝ := ∑ k ∈ Finset.range (m+1), (c*t)^k
    let L : ℝ := (1/2 : ℝ)^m
    let U : ℝ := ((m+1 : ℕ) : ℝ) * (1+c)^m
    0 < L ∧ 0 < U ∧ L*(1+t)^m ≤ B ∧ B ≤ U*(1+t)^m := by
  intro B L U
  have hc0 : 0 ≤ c := le_trans (by norm_num) hc
  have hct : 0 ≤ c*t := mul_nonneg hc0 ht
  have hterm (k : ℕ) (hk : k ≤ m) : (c*t)^k ≤ B := by
    dsimp only [B]
    exact Finset.single_le_sum (f := fun j => (c*t)^j)
      (fun j hj => pow_nonneg hct j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hone : 1 ≤ B := by simpa using hterm 0 (Nat.zero_le m)
  refine ⟨pow_pos (by norm_num) _,mul_pos ?_ (pow_pos (by linarith) _),?_,?_⟩
  · exact_mod_cast Nat.succ_pos m
  · have hL : L*(1+t)^m = ((1+t)/2)^m := by
      dsimp only [L]
      rw [← mul_pow]
      congr 1 <;> ring
    rw [hL]
    have ht0 : 0 ≤ (1+t)/2 := by linarith
    by_cases hsmall : t ≤ 1
    · have hu : (1+t)/2 ≤ 1 := by linarith
      have hh := pow_le_pow_left₀ ht0 hu m
      exact (show ((1+t)/2)^m ≤ 1 from by simpa using hh).trans hone
    · have hu : (1+t)/2 ≤ t := by linarith
      have htc : t ≤ c*t := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hc ht
      exact (pow_le_pow_left₀ ht0 (hu.trans htc) m).trans (hterm m le_rfl)
  · let H : ℝ := (1+c)*(1+t)
    have hH : 1 ≤ H := by
      dsimp only [H]
      nlinarith [hct]
    have hbase : c*t ≤ H := by
      dsimp only [H]
      nlinarith [hct]
    have hmon (k : ℕ) (hk : k ∈ Finset.range (m+1)) : (c*t)^k ≤ H^m :=
      (pow_le_pow_left₀ hct hbase k).trans
        (pow_le_pow_right₀ hH (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
    calc
      B ≤ ∑ k ∈ Finset.range (m+1), H^m := Finset.sum_le_sum hmon
      _ = U * (1+t)^m := by
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,H,U,mul_pow,mul_assoc]

theorem originalOrderedFourier_radialWeight (d m : ℕ) (ξ : NativeE d) :
    let t : ℝ := ‖ξ‖ ^ 2
    let c : ℝ := 4 * Real.pi ^ 2
    let p (a : JetIndex d m) : ℂ :=
      ∏ j : Fin a.1.val, ((2 * (Real.pi : ℂ) * Complex.I) *
        ((inner ℝ ξ (EuclideanSpace.basisFun (Fin d) ℝ (a.2 j))) : ℂ))
    let A : ℝ := ∑ a : JetIndex d m, ‖p a‖ ^ 2
    let B : ℝ := ∑ k ∈ Finset.range (m+1), (c * t) ^ k
    let L : ℝ := (1 / 2 : ℝ)^m
    let U : ℝ := ((m + 1 : ℕ) : ℝ) * (1 + c)^m
    A = B ∧ 0 < L ∧ 0 < U ∧
      L * (1+t)^m ≤ A ∧ A ≤ U * (1+t)^m := by
  intro t c p A B L U
  classical
  let x : Fin d → ℝ := fun i => c * (ξ i)^2
  have hx : (∑ i : Fin d, x i) = c*t := by
    change (∑ i : Fin d, c*(ξ i)^2) = c*‖ξ‖^2
    rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq ξ]
  have hp (n : Fin (m+1)) (a : Fin n.val → Fin d) :
      ‖p ⟨n,a⟩‖ ^ 2 = ∏ j : Fin n.val, x (a j) := by
    change ‖∏ j : Fin n.val, ((2 * (Real.pi : ℂ) * Complex.I) *
      ((inner ℝ ξ (EuclideanSpace.basisFun (Fin d) ℝ (a j))) : ℂ))‖ ^ 2 = _
    rw [complexProd_normSq]
    apply Finset.prod_congr rfl
    intro j hj
    rw [nativeInner_basisCoordinate]
    exact angularMultiplier_normSq (ξ (a j))
  have hAB : A = B := by
    calc
      A = ∑ n : Fin (m+1), ∑ a : Fin n.val → Fin d, ‖p ⟨n,a⟩‖ ^ 2 := by
        exact Fintype.sum_sigma (fun a : JetIndex d m => ‖p a‖ ^ 2)
      _ = ∑ n : Fin (m+1), (c*t)^n.val := by
        apply Finset.sum_congr rfl
        intro n hn
        simp_rw [hp]
        rw [orderedProd_sum,hx]
      _ = B := by
        exact Fin.sum_univ_eq_sum_range (fun n : ℕ => (c*t)^n) (m+1)
  have hc : 1 ≤ c := by
    dsimp only [c]
    have hπ : 1 ≤ Real.pi / 2 := Real.one_le_pi_div_two
    nlinarith [hπ,sq_nonneg (Real.pi - 1)]
  have ht : 0 ≤ t := sq_nonneg ‖ξ‖
  have hW := radialWeights_compare m c t hc ht
  refine ⟨hAB,hW.1,hW.2.1,?_,?_⟩
  · simpa only [hAB] using hW.2.2.1
  · simpa only [hAB] using hW.2.2.2

set_option pp.universes true
set_option pp.fullNames true
#check originalOrderedFourier_radialWeight
#print axioms originalOrderedFourier_radialWeight
end KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedFourierRadialWeight
