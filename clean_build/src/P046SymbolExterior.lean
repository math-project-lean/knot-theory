import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 800000
open scoped BigOperators

namespace P046.ExteriorSymbol
open ContinuousAlternatingMap
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Literal covector wedge on continuous alternating tensors, with the same
alternating first-jet operation used by the actual exterior derivative. -/
def wedge {q : ℕ} (ξ : E →L[ℝ] ℝ) (ω : E [⋀^Fin q]→L[ℝ] V) :
    E [⋀^Fin (q+1)]→L[ℝ] V :=
  alternatizeUncurryFin (ξ.smulRight ω)

/-- Literal insertion in the first alternating slot. -/
def contract {q : ℕ} (v : E) (ω : E [⋀^Fin (q+1)]→L[ℝ] V) :
    E [⋀^Fin q]→L[ℝ] V := ω.curryLeft v

theorem wedge_apply {q : ℕ} (ξ : E →L[ℝ] ℝ)
    (ω : E [⋀^Fin q]→L[ℝ] V) (w : Fin (q+1) → E) :
    wedge ξ ω w = ∑ j : Fin (q+1), (-1 : ℤ) ^ (j : ℕ) •
      (ξ (w j) • ω (j.removeNth w)) := by
  simp only [wedge, alternatizeUncurryFin_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply]

theorem contract_apply {q : ℕ} (v : E)
    (ω : E [⋀^Fin (q+1)]→L[ℝ] V) (w : Fin q → E) :
    contract v ω w = ω (Fin.cons v w) := rfl

theorem wedge_add {q : ℕ} (ξ : E →L[ℝ] ℝ)
    (ω η : E [⋀^Fin q]→L[ℝ] V) :
    wedge ξ (ω+η) = wedge ξ ω + wedge ξ η := by
  ext w
  simp [wedge_apply, smul_add, Finset.sum_add_distrib]

theorem wedge_sub {q : ℕ} (ξ : E →L[ℝ] ℝ)
    (ω η : E [⋀^Fin q]→L[ℝ] V) :
    wedge ξ (ω-η) = wedge ξ ω - wedge ξ η := by
  ext w
  simp [wedge_apply, smul_sub, Finset.sum_sub_distrib]

theorem wedge_neg {q : ℕ} (ξ : E →L[ℝ] ℝ)
    (ω : E [⋀^Fin q]→L[ℝ] V) : wedge ξ (-ω) = -wedge ξ ω := by
  ext w
  simp [wedge_apply, Finset.sum_neg_distrib]

theorem contract_sub {q : ℕ} (v : E)
    (ω η : E [⋀^Fin (q+1)]→L[ℝ] V) :
    contract v (ω-η) = contract v ω - contract v η := rfl

theorem contract_neg {q : ℕ} (v : E)
    (ω : E [⋀^Fin (q+1)]→L[ℝ] V) :
    contract v (-ω) = -contract v ω := rfl

theorem wedge_smul {q : ℕ} (ξ : E →L[ℝ] ℝ) (r : ℝ)
    (ω : E [⋀^Fin q]→L[ℝ] V) : wedge ξ (r • ω) = r • wedge ξ ω := by
  unfold wedge
  rw [← alternatizeUncurryFin_smul]
  apply congrArg alternatizeUncurryFin
  ext x w
  change ξ x • (r • ω w) = r • (ξ x • ω w)
  exact smul_comm _ _ _

theorem contract_smul {q : ℕ} (v : E) (r : ℝ)
    (ω : E [⋀^Fin (q+1)]→L[ℝ] V) : contract v (r • ω) = r • contract v ω := rfl

theorem contract_contract {q : ℕ} (v : E)
    (ω : E [⋀^Fin (q+2)]→L[ℝ] V) : contract v (contract v ω) = 0 :=
  curryLeft_same ω v

theorem wedge_wedge {q : ℕ} (ξ : E →L[ℝ] ℝ)
    (ω : E [⋀^Fin q]→L[ℝ] V) : wedge ξ (wedge ξ ω) = 0 := by
  have hs : ∀ x y : E, (ξ.smulRight (ξ.smulRight ω)) x y =
      (ξ.smulRight (ξ.smulRight ω)) y x := by
    intro x y
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
      smul_smul, mul_comm]
  have h := alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric hs
  convert h using 1
  apply congrArg alternatizeUncurryFin
  ext x w
  simp [wedge]

theorem contract_wedge_zero (ξ : E →L[ℝ] ℝ) (v : E)
    (ω : E [⋀^Fin 0]→L[ℝ] V) : contract v (wedge ξ ω) = ξ v • ω := by
  ext w
  simp [contract_apply, wedge_apply, Fin.sum_univ_succ]

/-- The actual wedge/insertion anticommutator, in every exterior degree. -/
theorem contract_wedge_add_wedge_contract {q : ℕ} (ξ : E →L[ℝ] ℝ) (v : E)
    (ω : E [⋀^Fin (q+1)]→L[ℝ] V) :
    contract v (wedge ξ ω) + wedge ξ (contract v ω) = ξ v • ω := by
  ext w
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    contract_apply, wedge_apply]
  rw [Fin.sum_univ_succ]
  simp only [
    Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, one_smul,
    Fin.removeNth_zero, Fin.tail_cons]
  have hremove (j : Fin (q+1)) :
      Fin.removeNth (α := fun _ => E) j.succ (Fin.cons v w) =
      Fin.cons v (Fin.removeNth (α := fun _ => E) j w) := by
    exact Fin.cons_comp_succ_succAbove v w j
  simp_rw [hremove, Fin.val_succ, pow_succ,
    mul_smul, neg_one_smul, smul_neg]
  rw [Finset.sum_neg_distrib]
  abel

/-- All exterior degrees of the original coefficient fibre are retained. -/
abbrev Graded := ∀ q : ℕ, E [⋀^Fin q]→L[ℝ] V

/-- Full graded wedge-minus-contraction symbol. -/
def clifford (ξ : E →L[ℝ] ℝ) (v : E) (ω : Graded (E:=E) (V:=V)) :
    Graded (E:=E) (V:=V)
  | 0 => -contract v (ω 1)
  | q+1 => wedge ξ (ω q) - contract v (ω (q+2))

theorem clifford_smul (ξ : E →L[ℝ] ℝ) (v : E) (r : ℝ)
    (ω : Graded (E:=E) (V:=V)) :
    clifford ξ v (r • ω) = r • clifford ξ v ω := by
  funext q
  cases q <;> simp [clifford, wedge_smul, contract_smul, smul_sub]

theorem clifford_square (ξ : E →L[ℝ] ℝ) (v : E)
    (ω : Graded (E:=E) (V:=V)) :
    clifford ξ v (clifford ξ v ω) = -(ξ v) • ω := by
  funext q
  cases q with
  | zero =>
      simp only [clifford, contract_sub, contract_contract, sub_zero,
        contract_wedge_zero, Pi.smul_apply, neg_smul]
  | succ q =>
      cases q with
      | zero =>
          simp only [clifford, wedge_neg, contract_sub, contract_contract,
            sub_zero, Pi.smul_apply, neg_smul]
          have h := contract_wedge_add_wedge_contract ξ v (ω 1)
          calc
            _ = -(contract v (wedge ξ (ω 1)) + wedge ξ (contract v (ω 1))) := by abel
            _ = _ := congrArg Neg.neg h
      | succ q =>
          simp only [clifford, wedge_sub, wedge_wedge, contract_sub,
            contract_contract, sub_zero, zero_sub, Pi.smul_apply, neg_smul]
          have h := contract_wedge_add_wedge_contract ξ v (ω (q+2))
          calc
            _ = -(contract v (wedge ξ (ω (q+2))) +
              wedge ξ (contract v (ω (q+2)))) := by abel
            _ = _ := congrArg Neg.neg h

section Frame
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι ℝ E)

def frameDual (ξ : E →L[ℝ] ℝ) : E := ∑ j, ξ (b j) • b j

def frameCovectorSquare (ξ : E →L[ℝ] ℝ) : ℝ := ∑ j, ξ (b j) ^ 2

theorem frameDual_pairing (ξ : E →L[ℝ] ℝ) :
    ξ (frameDual b ξ) = frameCovectorSquare b ξ := by
  simp [frameDual, frameCovectorSquare, pow_two]

theorem frameCovectorSquare_pos (ξ : E →L[ℝ] ℝ) (hξ : ξ ≠ 0) :
    0 < frameCovectorSquare b ξ := by
  have hnonneg : 0 ≤ frameCovectorSquare b ξ :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  apply lt_of_le_of_ne hnonneg
  intro hzero
  apply hξ
  have hsum : ∑ j, ξ (b j) ^ 2 = 0 := hzero.symm
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun (j : ι) _ => sq_nonneg (ξ (b j)))).mp hsum
  have hb : ∀ j, ξ (b j) = 0 := fun j =>
    eq_zero_of_pow_eq_zero (hterm j (Finset.mem_univ j))
  ext w
  have hw := congrArg ξ (b.sum_repr w)
  simpa only [_root_.map_sum, map_smul, hb, smul_zero, Finset.sum_const_zero,
    ContinuousLinearMap.zero_apply] using hw.symm

/-- Same full graded exterior symbol with metric-dual covector in its
orthonormal frame. This applies to each actual d=3 native flat fibre. -/
theorem clifford_frame_square (ξ : E →L[ℝ] ℝ)
    (ω : Graded (E:=E) (V:=V)) :
    clifford ξ (frameDual b ξ) (clifford ξ (frameDual b ξ) ω) =
      -(frameCovectorSquare b ξ) • ω := by
  rw [clifford_square, frameDual_pairing]

def cliffordInverse (ξ : E →L[ℝ] ℝ) (ω : Graded (E:=E) (V:=V)) :
    Graded (E:=E) (V:=V) :=
  -(frameCovectorSquare b ξ)⁻¹ • clifford ξ (frameDual b ξ) ω

theorem clifford_inverse_right (ξ : E →L[ℝ] ℝ) (hξ : ξ ≠ 0)
    (ω : Graded (E:=E) (V:=V)) :
    clifford ξ (frameDual b ξ) (cliffordInverse b ξ ω) = ω := by
  rw [cliffordInverse, clifford_smul, clifford_frame_square, smul_smul,
    neg_mul_neg, inv_mul_cancel₀ (frameCovectorSquare_pos b ξ hξ).ne', one_smul]

theorem clifford_inverse_left (ξ : E →L[ℝ] ℝ) (hξ : ξ ≠ 0)
    (ω : Graded (E:=E) (V:=V)) :
    cliffordInverse b ξ (clifford ξ (frameDual b ξ) ω) = ω := by
  rw [cliffordInverse, clifford_frame_square, smul_smul,
    neg_mul_neg, inv_mul_cancel₀ (frameCovectorSquare_pos b ξ hξ).ne', one_smul]

end Frame

end P046.ExteriorSymbol
