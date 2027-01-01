import KnotHolonomy.ContractRevision20261020.NativeAllTensorIntrinsicNorm
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
Exact finite slot algebra for the metric derivative of the same tensor.
The coordinate exchange is a genuine bijection of one tensor index and one
summation index. Thus the Levi-Civita slot terms contract against precisely
the same inverse metric and precisely the same tensor values.
-/
noncomputable section
set_option autoImplicit false
open Function
open scoped BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

variable {n p : ℕ}

/-- Exchanges one actual tensor coordinate and the extra contraction index. -/
def nativeTensorIndexSwap (slot : Fin p) :
    ((Fin p → Fin n) × Fin n) ≃ ((Fin p → Fin n) × Fin n) where
  toFun x := (Function.update x.1 slot x.2,x.1 slot)
  invFun x := (Function.update x.1 slot x.2,x.1 slot)
  left_inv := by
    rintro ⟨i,a⟩
    apply Prod.ext
    · funext j
      by_cases hj : j = slot
      · subst j
        simp
      · simp [Function.update_of_ne hj]
    · simp
  right_inv := by
    rintro ⟨i,a⟩
    apply Prod.ext
    · funext j
      by_cases hj : j = slot
      · subst j
        simp
      · simp [Function.update_of_ne hj]
    · simp

theorem nativeTensorIndexSwap_sum (slot : Fin p)
    (f : (Fin p → Fin n) → Fin n → ℝ) :
    (∑ i : Fin p → Fin n, ∑ a : Fin n, f (Function.update i slot a) (i slot)) =
      ∑ i : Fin p → Fin n, ∑ a : Fin n, f i a := by
  have h := (nativeTensorIndexSwap (n := n) slot).sum_comp
    (fun x : (Fin p → Fin n) × Fin n => f x.1 x.2)
  simpa only [Fintype.sum_prod_type,nativeTensorIndexSwap,Equiv.coe_fn_mk] using h

theorem nativeTensorInverseWeight_update (H : Matrix (Fin n) (Fin n) ℝ)
    (slot : Fin p) (i k : Fin p → Fin n) (a : Fin n) :
    (∏ j : Fin p, H (Function.update i slot a j) (k j)) =
      H a (k slot) * ∏ j ∈ Finset.univ.erase slot, H (i j) (k j) := by
  rw [← Finset.mul_prod_erase Finset.univ
    (fun j : Fin p => H (Function.update i slot a j) (k j)) (Finset.mem_univ slot)]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- The exact finite change of indices needed for one LC slot correction. -/
theorem nativeTensor_weighted_update_sum (H C : Matrix (Fin n) (Fin n) ℝ)
    (slot : Fin p) (f : (Fin p → Fin n) → (Fin p → Fin n) → ℝ) :
    (∑ i : Fin p → Fin n, ∑ k : Fin p → Fin n,
      (∏ j : Fin p, H (i j) (k j)) *
        (∑ a : Fin n, C a (i slot) * f (Function.update i slot a) k)) =
      ∑ i : Fin p → Fin n, ∑ k : Fin p → Fin n,
        (∏ j ∈ Finset.univ.erase slot, H (i j) (k j)) *
          (∑ a : Fin n, C (i slot) a * H a (k slot)) * f i k := by
  calc
    _ = ∑ k : Fin p → Fin n, ∑ i : Fin p → Fin n, ∑ a : Fin n,
        (∏ j : Fin p, H (i j) (k j)) * C a (i slot) * f (Function.update i slot a) k := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = ∑ k : Fin p → Fin n, ∑ i : Fin p → Fin n, ∑ a : Fin n,
        (∏ j : Fin p, H (Function.update i slot a j) (k j)) *
          C (i slot) a * f i k := by
      apply Finset.sum_congr rfl
      intro k _
      have h := nativeTensorIndexSwap_sum slot
        (fun i a => (∏ j : Fin p, H (i j) (k j)) *
          C a (i slot) * f (Function.update i slot a) k)
      simpa only [Function.update_self,Function.update_idem,Function.update_eq_self] using h.symm
    _ = ∑ k : Fin p → Fin n, ∑ i : Fin p → Fin n,
        (∏ j ∈ Finset.univ.erase slot, H (i j) (k j)) *
          (∑ a : Fin n, C (i slot) a * H a (k slot)) * f i k := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [nativeTensorInverseWeight_update]
      ring
    _ = _ := by rw [Finset.sum_comm]

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def nativeTensorCoefficientPairing (H : Matrix (Fin n) (Fin n) ℝ)
    (T S : (Fin p → Fin n) → W) : ℝ :=
  ∑ i : Fin p → Fin n, ∑ k : Fin p → Fin n,
    (∏ j : Fin p, H (i j) (k j)) * ⟪T i,S k⟫_ℝ

def nativeTensorSlotConnection (C : Matrix (Fin n) (Fin n) ℝ)
    (slot : Fin p) (T : (Fin p → Fin n) → W) (i : Fin p → Fin n) : W :=
  ∑ a : Fin n, C a (i slot) • T (Function.update i slot a)

theorem nativeTensorCoefficientPairing_symm (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ i k, H i k = H k i) (T S : (Fin p → Fin n) → W) :
    nativeTensorCoefficientPairing H T S = nativeTensorCoefficientPairing H S T := by
  unfold nativeTensorCoefficientPairing
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  rw [real_inner_comm (S i) (T k)]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  exact hH (k j) (i j)

/-- One actual tensor-slot connection correction contracts to one
inverse-metric derivative term, with no loss of coefficients or witnesses. -/
theorem nativeTensorCoefficientPairing_slot_left
    (H C : Matrix (Fin n) (Fin n) ℝ) (slot : Fin p)
    (T S : (Fin p → Fin n) → W) :
    nativeTensorCoefficientPairing H (nativeTensorSlotConnection C slot T) S =
      ∑ i : Fin p → Fin n, ∑ k : Fin p → Fin n,
        (∏ j ∈ Finset.univ.erase slot, H (i j) (k j)) *
          (∑ a : Fin n, C (i slot) a * H a (k slot)) * ⟪T i,S k⟫_ℝ := by
  unfold nativeTensorCoefficientPairing nativeTensorSlotConnection
  simp only [sum_inner,real_inner_smul_left]
  exact nativeTensor_weighted_update_sum H C slot (fun i k => ⟪T i,S k⟫_ℝ)

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
