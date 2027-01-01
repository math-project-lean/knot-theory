import OperatorSquare
import P046SymbolEuclidean

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open scoped BigOperators InnerProductSpace

namespace Knot036.Chart

open P046.SymbolMatrix
open KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry (flattenEuclidean)

local notation "basisCov" j:arg => (Pi.single j (1 : ℝ) : Fin 4 → ℝ)

private theorem symbol_add (ξ η : Fin 4 → ℝ) (v : Fibre) :
    asdEuclidean (ξ + η) v = asdEuclidean ξ v + asdEuclidean η v := by
  let L := flattenEuclidean 4 3
  let a := L.symm v
  have h : asdModule (ξ + η) a = asdModule ξ a + asdModule η a := by
    funext k
    fin_cases k <;> simp [asdModule, Pi.add_apply, add_smul, neg_smul, neg_add] <;> abel
  change L (asdModule (ξ + η) a) = L (asdModule ξ a) + L (asdModule η a)
  rw [h, map_add]

private theorem transpose_add (ξ η : Fin 4 → ℝ) (v : Fibre) :
    asdTransposeEuclidean (ξ + η) v = asdTransposeEuclidean ξ v + asdTransposeEuclidean η v := by
  apply ext_inner_left ℝ
  intro w
  calc
    _ = inner ℝ (asdEuclidean (ξ + η) w) v := (asdEuclidean_pairing (ξ + η) w v).symm
    _ = inner ℝ (asdEuclidean ξ w) v + inner ℝ (asdEuclidean η w) v := by
      rw [symbol_add, inner_add_left]
    _ = _ := by rw [inner_add_right, asdEuclidean_pairing ξ, asdEuclidean_pairing η]

private theorem symbol_adjoint (ξ : Fin 4 → ℝ) :
    (asdEuclidean ξ).adjoint = asdTransposeEuclidean ξ := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℝ
  intro w
  exact ((asdEuclidean ξ).adjoint_inner_right w v).trans (asdEuclidean_pairing ξ w v)

private theorem basis_square (i : Fin 4) : covectorSquare (basisCov i) = 1 := by
  unfold covectorSquare
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

private theorem basis_sum_square (i j : Fin 4) (hij : i ≠ j) :
    covectorSquare (basisCov i + basisCov j) = 2 := by
  have hCross (k : Fin 4) : (basisCov i) k * (basisCov j) k = 0 := by
    by_cases hk : k = i
    · subst k
      rw [Pi.single_eq_of_ne hij, mul_zero]
    · rw [Pi.single_eq_of_ne hk, zero_mul]
  have hAt (k : Fin 4) :
      ((basisCov i + basisCov j) k) ^ 2 = ((basisCov i) k) ^ 2 + ((basisCov j) k) ^ 2 := by
    change ((basisCov i) k + (basisCov j) k) ^ 2 = _
    calc
      _ = ((basisCov i) k) ^ 2 + ((basisCov j) k) ^ 2 + 2 * ((basisCov i) k * (basisCov j) k) := by ring
      _ = _ := by rw [hCross, mul_zero, add_zero]
  calc
    _ = ∑ k, (((basisCov i) k) ^ 2 + ((basisCov j) k) ^ 2) := Finset.sum_congr rfl (fun k _ => hAt k)
    _ = covectorSquare (basisCov i) + covectorSquare (basisCov j) := Finset.sum_add_distrib
    _ = _ := by norm_num only [basis_square]

private theorem cancel_diagonal {V : Type*} [AddCommGroup V] (v x y : V)
    (h : (v + x) + (y + v) = v + v) : x + y = 0 := by
  have he : (x + y) + (v + v) = 0 + (v + v) := by
    calc
      _ = (v + x) + (y + v) := by abel
      _ = v + v := h
      _ = _ := (zero_add _).symm
  exact add_right_cancel he

theorem flat_normal (A : FirstMatrix) (y : Plane)
    (hA : ∀ j v, A j y v = P046.SymbolMatrix.asdEuclidean (Pi.single j (1 : ℝ)) v)
    (i j : Fin 4) (v : Fibre) :
    (oppA A i y (A j y v) + oppA A j y (A i y v) =
      if i = j then -((2 : ℝ) • v) else 0) ∧
    (A i y (oppA A j y v) + A j y (oppA A i y v) =
      if i = j then -((2 : ℝ) • v) else 0) := by
  have hOpp (k : Fin 4) (w : Fibre) : oppA A k y w = -asdTransposeEuclidean (basisCov k) w := by
    have hk : A k y = asdEuclidean (basisCov k) := ContinuousLinearMap.ext (hA k)
    change -((A k y).adjoint w) = _
    rw [hk, symbol_adjoint]
  have hGram (k : Fin 4) : asdTransposeEuclidean (basisCov k) (asdEuclidean (basisCov k) v) = v := by
    simpa only [basis_square, one_smul] using asdEuclidean_gram (basisCov k) v
  have hCoGram (k : Fin 4) : asdEuclidean (basisCov k) (asdTransposeEuclidean (basisCov k) v) = v := by
    simpa only [basis_square, one_smul] using asdEuclidean_cogram (basisCov k) v
  by_cases hij : i = j
  · subst j
    simp [hOpp, hA, hGram, hCoGram, two_smul, neg_add]
  · have hG := asdEuclidean_gram (basisCov i + basisCov j) v
    have hC := asdEuclidean_cogram (basisCov i + basisCov j) v
    simp only [symbol_add, transpose_add, map_add, hGram, hCoGram,
      basis_sum_square i j hij, two_smul] at hG hC
    have hG0 := cancel_diagonal _ _ _ hG
    have hC0 := cancel_diagonal _ _ _ hC
    rw [add_comm] at hG0 hC0
    simp only [hOpp, hA, map_neg, if_neg hij, ← neg_add]
    exact ⟨(congrArg Neg.neg hG0).trans neg_zero, (congrArg Neg.neg hC0).trans neg_zero⟩

#print axioms flat_normal

end Knot036.Chart
