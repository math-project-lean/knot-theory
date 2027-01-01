import TE03PureShuffleFaceSignArithmetic

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW

def originalOppositeInversions {p q : ℕ} (w : ShuffleWord p q) : ℕ :=
  ∑ j ∈ shuffleYPositions w, shufflePrefixCount w.val j.val

private theorem prefix_count_indicator {n : ℕ} (A : Finset (Fin n)) (k : ℕ) :
    shufflePrefixCount A k = ∑ j ∈ A, if j.val < k then 1 else 0 := by
  simp [shufflePrefixCount]

theorem original_shuffle_inversions_add_opposite {p q : ℕ} (w : ShuffleWord p q) :
    shuffleInversions w + originalOppositeInversions w = p * q := by
  let A := w.val
  let B := shuffleYPositions w
  change (∑ i ∈ A, shufflePrefixCount B i.val) +
    (∑ j ∈ B, shufflePrefixCount A j.val) = p * q
  simp only [prefix_count_indicator]
  rw [Finset.sum_comm (s := B) (t := A), ← Finset.sum_add_distrib]
  have h :
      (∑ i ∈ A, ((∑ j ∈ B, if j.val < i.val then (1 : ℕ) else 0) +
        (∑ j ∈ B, if i.val < j.val then 1 else 0))) = ∑ _i ∈ A, B.card := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _j ∈ B, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjnot : j ∉ w.val := (Finset.mem_sdiff.mp hj).2
        have hne : i.val ≠ j.val := fun h' => hjnot ((Fin.ext h') ▸ hi)
        by_cases h' : j.val < i.val
        · simp only [if_pos h', if_neg (Nat.not_lt_of_ge h'.le), add_zero]
        · have h'' : i.val < j.val := by omega
          simp only [if_neg h', if_pos h'', zero_add]
      _ = _ := by simp
  rw [h]
  simp only [Finset.sum_const, smul_eq_mul, A, B, w.property, shuffleYPositions_card]

theorem original_shuffle_flip_sign_product {p q : ℕ} (w : ShuffleWord p q) :
    shuffleSign w * ((-1 : ℤ) ^ originalOppositeInversions w) = (-1 : ℤ) ^ (p * q) := by
  unfold shuffleSign
  rw [← pow_add, original_shuffle_inversions_add_opposite]

theorem original_shuffle_flip_sign {p q : ℕ} (w : ShuffleWord p q) :
    ((-1 : ℤ) ^ originalOppositeInversions w) = (-1 : ℤ) ^ (p * q) * shuffleSign w := by
  have hs : shuffleSign w * shuffleSign w = 1 := by
    unfold shuffleSign
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc
    _ = (shuffleSign w * shuffleSign w) * ((-1 : ℤ) ^ originalOppositeInversions w) := by
      rw [hs, one_mul]
    _ = (shuffleSign w * ((-1 : ℤ) ^ originalOppositeInversions w)) * shuffleSign w := by ring
    _ = _ := by rw [original_shuffle_flip_sign_product]

#print axioms original_shuffle_inversions_add_opposite
#print axioms original_shuffle_flip_sign_product
#print axioms original_shuffle_flip_sign

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
