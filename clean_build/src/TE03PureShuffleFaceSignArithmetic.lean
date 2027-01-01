import Mathlib.Tactic.NormNum
import TE03PureShuffleStaircase

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW

/-- Integer sign recombination for deletion of an X. Its extra
inversions contribute b, and the face index is a+b. -/
theorem shuffleEraseX_face_sign (I a b : ℕ) :
    (-1 : ℤ)^(I+b) * (-1 : ℤ)^(a+b) = (-1 : ℤ)^I * (-1 : ℤ)^a := by
  have hcancel : (-1 : ℤ)^(b+b) = 1 := by
    rw [← two_mul b, pow_mul]
    norm_num
  calc
    _ = (-1 : ℤ)^((I+b)+(a+b)) := (pow_add (-1 : ℤ) (I+b) (a+b)).symm
    _ = (-1 : ℤ)^((I+a)+(b+b)) := by
      exact congrArg (fun n : ℕ => (-1 : ℤ)^n) (by omega)
    _ = (-1 : ℤ)^I * (-1 : ℤ)^a := by
      rw [pow_add (-1 : ℤ) (I+a) (b+b), hcancel, mul_one, pow_add (-1 : ℤ) I a]

/-- Integer sign recombination for deletion of a Y. Its extra
inversions contribute the p-a later X's, yielding the Koszul factor. -/
theorem shuffleEraseY_face_sign (I p a b : ℕ) (ha : a ≤ p) :
    (-1 : ℤ)^(I+(p-a)) * (-1 : ℤ)^(a+b) =
      (-1 : ℤ)^p * (-1 : ℤ)^I * (-1 : ℤ)^b := by
  calc
    _ = (-1 : ℤ)^((I+(p-a))+(a+b)) := (pow_add (-1 : ℤ) (I+(p-a)) (a+b)).symm
    _ = (-1 : ℤ)^((p+I)+b) := by
      exact congrArg (fun n : ℕ => (-1 : ℤ)^n) (by omega)
    _ = (-1 : ℤ)^p * (-1 : ℤ)^I * (-1 : ℤ)^b := by
      rw [pow_add (-1 : ℤ) (p+I) b, pow_add (-1 : ℤ) p I]

/-- The selected and unselected strict prefixes together have
exactly k positions whenever k is a vertex of the ambient word. -/
theorem shufflePrefixCount_add_compl {n : ℕ} (s : Finset (Fin n))
    (k : ℕ) (hk : k ≤ n) :
    shufflePrefixCount s k + shufflePrefixCount (Finset.univ \ s) k = k := by
  let all : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < k)
  let e : Fin k ↪ Fin n :=
    ⟨fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩, by
      intro i j h
      exact Fin.ext (congrArg (fun x : Fin n => x.val) h)⟩
  have hmap : (Finset.univ : Finset (Fin k)).map e = all := by
    apply Finset.ext
    intro i
    change i ∈ (Finset.univ : Finset (Fin k)).map e ↔
      i ∈ (Finset.univ : Finset (Fin n)).filter (fun j => j.val < k)
    constructor
    · intro hi
      rcases Finset.mem_map.mp hi with ⟨j, _, hji⟩
      subst i
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
    · intro hi
      have hik := (Finset.mem_filter.mp hi).2
      exact Finset.mem_map.mpr ⟨⟨i.val, hik⟩, Finset.mem_univ _, Fin.ext rfl⟩
  have hc : all.card = k := by
    rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  let left := s.filter (fun i => i.val < k)
  let right := (Finset.univ \ s).filter (fun i => i.val < k)
  have hdisj : Disjoint left right := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have his := (Finset.mem_filter.mp hi).1
    have hins := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).1).2
    exact hins his
  have hunion : left ∪ right = all := by
    apply Finset.ext
    intro i
    change i ∈ s.filter (fun j => j.val < k) ∪
        (Finset.univ \ s).filter (fun j => j.val < k) ↔
      i ∈ (Finset.univ : Finset (Fin n)).filter (fun j => j.val < k)
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    by_cases h : i ∈ s <;> simp [h]
  change left.card + right.card = k
  exact (Finset.card_union_of_disjoint hdisj).symm.trans
    ((congrArg Finset.card hunion).trans hc)

/-- If the hole is not an X, the number of selected X steps strictly
after it is the total X count minus the old strict X-prefix. -/
theorem shuffleFollowingX_card {n : ℕ} (s : Finset (Fin n))
    (d : Fin n) (hd : d ∉ s) :
    (s.filter (fun i => d.val < i.val)).card =
      s.card - shufflePrefixCount s d.val := by
  let left := s.filter (fun i => i.val < d.val)
  let right := s.filter (fun i => d.val < i.val)
  have hdisj : Disjoint left right := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hil := (Finset.mem_filter.mp hi).2
    have hir := (Finset.mem_filter.mp hj).2
    omega
  have hunion : left ∪ right = s := by
    apply Finset.ext
    intro i
    change i ∈ s.filter (fun j => j.val < d.val) ∪
      s.filter (fun j => d.val < j.val) ↔ i ∈ s
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hi
      have hne : i.val ≠ d.val := fun h => hd ((Fin.ext h) ▸ hi)
      by_cases h : i.val < d.val
      · exact Or.inl ⟨hi, h⟩
      · exact Or.inr ⟨hi, by omega⟩
  have hc : left.card + right.card = s.card :=
    (Finset.card_union_of_disjoint hdisj).symm.trans (congrArg Finset.card hunion)
  change right.card = s.card - left.card
  omega

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
