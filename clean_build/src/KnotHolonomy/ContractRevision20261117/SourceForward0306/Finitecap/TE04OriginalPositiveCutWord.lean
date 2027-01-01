import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE04OriginalRepeatedOrdinal

/-! Source-only exact normalized-cut combinatorial positive survivor.
The missing-term branch is the actual repeated ordinal σ seam, not an
augmentation or abstract quasi-isomorphism. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.NormalizedProduct
open TE03.PureAW

def initialSteps (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i.val < k)

@[simp] theorem mem_initialSteps {n k : ℕ} (i : Fin n) :
    i ∈ initialSteps n k ↔ i.val < k := by
  simp [initialSteps]

theorem initialSteps_card {n k : ℕ} (h : k ≤ n) : (initialSteps n k).card = k := by
  let e : Fin k ↪ Fin n :=
    ⟨fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩,
      fun _ _ h' => Fin.ext (congrArg (fun t : Fin n => t.val) h')⟩
  have he : (Finset.univ : Finset (Fin k)).map e = initialSteps n k := by
    apply Finset.ext
    intro i
    rw [mem_initialSteps, Finset.mem_map]
    constructor
    · rintro ⟨a, _, rfl⟩
      exact a.isLt
    · intro hi
      exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
  rw [← he, Finset.card_map, Finset.card_univ, Fintype.card_fin]

def positiveCutWord (p q : ℕ) : ShuffleWord p q :=
  ⟨initialSteps (p + q) p, initialSteps_card (Nat.le_add_right p q)⟩

/-- A word surviving both initial-X and final-Y tests has the only
correct cut and word, including p=0,q=0 and both endpoints. -/
theorem cut_survivor_unique {p q k : ℕ} (hk : k ≤ p + q) (w : ShuffleWord p q)
    (hBefore : ∀ i : Fin (p + q), i.val < k → i ∈ w.val)
    (hAfter : ∀ i : Fin (p + q), k ≤ i.val → i ∉ w.val) :
    k = p ∧ w = positiveCutWord p q := by
  have hs : w.val = initialSteps (p + q) k := by
    apply Finset.ext
    intro i
    rw [mem_initialSteps]
    constructor
    · intro hw
      exact Nat.lt_of_not_ge (fun h => hAfter i h hw)
    · exact hBefore i
  have hkp : k = p := by
    have h := congrArg Finset.card hs
    rw [w.property, initialSteps_card hk] at h
    exact h.symm
  refine ⟨hkp, Subtype.ext ?_⟩
  simpa [positiveCutWord, hkp] using hs

theorem positiveCutWord_sign (p q : ℕ) : shuffleSign (positiveCutWord p q) = 1 := by
  have h : shuffleInversions (positiveCutWord p q) = 0 := by
    unfold shuffleInversions
    apply Finset.sum_eq_zero
    intro i hi
    have hip : i.val < p := (mem_initialSteps i).mp hi
    unfold shufflePrefixCount
    have hEmpty :
        (shuffleYPositions (positiveCutWord p q)).filter (fun j => j.val < i.val) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjY, hji⟩
      apply (Finset.mem_sdiff.mp hjY).2
      exact (mem_initialSteps j).mpr (hji.trans hip)
    rw [hEmpty, Finset.card_empty]
  simp [shuffleSign, h]

private theorem positiveCutWord_prefix_ge {p q k : ℕ} (h : p ≤ k) :
    shufflePrefixCount (positiveCutWord p q).val k = p := by
  have hFilter :
      (positiveCutWord p q).val.filter (fun i => i.val < k) = (positiveCutWord p q).val := by
    apply Finset.filter_eq_self.mpr
    intro i hi
    exact Nat.lt_of_lt_of_le ((mem_initialSteps i).mp hi) h
  change ((positiveCutWord p q).val.filter (fun i => i.val < k)).card = p
  rw [hFilter]
  exact (positiveCutWord p q).property

private theorem positiveCutWord_prefix_le {p q k : ℕ} (h : k ≤ p) :
    shufflePrefixCount (positiveCutWord p q).val k = k := by
  have hFilter :
      (positiveCutWord p q).val.filter (fun i => i.val < k) = initialSteps (p + q) k := by
    apply Finset.ext
    intro i
    simp only [Finset.mem_filter, positiveCutWord, mem_initialSteps]
    exact ⟨And.right, fun h' => ⟨Nat.lt_of_lt_of_le h' h, h'⟩⟩
  change ((positiveCutWord p q).val.filter (fun i => i.val < k)).card = k
  rw [hFilter, initialSteps_card (h.trans (Nat.le_add_right p q))]

/-- The genuine TE03 front and back selectors are identities at the
sole positive term, without changing the unnormalized factor units. -/
theorem positiveCutWord_front (p q : ℕ) :
    awFront p q ≫ shuffleLeft (positiveCutWord p q) = 𝟙 ⦋p⦌ := by
  apply SimplexCategory.Hom.ext
  ext j
  change shufflePrefixCount (positiveCutWord p q).val j.val = j.val
  exact positiveCutWord_prefix_le (Nat.le_of_lt_succ j.isLt)

theorem positiveCutWord_back (p q : ℕ) :
    awBack p q ≫ shuffleRight (positiveCutWord p q) = 𝟙 ⦋q⦌ := by
  apply SimplexCategory.Hom.ext
  ext j
  change shufflePrefixCount (shuffleYPositions (positiveCutWord p q)) (p + j.val) = j.val
  have hbound : p + j.val ≤ p + q := Nat.add_le_add_left (Nat.le_of_lt_succ j.isLt) p
  have h := shufflePrefixCount_add_compl (positiveCutWord p q).val (p + j.val) hbound
  rw [positiveCutWord_prefix_ge (Nat.le_add_right p j.val)] at h
  change p + shufflePrefixCount (shuffleYPositions (positiveCutWord p q)) (p + j.val) = p + j.val at h
  omega

#print axioms cut_survivor_unique
#print axioms positiveCutWord_sign
#print axioms positiveCutWord_front
#print axioms positiveCutWord_back

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.NormalizedProduct
