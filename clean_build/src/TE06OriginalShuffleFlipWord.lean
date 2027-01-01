import TE06OriginalShuffleFlipParity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped BigOperators Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW

private def swappedPositions (p q : ℕ) : Fin (p+q) ≃ Fin (q+p) :=
  finCongr (Nat.add_comm p q)

private theorem swappedPositions_val (p q : ℕ) (i : Fin (p+q)) :
    (swappedPositions p q i).val = i.val := rfl

private theorem swappedPositions_twice (p q : ℕ) (i : Fin (p+q)) :
    swappedPositions q p (swappedPositions p q i) = i := by
  apply Fin.ext
  rw [swappedPositions_val, swappedPositions_val]

def originalSwappedWord {p q : ℕ} (w : ShuffleWord p q) : ShuffleWord q p :=
  ⟨(shuffleYPositions w).map (swappedPositions p q).toEmbedding, by
    rw [Finset.card_map, shuffleYPositions_card]⟩

private theorem mem_image_of_original_swap {p q : ℕ}
    (A : Finset (Fin (p+q))) (i : Fin (p+q)) :
    swappedPositions p q i ∈ A.map (swappedPositions p q).toEmbedding ↔ i ∈ A := by
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, (swappedPositions p q).injective.eq_iff]
  exact ⟨fun ⟨j,h,hj⟩ => hj ▸ h, fun h => ⟨i,h,rfl⟩⟩

private theorem originalSwappedWord_Y {p q : ℕ} (w : ShuffleWord p q) :
    shuffleYPositions (originalSwappedWord w) = w.val.map (swappedPositions p q).toEmbedding := by
  apply Finset.ext
  intro k
  obtain ⟨i,rfl⟩ := (swappedPositions p q).surjective k
  change swappedPositions p q i ∈ Finset.univ \ (shuffleYPositions w).map (swappedPositions p q).toEmbedding ↔
    swappedPositions p q i ∈ w.val.map (swappedPositions p q).toEmbedding
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_image_of_original_swap]
  simp [shuffleYPositions]

private theorem swapped_prefix_count {p q : ℕ} (A : Finset (Fin (p+q))) (k : ℕ) :
    shufflePrefixCount (A.map (swappedPositions p q).toEmbedding) k =
      shufflePrefixCount A k := by
  have he :
      (A.map (swappedPositions p q).toEmbedding).filter (fun i => i.val < k) =
        (A.filter (fun i => i.val < k)).map (swappedPositions p q).toEmbedding := by
    apply Finset.ext
    intro v
    obtain ⟨i,rfl⟩ := (swappedPositions p q).surjective v
    simp only [Finset.mem_filter, mem_image_of_original_swap, swappedPositions_val]
  unfold shufflePrefixCount
  rw [he, Finset.card_map]

/-- Actual identity-on-vertices transport between the two equal total degrees. -/
def originalSwapDegree (p q : ℕ) : ⦋p+q⦌ ⟶ ⦋q+p⦌ :=
  SimplexCategory.mkHom
    ⟨fun j => ⟨j.val, by have h := j.isLt; omega⟩,
      fun _ _ h => h⟩

theorem originalSwappedWord_left {p q : ℕ} (w : ShuffleWord p q) :
    originalSwapDegree p q ≫ shuffleLeft (originalSwappedWord w) = shuffleRight w := by
  apply SimplexCategory.Hom.ext
  ext j
  change shufflePrefixCount ((shuffleYPositions w).map (swappedPositions p q).toEmbedding) j.val =
    shufflePrefixCount (shuffleYPositions w) j.val
  exact swapped_prefix_count (shuffleYPositions w) j.val

theorem originalSwappedWord_right {p q : ℕ} (w : ShuffleWord p q) :
    originalSwapDegree p q ≫ shuffleRight (originalSwappedWord w) = shuffleLeft w := by
  apply SimplexCategory.Hom.ext
  ext j
  change shufflePrefixCount (shuffleYPositions (originalSwappedWord w)) j.val =
    shufflePrefixCount w.val j.val
  rw [originalSwappedWord_Y, swapped_prefix_count]

theorem originalSwappedWord_inversions {p q : ℕ} (w : ShuffleWord p q) :
    shuffleInversions (originalSwappedWord w) = originalOppositeInversions w := by
  unfold shuffleInversions originalOppositeInversions
  rw [originalSwappedWord_Y]
  change (∑ j ∈ (shuffleYPositions w).map (swappedPositions p q).toEmbedding,
      shufflePrefixCount (w.val.map (swappedPositions p q).toEmbedding) j.val) = _
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, swappedPositions_val, swapped_prefix_count]

theorem originalSwappedWord_sign {p q : ℕ} (w : ShuffleWord p q) :
    shuffleSign (originalSwappedWord w) = (-1 : ℤ)^(p*q) * shuffleSign w := by
  unfold shuffleSign at ⊢
  rw [originalSwappedWord_inversions]
  exact original_shuffle_flip_sign w

theorem originalSwappedWord_twice {p q : ℕ} (w : ShuffleWord p q) :
    originalSwappedWord (originalSwappedWord w) = w := by
  apply Subtype.ext
  change (shuffleYPositions (originalSwappedWord w)).map (swappedPositions q p).toEmbedding = w.val
  rw [originalSwappedWord_Y, Finset.map_map]
  apply Finset.ext
  intro i
  have he (j : Fin (p+q)) : ((swappedPositions p q).toEmbedding.trans
      (swappedPositions q p).toEmbedding) j = j := swappedPositions_twice p q j
  simp only [Finset.mem_map, he]
  exact ⟨fun ⟨j,h,hj⟩ => hj ▸ h, fun h => ⟨i,h,rfl⟩⟩

def originalSwapWordEquiv (p q : ℕ) : ShuffleWord p q ≃ ShuffleWord q p where
  toFun := originalSwappedWord
  invFun := originalSwappedWord
  left_inv := originalSwappedWord_twice
  right_inv := originalSwappedWord_twice

#print axioms originalSwappedWord_left
#print axioms originalSwappedWord_right
#print axioms originalSwappedWord_inversions
#print axioms originalSwappedWord_sign
#print axioms originalSwapWordEquiv

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
