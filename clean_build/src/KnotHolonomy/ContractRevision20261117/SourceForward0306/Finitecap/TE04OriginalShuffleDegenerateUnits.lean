import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE04OriginalProjectedAW

/-! Exact source-only CP027: each original signed shuffle contribution
of a single actual factor degeneracy repeats both coordinates at one
crossing, and vanishes under the original product projection. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.NormalizedProduct
open TE03.PureAW
open KnotHolonomy.Topology.SingularLoopClass

private theorem projected_paired_selector_commonRepeat (X Y : TopCat.{0})
    {m n p q : ℕ} (h : m + 1 = n)
    (a : originalSimplex X p) (b : originalSimplex Y q)
    (f : ⦋n⦌ ⟶ ⦋p⦌) (g : ⦋n⦌ ⟶ ⦋q⦌) (i : Fin n)
    (hf : f.toOrderHom i.castSucc = f.toOrderHom i.succ)
    (hg : g.toOrderHom i.castSucc = g.toOrderHom i.succ) :
    (originalAD07P (actualProduct X Y)).f n
      (originalUnit (actualProduct X Y)
        (pairOriginalSimplex X Y (selectedSimplex X a f) (selectedSimplex Y b g))) = 0 := by
  subst n
  let r := pairOriginalSimplex X Y
    (selectedSimplex X a (SimplexCategory.δ i.succ ≫ f))
    (selectedSimplex Y b (SimplexCategory.δ i.succ ≫ g))
  have he : selectedSimplex (actualProduct X Y) r (SimplexCategory.σ i) =
      pairOriginalSimplex X Y (selectedSimplex X a f) (selectedSimplex Y b g) := by
    unfold r
    simp only [pairOriginalSimplex_select, selectedSimplex_comp,
      ordinal_factor_actualDegeneracy i f hf, ordinal_factor_actualDegeneracy i g hg]
  rw [← he]
  exact actualAD07_projection_kills_selected_degeneracy (actualProduct X Y) m i r

theorem projected_shuffle_left_degenerate_word (X Y : TopCat.{0}) {p q : ℕ}
    (a : originalSimplex X p) (b : originalSimplex Y q) (j : Fin (p + 1))
    (w : ShuffleWord (p + 1) q) :
    (originalAD07P (actualProduct X Y)).f ((p + 1) + q)
      (originalUnit (actualProduct X Y)
        (shuffleSimplex X Y (selectedSimplex X a (SimplexCategory.σ j)) b w)) = 0 := by
  obtain ⟨i, _, h0, h1, hY⟩ := actual_step_crossing_left w j
  let f := shuffleLeft w ≫ SimplexCategory.σ j
  let g := shuffleRight w
  have he0 : (shuffleLeft w).toOrderHom i.castSucc = j.castSucc := Fin.ext h0
  have he1 : (shuffleLeft w).toOrderHom i.succ = j.succ := Fin.ext h1
  have hf : f.toOrderHom i.castSucc = f.toOrderHom i.succ := by
    change (SimplexCategory.σ j).toOrderHom ((shuffleLeft w).toOrderHom i.castSucc) =
      (SimplexCategory.σ j).toOrderHom ((shuffleLeft w).toOrderHom i.succ)
    rw [he0, he1]
    exact originalOrdinalSigma_repeat j
  have hg : g.toOrderHom i.castSucc = g.toOrderHom i.succ := Fin.ext hY.symm
  simpa only [shuffleSimplex, selectedSimplex_comp, f, g] using
    projected_paired_selector_commonRepeat X Y (m := p + q) (by omega) a b f g i hf hg

theorem projected_shuffle_right_degenerate_word (X Y : TopCat.{0}) {p q : ℕ}
    (a : originalSimplex X p) (b : originalSimplex Y q) (j : Fin (q + 1))
    (w : ShuffleWord p (q + 1)) :
    (originalAD07P (actualProduct X Y)).f (p + (q + 1))
      (originalUnit (actualProduct X Y)
        (shuffleSimplex X Y a (selectedSimplex Y b (SimplexCategory.σ j)) w)) = 0 := by
  obtain ⟨i, _, h0, h1, hX⟩ := actual_step_crossing_right w j
  let f := shuffleLeft w
  let g := shuffleRight w ≫ SimplexCategory.σ j
  have hf : f.toOrderHom i.castSucc = f.toOrderHom i.succ := Fin.ext hX.symm
  have he0 : (shuffleRight w).toOrderHom i.castSucc = j.castSucc := Fin.ext h0
  have he1 : (shuffleRight w).toOrderHom i.succ = j.succ := Fin.ext h1
  have hg : g.toOrderHom i.castSucc = g.toOrderHom i.succ := by
    change (SimplexCategory.σ j).toOrderHom ((shuffleRight w).toOrderHom i.castSucc) =
      (SimplexCategory.σ j).toOrderHom ((shuffleRight w).toOrderHom i.succ)
    rw [he0, he1]
    exact originalOrdinalSigma_repeat j
  simpa only [shuffleSimplex, selectedSimplex_comp, f, g] using
    projected_paired_selector_commonRepeat X Y (m := p + q) (by omega) a b f g i hf hg

theorem projected_shuffle_left_degenerate_unit (X Y : TopCat.{0}) {p q : ℕ}
    (a : originalSimplex X p) (b : originalSimplex Y q) (j : Fin (p + 1)) :
    (originalAD07P (actualProduct X Y)).f ((p + 1) + q)
      (shuffleAtUnits X Y (selectedSimplex X a (SimplexCategory.σ j)) b) = 0 := by
  unfold shuffleAtUnits
  simp only [map_sum, map_zsmul]
  apply Finset.sum_eq_zero
  intro w _
  rw [projected_shuffle_left_degenerate_word X Y a b j w, smul_zero]

theorem projected_shuffle_right_degenerate_unit (X Y : TopCat.{0}) {p q : ℕ}
    (a : originalSimplex X p) (b : originalSimplex Y q) (j : Fin (q + 1)) :
    (originalAD07P (actualProduct X Y)).f (p + (q + 1))
      (shuffleAtUnits X Y a (selectedSimplex Y b (SimplexCategory.σ j))) = 0 := by
  unfold shuffleAtUnits
  simp only [map_sum, map_zsmul]
  apply Finset.sum_eq_zero
  intro w _
  rw [projected_shuffle_right_degenerate_word X Y a b j w, smul_zero]

#print axioms projected_shuffle_left_degenerate_unit
#print axioms projected_shuffle_right_degenerate_unit

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.NormalizedProduct
