import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE04OriginalProjectedCut

/-! Source-only CP019: actual normalized AW after signed shuffle on the
whole original total tensor. Only one old cut survives the literal p⊗p. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial BigOperators DirectSum TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.NormalizedProduct
open TE03.PureAW
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass

private theorem projected_cut_zero_unless (X Y : TopCat.{0}) {p q k l : ℕ} (hg : k + l = p + q)
    (a : originalSimplex X p) (b : originalSimplex Y q) (w : ShuffleWord p q)
    (hbad : ¬(k = p ∧ w = positiveCutWord p q)) :
    originalTensorPBlock X Y k l (productFaceTensor X Y (shuffleSimplex X Y a b w)
      (awFrontInGrade k l hg) (awBackInGrade k l hg)) = 0 := by
  classical
  by_cases hf : ∀ i : Fin (p + q), i.val < k → i ∈ w.val
  · by_cases hb : ∀ i : Fin (p + q), k ≤ i.val → i ∉ w.val
    · exact (hbad (cut_survivor_unique (by omega) w hf hb)).elim
    · push_neg at hb
      obtain ⟨i, hi, hw⟩ := hb
      exact projected_cut_zero_of_lateX X Y hg a b w i hi hw
  · push_neg at hf
    obtain ⟨i, hi, hw⟩ := hf
    exact projected_cut_zero_of_earlyY X Y hg a b w i hi hw

theorem awBidegreeAtGrade_original_unit (X Y : TopCat.{0}) {n : ℕ}
    (c : Bidegree n) (s : originalSimplex (actualProduct X Y) n) :
    awBidegreeAtGrade X Y n c (originalUnit (actualProduct X Y) s) =
      productFaceTensor X Y s (awFrontInGrade c.1.1 c.1.2 c.property)
        (awBackInGrade c.1.1 c.1.2 c.property) := by
  have he : awBidegreeAtGrade X Y n c =
      awBidegreeFrom X Y (awFrontInGrade c.1.1 c.1.2 c.property)
        (awBackInGrade c.1.1 c.1.2 c.property) :=
    awBidegreeFrom_eqToHom_grade X Y c.1.1 c.1.2 c.property
  rw [he]
  exact (congrArg (fun f : rationalCoefficient ⟶ awTarget X Y c.1.1 c.1.2 =>
    f (ULift.up (1 : ℚ))) (awBidegreeFrom_on_generator X Y _ _ s)).trans (fromCoefficient_one _)

private theorem actual_projected_AS_on_unit_pair (X Y : TopCat.{0}) (p q : ℕ)
    (a : originalSimplex X p) (b : originalSimplex Y q) :
    let z := awTotalInclusion X Y (p + q) ⟨(p, q), rfl⟩
      (originalUnit X a ⊗ₜ[ℚ] originalUnit Y b)
    originalTensorPTotal X Y (p + q)
      (awTotalMap X Y (p + q) (shuffleTotalMap X Y (p + q) z)) =
        originalTensorPTotal X Y (p + q) z := by
  classical
  let d : Bidegree (p + q) := ⟨(p, q), rfl⟩
  let u := originalUnit X a ⊗ₜ[ℚ] originalUnit Y b
  let z := awTotalInclusion X Y (p + q) d u
  have hs := shuffleTotalMap_original_units X Y p q a b
  change shuffleTotalMap X Y (p + q) z = shuffleAtUnits X Y a b at hs
  change originalTensorPTotal X Y (p + q)
    (awTotalMap X Y (p + q) (shuffleTotalMap X Y (p + q) z)) =
      originalTensorPTotal X Y (p + q) z
  apply DFinsupp.ext
  intro c
  change awTotalComponent X Y (p + q) c (originalTensorPTotal X Y (p + q)
    (awTotalMap X Y (p + q) (shuffleTotalMap X Y (p + q) z))) =
      awTotalComponent X Y (p + q) c (originalTensorPTotal X Y (p + q) z)
  rw [originalTensorPTotal_component, awTotalMap_component, hs]
  unfold shuffleAtUnits
  simp only [map_sum, map_zsmul]
  have hu (c' : Bidegree (p + q)) (w : ShuffleWord p q) :
      awBidegreeAtGrade X Y (p + q) c'
        (originalUnit (actualProduct X Y) (shuffleSimplex X Y a b w)) =
      productFaceTensor X Y (shuffleSimplex X Y a b w)
        (awFrontInGrade c'.1.1 c'.1.2 c'.property)
        (awBackInGrade c'.1.1 c'.1.2 c'.property) :=
    awBidegreeAtGrade_original_unit X Y c' (shuffleSimplex X Y a b w)
  by_cases hc : c = d
  · subst c
    rw [show z = awTotalInclusion X Y (p + q) d u from rfl,
      originalTensorPTotal_inclusion, awTotalComponent_inclusion_same]
    rw [Finset.sum_eq_single (positiveCutWord p q)]
    · rw [hu d (positiveCutWord p q)]
      exact projected_positive_cut X Y a b
    · intro w _ hw
      rw [hu d w, projected_cut_zero_unless X Y d.property a b w (fun h => hw h.2), smul_zero]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · rw [show z = awTotalInclusion X Y (p + q) d u from rfl,
      originalTensorPTotal_inclusion, awTotalComponent_inclusion_other X Y _ d c (Ne.symm hc)]
    apply Finset.sum_eq_zero
    intro w _
    have hLeft : c.1.1 ≠ p := by
      intro h
      have hc0 := c.property
      have h' : c.1.2 = q := by omega
      exact hc (Subtype.ext (Prod.ext h h'))
    rw [hu c w, projected_cut_zero_unless X Y c.property a b w (fun h => hLeft h.1), smul_zero]

theorem actual_AS_preserves_original_tensor_projection (X Y : TopCat.{0}) :
    actualShuffleChainMap X Y ≫ actualAWChainMap X Y ≫ originalTensorP X Y =
      originalTensorP X Y := by
  apply HomologicalComplex.Hom.ext
  funext n
  change ((shuffleTotalMap X Y n ≫ awTotalMap X Y n) ≫ originalTensorPTotal X Y n) =
    originalTensorPTotal X Y n
  apply ModuleCat.hom_ext
  apply DirectSum.linearMap_ext ℚ
  intro c
  let f : awTarget X Y c.1.1 c.1.2 ⟶ awTotal X Y n := ModuleCat.ofHom
    (((shuffleTotalMap X Y n ≫ awTotalMap X Y n) ≫ originalTensorPTotal X Y n).hom.comp
       (awTotalInclusion X Y n c))
  let g : awTarget X Y c.1.1 c.1.2 ⟶ awTotal X Y n := ModuleCat.ofHom
    ((originalTensorPTotal X Y n).hom.comp (awTotalInclusion X Y n c))
  have h : f = g := by
    apply shuffleOriginalTensorHom_ext_units
    intro a b
    rcases c with ⟨⟨p, q⟩, hc⟩
    change p + q = n at hc
    subst n
    exact actual_projected_AS_on_unit_pair X Y p q a b
  exact congrArg (fun M : awTarget X Y c.1.1 c.1.2 ⟶ awTotal X Y n => M.hom) h

#print axioms actual_AS_preserves_original_tensor_projection

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.NormalizedProduct
