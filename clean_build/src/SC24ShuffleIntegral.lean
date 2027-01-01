import SC24ShuffleEuclidean

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
open Set MeasureTheory
open scoped BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24.Euclidean
open Universal SC22R1

theorem perm22_order (i : Fin 6) :
    IF03.IsOrderShuffle 4 (IF03.blockOrder 2 2) (perm22 i) := by
  fin_cases i <;> decide

theorem path_maps_mem (i : Fin 6) (y : IF01.Coordinates 4)
    (hy : y ∈ IF01.coordinateSimplex 4) :
    pathLeft (steps22 i) y ∈ IF01.coordinateSimplex 2 ∧
      pathRight (steps22 i) y ∈ IF01.coordinateSimplex 2 := by
  have h := IF03.productShuffleMap_mem 2 2 (perm22 (reverseShuffle22 i))
    (perm22_order (reverseShuffle22 i)) (fun j => y (reverse4 j))
    ((IF03.simplex_permute_mem_iff 4 reverse4 y).2 hy)
  have he := path_maps_if03 i y
  have hL := congrArg Prod.fst he
  have hR := congrArg Prod.snd he
  dsimp only at hL hR
  rw [hL,hR]
  exact ⟨(IF03.simplex_permute_mem_iff 2 reverse2 _).2 h.1,
    (IF03.simplex_permute_mem_iff 2 reverse2 _).2 h.2⟩

def reversedProductIntegrand (a b : IF01.Coordinates 2 → ℂ)
    (σ : Equiv.Perm (Fin 4)) (y : IF01.Coordinates 4) : ℂ :=
  a (fun k => (IF03.productShuffleMap 2 2 σ y).1 (reverse2 k)) *
    b (fun k => (IF03.productShuffleMap 2 2 σ y).2 (reverse2 k))

theorem path_integral_if03 (a b : IF01.Coordinates 2 → ℂ) (i : Fin 6) :
    (∫ y in IF01.coordinateSimplex 4,
      a (pathLeft (steps22 i) y) * b (pathRight (steps22 i) y)) =
        ∫ y in IF01.coordinateSimplex 4,
          reversedProductIntegrand a b (perm22 (reverseShuffle22 i)) y := by
  calc
    _ = ∫ y in IF01.coordinateSimplex 4,
        reversedProductIntegrand a b (perm22 (reverseShuffle22 i)) (fun j => y (reverse4 j)) := by
      apply integral_congr_ae
      filter_upwards [] with y
      have h := path_maps_if03 i y
      exact congrArg (fun z : IF01.Coordinates 2 × IF01.Coordinates 2 => a z.1 * b z.2) h
    _ = _ := IF03.simplex_permute_integral 4 reverse4 _

theorem path_scalar_product_integral (a b : IF01.Coordinates 2 → ℂ)
    (ha : Continuous a) (hb : Continuous b) :
    (∑ i : Fin 6, ∫ y in IF01.coordinateSimplex 4,
      a (pathLeft (steps22 i) y) * b (pathRight (steps22 i) y)) =
        (∫ z in IF01.coordinateSimplex 2, a z) *
          (∫ z in IF01.coordinateSimplex 2, b z) := by
  have hr : Continuous (fun z : IF01.Coordinates 2 => fun k => z (reverse2 k)) := by fun_prop
  have hi := IF03.product_simplex_shuffle_integral 2 2
    (fun z => a (fun k => z (reverse2 k))) (fun z => b (fun k => z (reverse2 k)))
    (ha.comp hr) (hb.comp hr)
  rw [IF03.simplex_permute_integral, IF03.simplex_permute_integral] at hi
  let f : Equiv.Perm (Fin 4) → ℂ := fun σ =>
    ∫ y in IF01.coordinateSimplex 4, reversedProductIntegrand a b σ y
  have hsum :
      (∑ j : Fin (Fintype.card (Equiv.Perm (Fin 4))),
        if IF03.IsOrderShuffle 4 (IF03.blockOrder 2 2)
          ((Fintype.equivFin (Equiv.Perm (Fin 4))).symm j)
        then f ((Fintype.equivFin (Equiv.Perm (Fin 4))).symm j) else 0) =
          ∑ i : Fin 6, f (perm22 i) := by
    calc
      _ = ∑ σ : Equiv.Perm (Fin 4),
          if IF03.IsOrderShuffle 4 (IF03.blockOrder 2 2) σ then f σ else 0 :=
        Equiv.sum_comp (Fintype.equivFin (Equiv.Perm (Fin 4))).symm _
      _ = ∑ σ ∈ Finset.univ.filter (IF03.IsOrderShuffle 4 (IF03.blockOrder 2 2)), f σ := by
        rw [Finset.sum_filter]
      _ = _ := by
        rw [perm22_all, Finset.sum_image]
        intro i _ j _ h
        exact perm22_injective h
  have hi' : (∫ z in IF01.coordinateSimplex 2, a z) *
      (∫ z in IF01.coordinateSimplex 2, b z) = ∑ i : Fin 6, f (perm22 i) := by
    refine hi.trans (Eq.trans ?_ hsum)
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : IF03.IsOrderShuffle 4 (IF03.blockOrder 2 2)
      ((Fintype.equivFin (Equiv.Perm (Fin 4))).symm j)
    · rw [if_pos h, if_pos h]
      rfl
    · rw [if_neg h, if_neg h]
  calc
    _ = ∑ i : Fin 6, f (perm22 (reverseShuffle22 i)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact path_integral_if03 a b i
    _ = ∑ i : Fin 6, f (perm22 i) := Equiv.sum_comp reverseShuffle22 (fun i => f (perm22 i))
    _ = _ := hi'.symm

/-- Scalar positivity and normalization give a continuous retraction of
all Euclidean coordinates to the same closed standard simplex. -/
def simplexRetract (k : ℕ) (z : IF01.Coordinates k) : IF01.Coordinates k :=
  fun i => max 0 (z i) / max 1 (∑ j : Fin k, max 0 (z j))

theorem simplexRetract_continuous (k : ℕ) : Continuous (simplexRetract k) := by
  have hs : Continuous (fun z : IF01.Coordinates k => ∑ j : Fin k, max 0 (z j)) :=
    continuous_finset_sum _ (fun j _ => continuous_const.max (continuous_apply j))
  apply continuous_pi
  intro i
  exact (continuous_const.max (continuous_apply i)).div (continuous_const.max hs)
    (fun z => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))

theorem simplexRetract_mem (k : ℕ) (z : IF01.Coordinates k) :
    simplexRetract k z ∈ IF01.coordinateSimplex k := by
  have hd : 0 < max 1 (∑ j : Fin k, max 0 (z j)) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  constructor
  · intro i
    exact div_nonneg (le_max_left _ _) hd.le
  · change (∑ i : Fin k, max 0 (z i) / max 1 (∑ j : Fin k, max 0 (z j))) ≤ 1
    rw [← Finset.sum_div]
    exact (div_le_one hd).2 (le_max_right _ _)

theorem simplexRetract_eq (k : ℕ) (z : IF01.Coordinates k)
    (hz : z ∈ IF01.coordinateSimplex k) : simplexRetract k z = z := by
  have h : ∀ i : Fin k, max 0 (z i) = z i := fun i => max_eq_right (hz.1 i)
  ext i
  change max 0 (z i) / max 1 (∑ j : Fin k, max 0 (z j)) = z i
  simp only [h, max_eq_left hz.2, div_one]

theorem continuous_simplex_extension {E : Type*} [TopologicalSpace E] (k : ℕ)
    (a : IF01.Coordinates k → E) (ha : ContinuousOn a (IF01.coordinateSimplex k)) :
    Continuous (fun z => a (simplexRetract k z)) :=
  ha.comp_continuous (simplexRetract_continuous k) (simplexRetract_mem k)

theorem path_scalar_product_integral_on (a b : IF01.Coordinates 2 → ℂ)
    (ha : ContinuousOn a (IF01.coordinateSimplex 2))
    (hb : ContinuousOn b (IF01.coordinateSimplex 2)) :
    (∑ i : Fin 6, ∫ y in IF01.coordinateSimplex 4,
      a (pathLeft (steps22 i) y) * b (pathRight (steps22 i) y)) =
        (∫ z in IF01.coordinateSimplex 2, a z) *
          (∫ z in IF01.coordinateSimplex 2, b z) := by
  have hi := path_scalar_product_integral (fun z => a (simplexRetract 2 z))
    (fun z => b (simplexRetract 2 z))
    (continuous_simplex_extension 2 a ha) (continuous_simplex_extension 2 b hb)
  have ha' : (∫ z in IF01.coordinateSimplex 2, a (simplexRetract 2 z)) =
      ∫ z in IF01.coordinateSimplex 2, a z := by
    apply setIntegral_congr_fun (IF01.coordinateSimplex_isCompact 2).measurableSet
    intro z hz
    dsimp only
    rw [simplexRetract_eq 2 z hz]
  have hb' : (∫ z in IF01.coordinateSimplex 2, b (simplexRetract 2 z)) =
      ∫ z in IF01.coordinateSimplex 2, b z := by
    apply setIntegral_congr_fun (IF01.coordinateSimplex_isCompact 2).measurableSet
    intro z hz
    dsimp only
    rw [simplexRetract_eq 2 z hz]
  rw [ha',hb'] at hi
  rw [← hi]
  apply Finset.sum_congr rfl
  intro i _
  apply setIntegral_congr_fun (IF01.coordinateSimplex_isCompact 4).measurableSet
  intro z hz
  dsimp only
  rw [simplexRetract_eq 2 _ (path_maps_mem i z hz).1,
    simplexRetract_eq 2 _ (path_maps_mem i z hz).2]

def pathForm22
    (a b : IF01.Coordinates 2 → (IF01.Coordinates 2) [⋀^Fin 2]→L[ℝ] ℂ)
    (A : List ℕ) (z : IF01.Coordinates 4) :
    (IF01.Coordinates 4) [⋀^Fin 4]→L[ℝ] ℂ :=
  SC03.complexWedge₂₂
    ((a (pathLeft A z)).compContinuousLinearMap (pathLeft A))
    ((b (pathRight A z)).compContinuousLinearMap (pathRight A))

theorem pathForm22_signed_integral
    (a b : IF01.Coordinates 2 → (IF01.Coordinates 2) [⋀^Fin 2]→L[ℝ] ℂ) (i : Fin 6) :
    shuffleSign (steps22 i) • coefficientIntegral 4 (pathForm22 a b (steps22 i)) =
      ∫ z in IF01.coordinateSimplex 4,
        a (pathLeft (steps22 i) z) (Pi.basisFun ℝ (Fin 2)) *
          b (pathRight (steps22 i) z) (Pi.basisFun ℝ (Fin 2)) := by
  unfold coefficientIntegral
  simp only [zsmul_eq_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  change _ * SC03.complexWedge₂₂ _ _ _ = _
  rw [path_wedge_coefficient]
  fin_cases i <;> norm_num [steps22,shuffleSign]

/-- Actual 2-by-2 product integral for the original six monotone
Alexander–Whitney cells, valid for forms only continuous on the closed
simplices. -/
theorem path_forms_shuffle_integral22
    (a b : IF01.Coordinates 2 → (IF01.Coordinates 2) [⋀^Fin 2]→L[ℝ] ℂ)
    (ha : ContinuousOn a (IF01.coordinateSimplex 2))
    (hb : ContinuousOn b (IF01.coordinateSimplex 2)) :
    (∑ i : Fin 6, shuffleSign (steps22 i) • coefficientIntegral 4
      (pathForm22 a b (steps22 i))) = coefficientIntegral 2 a * coefficientIntegral 2 b := by
  simp_rw [pathForm22_signed_integral]
  exact path_scalar_product_integral_on _ _ (ha.eval_const _) (hb.eval_const _)

theorem original_subset_forms_shuffle_integral22
    (a b : IF01.Coordinates 2 → (IF01.Coordinates 2) [⋀^Fin 2]→L[ℝ] ℂ)
    (ha : ContinuousOn a (IF01.coordinateSimplex 2))
    (hb : ContinuousOn b (IF01.coordinateSimplex 2)) :
    (((subsets 4).filter (fun A => A.length = 2)).map (fun A =>
      shuffleSign A • coefficientIntegral 4 (pathForm22 a b A))).sum =
        coefficientIntegral 2 a * coefficientIntegral 2 b := by
  rw [steps22_list, List.map_ofFn, List.sum_ofFn]
  exact path_forms_shuffle_integral22 a b ha hb

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24.Euclidean
