import SC24ShuffleAllPaths

/-! Scalar product integration for finite enumerations of the original
order shuffles, with arbitrary source and block coordinate permutations. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
open Set MeasureTheory
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24.Euclidean
open Universal SC22R1

section General
variable {J : Type*} [DecidableEq J]
variable (p q : ℕ) (S : Finset J) (σ : J → Equiv.Perm (Fin (p+q)))
variable (hAll : Finset.univ.filter (IF03.IsOrderShuffle (p+q) (IF03.blockOrder p q)) = S.image σ)
variable (hInj : Set.InjOn σ (S : Set J))
variable (α : Equiv.Perm (Fin p)) (β : Equiv.Perm (Fin q)) (ρ : Equiv.Perm (Fin (p+q)))
variable (L : J → IF01.Coordinates (p+q) → IF01.Coordinates p)
variable (R : J → IF01.Coordinates (p+q) → IF01.Coordinates q)
variable (hmap : ∀ i ∈ S, ∀ y,
  (L i y, R i y) =
    (fun k => (IF03.productShuffleMap p q (σ i) (fun j => y (ρ j))).1 (α k),
     fun k => (IF03.productShuffleMap p q (σ i) (fun j => y (ρ j))).2 (β k)))

include hAll hInj hmap in
theorem selected_path_scalar_integral (a : IF01.Coordinates p → ℂ)
    (b : IF01.Coordinates q → ℂ) (ha : Continuous a) (hb : Continuous b) :
    (∑ i ∈ S, ∫ y in IF01.coordinateSimplex (p+q), a (L i y) * b (R i y)) =
      (∫ y in IF01.coordinateSimplex p, a y) * (∫ y in IF01.coordinateSimplex q, b y) := by
  have hα : Continuous (fun y : IF01.Coordinates p => fun k => y (α k)) := by fun_prop
  have hβ : Continuous (fun y : IF01.Coordinates q => fun k => y (β k)) := by fun_prop
  have hi := IF03.product_simplex_shuffle_integral p q
    (fun y => a (fun k => y (α k))) (fun y => b (fun k => y (β k)))
    (ha.comp hα) (hb.comp hβ)
  rw [IF03.simplex_permute_integral, IF03.simplex_permute_integral] at hi
  let F : Equiv.Perm (Fin (p+q)) → ℂ := fun τ =>
    ∫ y in IF01.coordinateSimplex (p+q),
      a (fun k => (IF03.productShuffleMap p q τ y).1 (α k)) *
        b (fun k => (IF03.productShuffleMap p q τ y).2 (β k))
  have hsum :
      (∑ j : Fin (Fintype.card (Equiv.Perm (Fin (p+q)))),
        if IF03.IsOrderShuffle (p+q) (IF03.blockOrder p q)
          ((Fintype.equivFin (Equiv.Perm (Fin (p+q)))).symm j)
        then F ((Fintype.equivFin (Equiv.Perm (Fin (p+q)))).symm j) else 0) =
          ∑ i ∈ S, F (σ i) := by
    calc
      _ = ∑ τ : Equiv.Perm (Fin (p+q)),
          if IF03.IsOrderShuffle (p+q) (IF03.blockOrder p q) τ then F τ else 0 :=
        Equiv.sum_comp (Fintype.equivFin (Equiv.Perm (Fin (p+q)))).symm _
      _ = ∑ τ ∈ Finset.univ.filter (IF03.IsOrderShuffle (p+q) (IF03.blockOrder p q)), F τ := by
        rw [Finset.sum_filter]
      _ = _ := by
        rw [hAll, Finset.sum_image]
        intro i hi j hj h
        exact hInj hi hj h
  have hi' : (∫ y in IF01.coordinateSimplex p, a y) *
      (∫ y in IF01.coordinateSimplex q, b y) = ∑ i ∈ S, F (σ i) := by
    refine hi.trans (Eq.trans ?_ hsum)
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : IF03.IsOrderShuffle (p+q) (IF03.blockOrder p q)
      ((Fintype.equivFin (Equiv.Perm (Fin (p+q)))).symm j)
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  refine (Finset.sum_congr rfl (fun i hiS => ?_)).trans hi'.symm
  calc
    _ = ∫ y in IF01.coordinateSimplex (p+q),
        a (fun k => (IF03.productShuffleMap p q (σ i) (fun j => y (ρ j))).1 (α k)) *
          b (fun k => (IF03.productShuffleMap p q (σ i) (fun j => y (ρ j))).2 (β k)) := by
      apply integral_congr_ae
      filter_upwards [] with y
      exact congrArg (fun z : IF01.Coordinates p × IF01.Coordinates q => a z.1 * b z.2)
        (hmap i hiS y)
    _ = F (σ i) := IF03.simplex_permute_integral (p+q) ρ
      (fun y => a (fun k => (IF03.productShuffleMap p q (σ i) y).1 (α k)) *
        b (fun k => (IF03.productShuffleMap p q (σ i) y).2 (β k)))

include hAll hmap in
theorem selected_path_maps_mem (i : J) (hi : i ∈ S) (y : IF01.Coordinates (p+q))
    (hy : y ∈ IF01.coordinateSimplex (p+q)) :
    L i y ∈ IF01.coordinateSimplex p ∧ R i y ∈ IF01.coordinateSimplex q := by
  have hσ : IF03.IsOrderShuffle (p+q) (IF03.blockOrder p q) (σ i) := by
    have hm : σ i ∈ S.image σ := Finset.mem_image.mpr ⟨i,hi,rfl⟩
    rw [← hAll] at hm
    exact (Finset.mem_filter.mp hm).2
  have hm := IF03.productShuffleMap_mem p q (σ i) hσ (fun j => y (ρ j))
    ((IF03.simplex_permute_mem_iff (p+q) ρ y).2 hy)
  have he := hmap i hi y
  have hL := congrArg Prod.fst he
  have hR := congrArg Prod.snd he
  dsimp only at hL hR
  rw [hL,hR]
  exact ⟨(IF03.simplex_permute_mem_iff p α _).2 hm.1,
    (IF03.simplex_permute_mem_iff q β _).2 hm.2⟩

include hAll hInj hmap in
theorem selected_path_scalar_integral_on (a : IF01.Coordinates p → ℂ)
    (b : IF01.Coordinates q → ℂ) (ha : ContinuousOn a (IF01.coordinateSimplex p))
    (hb : ContinuousOn b (IF01.coordinateSimplex q)) :
    (∑ i ∈ S, ∫ y in IF01.coordinateSimplex (p+q), a (L i y) * b (R i y)) =
      (∫ y in IF01.coordinateSimplex p, a y) * (∫ y in IF01.coordinateSimplex q, b y) := by
  have hi := selected_path_scalar_integral p q S σ hAll hInj α β ρ L R hmap
    (fun y => a (simplexRetract p y)) (fun y => b (simplexRetract q y))
    (continuous_simplex_extension p a ha) (continuous_simplex_extension q b hb)
  have ha' : (∫ y in IF01.coordinateSimplex p, a (simplexRetract p y)) =
      ∫ y in IF01.coordinateSimplex p, a y := by
    apply setIntegral_congr_fun (IF01.coordinateSimplex_isCompact p).measurableSet
    intro y hy
    dsimp only
    rw [simplexRetract_eq p y hy]
  have hb' : (∫ y in IF01.coordinateSimplex q, b (simplexRetract q y)) =
      ∫ y in IF01.coordinateSimplex q, b y := by
    apply setIntegral_congr_fun (IF01.coordinateSimplex_isCompact q).measurableSet
    intro y hy
    dsimp only
    rw [simplexRetract_eq q y hy]
  rw [ha',hb'] at hi
  rw [← hi]
  apply Finset.sum_congr rfl
  intro i hiS
  apply setIntegral_congr_fun (IF01.coordinateSimplex_isCompact (p+q)).measurableSet
  intro y hy
  dsimp only
  have hm := selected_path_maps_mem p q S σ hAll α β ρ L R hmap i hiS y hy
  rw [simplexRetract_eq p _ hm.1, simplexRetract_eq q _ hm.2]
end General

/-- All output reversals, including the unique empty permutation. -/
def reverseN (k : ℕ) : Equiv.Perm (Fin k) where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

theorem all_path_scalar_integral_on (p : Fin 5)
    (a : IF01.Coordinates p.val → ℂ) (b : IF01.Coordinates (4-p.val) → ℂ)
    (ha : ContinuousOn a (IF01.coordinateSimplex p.val))
    (hb : ContinuousOn b (IF01.coordinateSimplex (4-p.val))) :
    (∑ i ∈ selectedSteps p.val, ∫ y in IF01.coordinateSimplex 4,
      a (pathLeftN p.val (allSteps i) y) * b (pathRightN (4-p.val) (allSteps i) y)) =
        (∫ y in IF01.coordinateSimplex p.val, a y) *
          (∫ y in IF01.coordinateSimplex (4-p.val), b y) := by
  have hm (i : Fin 16) (hi : i ∈ selectedSteps p.val) (y : IF01.Coordinates 4) :=
    all_path_maps_if03 p i (Finset.mem_filter.mp hi).2 y
  fin_cases p
  · exact selected_path_scalar_integral_on 0 4 (selectedSteps 0) reversePerm reversePerm_all04
      (reversePerm_selected_injective 0) (reverseN 0) (reverseN 4) reverse4 _ _ hm a b ha hb
  · exact selected_path_scalar_integral_on 1 3 (selectedSteps 1) reversePerm reversePerm_all13
      (reversePerm_selected_injective 1) (reverseN 1) (reverseN 3) reverse4 _ _ hm a b ha hb
  · exact selected_path_scalar_integral_on 2 2 (selectedSteps 2) reversePerm reversePerm_all22
      (reversePerm_selected_injective 2) (reverseN 2) (reverseN 2) reverse4 _ _ hm a b ha hb
  · exact selected_path_scalar_integral_on 3 1 (selectedSteps 3) reversePerm reversePerm_all31
      (reversePerm_selected_injective 3) (reverseN 3) (reverseN 1) reverse4 _ _ hm a b ha hb
  · exact selected_path_scalar_integral_on 4 0 (selectedSteps 4) reversePerm reversePerm_all40
      (reversePerm_selected_injective 4) (reverseN 4) (reverseN 0) reverse4 _ _ hm a b ha hb
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24.Euclidean
