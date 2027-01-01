import SC24ShuffleCoordinates

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
open Set
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24.Euclidean
open Universal

def allSteps : Fin 16 → List ℕ := ![[],[0],[1],[0,1],[2],[0,2],[1,2],[0,1,2],[3],[0,3],[1,3],[0,1,3],[2,3],[0,2,3],[1,2,3],[0,1,2,3]]
theorem allSteps_list : subsets 4 = List.ofFn allSteps := by decide

def allPerm (i : Fin 16) : Equiv.Perm (Fin 4) where
  toFun := ![![0,1,2,3],![0,1,2,3],![1,0,2,3],![0,1,2,3],![1,2,0,3],![0,2,1,3],![2,0,1,3],![0,1,2,3],![1,2,3,0],![0,2,3,1],![2,0,3,1],![0,1,3,2],![2,3,0,1],![0,3,1,2],![3,0,1,2],![0,1,2,3]] i
  invFun := ![![0,1,2,3],![0,1,2,3],![1,0,2,3],![0,1,2,3],![2,0,1,3],![0,2,1,3],![1,2,0,3],![0,1,2,3],![3,0,1,2],![0,3,1,2],![1,3,0,2],![0,1,3,2],![2,3,0,1],![0,2,3,1],![1,2,3,0],![0,1,2,3]] i
  left_inv := by intro j; fin_cases i <;> fin_cases j <;> rfl
  right_inv := by intro j; fin_cases i <;> fin_cases j <;> rfl

def reverseSteps : Equiv.Perm (Fin 16) where
  toFun := ![0,8,4,12,2,10,6,14,1,9,5,13,3,11,7,15]
  invFun := ![0,8,4,12,2,10,6,14,1,9,5,13,3,11,7,15]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def reversePerm (i : Fin 16) : Equiv.Perm (Fin 4) := allPerm (reverseSteps i)
def selectedSteps (p : ℕ) : Finset (Fin 16) := Finset.univ.filter (fun i => (allSteps i).length = p)

instance blockOrderDecidable (p q : ℕ) : DecidableRel (IF03.blockOrder p q) :=
  fun i j => inferInstanceAs (Decidable
    ((∃ a b : Fin p, a ≤ b ∧ i = a.castAdd q ∧ j = b.castAdd q) ∨
     (∃ a b : Fin q, a ≤ b ∧ i = a.natAdd p ∧ j = b.natAdd p)))

instance orderShuffleDecidable (p q : ℕ) :
    DecidablePred (IF03.IsOrderShuffle (p+q) (IF03.blockOrder p q)) :=
  fun σ => inferInstanceAs (Decidable (∀ i j, IF03.blockOrder p q i j → σ.symm i ≤ σ.symm j))

instance orderShuffle04Decidable : DecidablePred (IF03.IsOrderShuffle 4 (IF03.blockOrder 0 4)) :=
  orderShuffleDecidable 0 4
instance orderShuffle13Decidable : DecidablePred (IF03.IsOrderShuffle 4 (IF03.blockOrder 1 3)) :=
  orderShuffleDecidable 1 3
instance orderShuffle31Decidable : DecidablePred (IF03.IsOrderShuffle 4 (IF03.blockOrder 3 1)) :=
  orderShuffleDecidable 3 1
instance orderShuffle40Decidable : DecidablePred (IF03.IsOrderShuffle 4 (IF03.blockOrder 4 0)) :=
  orderShuffleDecidable 4 0

theorem reversePerm_selected_injective (p : Fin 5) :
    Set.InjOn reversePerm (selectedSteps p.val : Set (Fin 16)) := by
  fin_cases p <;> decide

theorem reversePerm_all04 :
    Finset.univ.filter (IF03.IsOrderShuffle 4 (IF03.blockOrder 0 4)) =
      (selectedSteps 0).image reversePerm := by decide
theorem reversePerm_all13 :
    Finset.univ.filter (IF03.IsOrderShuffle 4 (IF03.blockOrder 1 3)) =
      (selectedSteps 1).image reversePerm := by decide
theorem reversePerm_all22 :
    Finset.univ.filter (IF03.IsOrderShuffle 4 (IF03.blockOrder 2 2)) =
      (selectedSteps 2).image reversePerm := by decide
theorem reversePerm_all31 :
    Finset.univ.filter (IF03.IsOrderShuffle 4 (IF03.blockOrder 3 1)) =
      (selectedSteps 3).image reversePerm := by decide
theorem reversePerm_all40 :
    Finset.univ.filter (IF03.IsOrderShuffle 4 (IF03.blockOrder 4 0)) =
      (selectedSteps 4).image reversePerm := by decide

theorem inverseCumulative1_apply (y : IF01.Coordinates 1) :
    IF03.inverseCumulative 1 y = ![y 0] := by
  apply (IF03.cumulativeEquiv 1).injective
  change IF03.cumulativeEquiv 1 ((IF03.cumulativeEquiv 1).symm y) = _
  rw [LinearEquiv.apply_symm_apply]
  change y = IF03.cumulativeLinear 1 ![y 0]
  ext i
  fin_cases i
  simp [IF03.cumulativeLinear]

theorem inverseCumulative3_apply (y : IF01.Coordinates 3) :
    IF03.inverseCumulative 3 y = ![y 0, y 1-y 0, y 2-y 1] := by
  apply (IF03.cumulativeEquiv 3).injective
  change IF03.cumulativeEquiv 3 ((IF03.cumulativeEquiv 3).symm y) = _
  rw [LinearEquiv.apply_symm_apply]
  change y = IF03.cumulativeLinear 3 ![y 0,y 1-y 0,y 2-y 1]
  have h0 : Finset.Iic (0 : Fin 3) = {0} := by decide
  have h1 : Finset.Iic (1 : Fin 3) = {0,1} := by decide
  have h2 : Finset.Iic (2 : Fin 3) = {0,1,2} := by decide
  ext i
  fin_cases i <;> simp [IF03.cumulativeLinear,h0,h1,h2] <;> ring

theorem inverseCumulative4_apply (y : IF01.Coordinates 4) :
    IF03.inverseCumulative 4 y = ![y 0,y 1-y 0,y 2-y 1,y 3-y 2] := by
  apply (IF03.cumulativeEquiv 4).injective
  change IF03.cumulativeEquiv 4 ((IF03.cumulativeEquiv 4).symm y) = _
  rw [LinearEquiv.apply_symm_apply]
  change y = IF03.cumulativeLinear 4 ![y 0,y 1-y 0,y 2-y 1,y 3-y 2]
  have h0 : Finset.Iic (0 : Fin 4) = {0} := by decide
  have h1 : Finset.Iic (1 : Fin 4) = {0,1} := by decide
  have h2 : Finset.Iic (2 : Fin 4) = {0,1,2} := by decide
  have h3 : Finset.Iic (3 : Fin 4) = {0,1,2,3} := by decide
  ext i
  fin_cases i <;> simp [IF03.cumulativeLinear,h0,h1,h2,h3] <;> ring

def topProductMap (p : Fin 5) (i : Fin 16) (y : IF01.Coordinates 4) :
    IF01.Coordinates p.val × IF01.Coordinates (4-p.val) :=
  match p with
  | ⟨0,_⟩ => IF03.productShuffleMap 0 4 (reversePerm i) y
  | ⟨1,_⟩ => IF03.productShuffleMap 1 3 (reversePerm i) y
  | ⟨2,_⟩ => IF03.productShuffleMap 2 2 (reversePerm i) y
  | ⟨3,_⟩ => IF03.productShuffleMap 3 1 (reversePerm i) y
  | ⟨4,_⟩ => IF03.productShuffleMap 4 0 (reversePerm i) y
  | ⟨Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ _)))),h⟩ => by omega

/-- All sixteen original product paths use the same ordered simplex
coordinates as IF03, with the explicit source and block reversals. -/
theorem all_path_maps_if03 (p : Fin 5) (i : Fin 16)
    (hp : (allSteps i).length = p.val) (y : IF01.Coordinates 4) :
    (pathLeftN p.val (allSteps i) y, pathRightN (4-p.val) (allSteps i) y) =
      (fun k => (topProductMap p i (fun j => y (reverse4 j))).1 (Fin.rev k),
       fun k => (topProductMap p i (fun j => y (reverse4 j))).2 (Fin.rev k)) := by
  have h0 : Finset.Iic (0 : Fin 4) = {0} := by decide
  have h1 : Finset.Iic (1 : Fin 4) = {0,1} := by decide
  have h2 : Finset.Iic (2 : Fin 4) = {0,1,2} := by decide
  have h3 : Finset.Iic (3 : Fin 4) = {0,1,2,3} := by decide
  fin_cases p <;> fin_cases i <;> norm_num [allSteps] at hp
  all_goals
    apply Prod.ext <;> ext k <;> fin_cases k <;>
      simp [pathLeftN,pathRightN,pathLeftNLinear,pathRightNLinear,allSteps,
        horizontalBefore,topProductMap,IF03.productShuffleMap,
        inverseCumulative1_apply,inverseCumulative2_apply,inverseCumulative3_apply,inverseCumulative4_apply,
        IF03.splitCoordinates,MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft,
        Equiv.piCongrLeft',MeasurableEquiv.sumPiEquivProdPi,IF03.chamberSimplexMap,
        IF03.cumulativeLinear,allPerm,reversePerm,reverseSteps,reverse4,
        finSumFinEquiv,Fin.castAdd,Fin.natAdd,Fin.sum_univ_succ,h0,h1,h2,h3] <;> ring

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24.Euclidean

