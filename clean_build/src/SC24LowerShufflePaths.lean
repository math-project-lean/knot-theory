import SC24LowerWedgeBase
import SC24ShuffleScalarGeneral

/-! All fourteen original lower product paths, in dimensions one, two,
and three, identified with the original IF03 order-simplex shuffles. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
open Set MeasureTheory
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24.Euclidean
open Universal SC22R1

def lowerSteps1 : Fin 2 → List ℕ := ![[],[0]]
def lowerPerm1 (i : Fin 2) : Equiv.Perm (Fin 1) where
  toFun := ![![0],![0]] i
  invFun := ![![0],![0]] i
  left_inv := by intro j; fin_cases i <;> fin_cases j <;> rfl
  right_inv := by intro j; fin_cases i <;> fin_cases j <;> rfl

def lowerReverseSteps1 : Equiv.Perm (Fin 2) where
  toFun := ![0,1]
  invFun := ![0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def lowerReversePerm1 (i : Fin 2) : Equiv.Perm (Fin 1) :=
  lowerPerm1 (lowerReverseSteps1 i)

def lowerSteps2 : Fin 4 → List ℕ := ![[],[0],[1],[0,1]]
def lowerPerm2 (i : Fin 4) : Equiv.Perm (Fin 2) where
  toFun := ![![0,1],![0,1],![1,0],![0,1]] i
  invFun := ![![0,1],![0,1],![1,0],![0,1]] i
  left_inv := by intro j; fin_cases i <;> fin_cases j <;> rfl
  right_inv := by intro j; fin_cases i <;> fin_cases j <;> rfl

def lowerReverseSteps2 : Equiv.Perm (Fin 4) where
  toFun := ![0,2,1,3]
  invFun := ![0,2,1,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def lowerReversePerm2 (i : Fin 4) : Equiv.Perm (Fin 2) :=
  lowerPerm2 (lowerReverseSteps2 i)

def lowerSteps3 : Fin 8 → List ℕ := ![[],[0],[1],[0,1],[2],[0,2],[1,2],[0,1,2]]
def lowerPerm3 (i : Fin 8) : Equiv.Perm (Fin 3) where
  toFun := ![![0,1,2],![0,1,2],![1,0,2],![0,1,2],![1,2,0],![0,2,1],![2,0,1],![0,1,2]] i
  invFun := ![![0,1,2],![0,1,2],![1,0,2],![0,1,2],![2,0,1],![0,2,1],![1,2,0],![0,1,2]] i
  left_inv := by intro j; fin_cases i <;> fin_cases j <;> rfl
  right_inv := by intro j; fin_cases i <;> fin_cases j <;> rfl

def lowerReverseSteps3 : Equiv.Perm (Fin 8) where
  toFun := ![0,4,2,6,1,5,3,7]
  invFun := ![0,4,2,6,1,5,3,7]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def lowerReversePerm3 (i : Fin 8) : Equiv.Perm (Fin 3) :=
  lowerPerm3 (lowerReverseSteps3 i)

def lowerSteps (s : LowerSplit) : Fin (2^s.degree) → List ℕ :=
  match s with
  | .s01 => lowerSteps1
  | .s10 => lowerSteps1
  | .s02 => lowerSteps2
  | .s11 => lowerSteps2
  | .s20 => lowerSteps2
  | .s03 => lowerSteps3
  | .s12 => lowerSteps3
  | .s21 => lowerSteps3
  | .s30 => lowerSteps3

def lowerReversePerm (s : LowerSplit) : Fin (2^s.degree) → Equiv.Perm (Fin s.degree) :=
  match s with
  | .s01 => lowerReversePerm1
  | .s10 => lowerReversePerm1
  | .s02 => lowerReversePerm2
  | .s11 => lowerReversePerm2
  | .s20 => lowerReversePerm2
  | .s03 => lowerReversePerm3
  | .s12 => lowerReversePerm3
  | .s21 => lowerReversePerm3
  | .s30 => lowerReversePerm3

def lowerSelected (s : LowerSplit) : Finset (Fin (2^s.degree)) :=
  Finset.univ.filter (fun i => (lowerSteps s i).length = s.left)

theorem lowerSteps_list (s : LowerSplit) : subsets s.degree = List.ofFn (lowerSteps s) := by
  cases s <;> decide

theorem lowerReversePerm_injective (s : LowerSplit) :
    Set.InjOn (lowerReversePerm s) (lowerSelected s : Set (Fin (2^s.degree))) := by
  cases s <;> decide

instance lowerOrderShuffle01 :
    DecidablePred (IF03.IsOrderShuffle 1 (IF03.blockOrder 0 1)) :=
  orderShuffleDecidable 0 1

theorem lowerReversePerm_all01 :
    Finset.univ.filter (IF03.IsOrderShuffle 1 (IF03.blockOrder 0 1)) =
      (lowerSelected .s01).image (lowerReversePerm .s01) := by decide

instance lowerOrderShuffle10 :
    DecidablePred (IF03.IsOrderShuffle 1 (IF03.blockOrder 1 0)) :=
  orderShuffleDecidable 1 0

theorem lowerReversePerm_all10 :
    Finset.univ.filter (IF03.IsOrderShuffle 1 (IF03.blockOrder 1 0)) =
      (lowerSelected .s10).image (lowerReversePerm .s10) := by decide

instance lowerOrderShuffle02 :
    DecidablePred (IF03.IsOrderShuffle 2 (IF03.blockOrder 0 2)) :=
  orderShuffleDecidable 0 2

theorem lowerReversePerm_all02 :
    Finset.univ.filter (IF03.IsOrderShuffle 2 (IF03.blockOrder 0 2)) =
      (lowerSelected .s02).image (lowerReversePerm .s02) := by decide

instance lowerOrderShuffle11 :
    DecidablePred (IF03.IsOrderShuffle 2 (IF03.blockOrder 1 1)) :=
  orderShuffleDecidable 1 1

theorem lowerReversePerm_all11 :
    Finset.univ.filter (IF03.IsOrderShuffle 2 (IF03.blockOrder 1 1)) =
      (lowerSelected .s11).image (lowerReversePerm .s11) := by decide

instance lowerOrderShuffle20 :
    DecidablePred (IF03.IsOrderShuffle 2 (IF03.blockOrder 2 0)) :=
  orderShuffleDecidable 2 0

theorem lowerReversePerm_all20 :
    Finset.univ.filter (IF03.IsOrderShuffle 2 (IF03.blockOrder 2 0)) =
      (lowerSelected .s20).image (lowerReversePerm .s20) := by decide

instance lowerOrderShuffle03 :
    DecidablePred (IF03.IsOrderShuffle 3 (IF03.blockOrder 0 3)) :=
  orderShuffleDecidable 0 3

theorem lowerReversePerm_all03 :
    Finset.univ.filter (IF03.IsOrderShuffle 3 (IF03.blockOrder 0 3)) =
      (lowerSelected .s03).image (lowerReversePerm .s03) := by decide

instance lowerOrderShuffle12 :
    DecidablePred (IF03.IsOrderShuffle 3 (IF03.blockOrder 1 2)) :=
  orderShuffleDecidable 1 2

theorem lowerReversePerm_all12 :
    Finset.univ.filter (IF03.IsOrderShuffle 3 (IF03.blockOrder 1 2)) =
      (lowerSelected .s12).image (lowerReversePerm .s12) := by decide

instance lowerOrderShuffle21 :
    DecidablePred (IF03.IsOrderShuffle 3 (IF03.blockOrder 2 1)) :=
  orderShuffleDecidable 2 1

theorem lowerReversePerm_all21 :
    Finset.univ.filter (IF03.IsOrderShuffle 3 (IF03.blockOrder 2 1)) =
      (lowerSelected .s21).image (lowerReversePerm .s21) := by decide

instance lowerOrderShuffle30 :
    DecidablePred (IF03.IsOrderShuffle 3 (IF03.blockOrder 3 0)) :=
  orderShuffleDecidable 3 0

theorem lowerReversePerm_all30 :
    Finset.univ.filter (IF03.IsOrderShuffle 3 (IF03.blockOrder 3 0)) =
      (lowerSelected .s30).image (lowerReversePerm .s30) := by decide

def lowerProductMap (s : LowerSplit) (i : Fin (2^s.degree))
    (y : IF01.Coordinates s.degree) : IF01.Coordinates s.left × IF01.Coordinates s.right :=
  match s with
  | .s01 => IF03.productShuffleMap 0 1 (lowerReversePerm1 i) y
  | .s10 => IF03.productShuffleMap 1 0 (lowerReversePerm1 i) y
  | .s02 => IF03.productShuffleMap 0 2 (lowerReversePerm2 i) y
  | .s11 => IF03.productShuffleMap 1 1 (lowerReversePerm2 i) y
  | .s20 => IF03.productShuffleMap 2 0 (lowerReversePerm2 i) y
  | .s03 => IF03.productShuffleMap 0 3 (lowerReversePerm3 i) y
  | .s12 => IF03.productShuffleMap 1 2 (lowerReversePerm3 i) y
  | .s21 => IF03.productShuffleMap 2 1 (lowerReversePerm3 i) y
  | .s30 => IF03.productShuffleMap 3 0 (lowerReversePerm3 i) y

theorem lower_path_maps_if03 (s : LowerSplit) (i : Fin (2^s.degree))
    (hp : (lowerSteps s i).length = s.left) (y : IF01.Coordinates s.degree) :
    (pathLeftDim s.degree s.left (lowerSteps s i) y,
     pathRightDim s.degree s.right (lowerSteps s i) y) =
    (fun k => (lowerProductMap s i (fun j => y (Fin.rev j))).1 (Fin.rev k),
     fun k => (lowerProductMap s i (fun j => y (Fin.rev j))).2 (Fin.rev k)) := by
  have h10 : Finset.Iic (0 : Fin 1) = {0} := by decide
  have h20 : Finset.Iic (0 : Fin 2) = {0} := by decide
  have h21 : Finset.Iic (1 : Fin 2) = {0,1} := by decide
  have h30 : Finset.Iic (0 : Fin 3) = {0} := by decide
  have h31 : Finset.Iic (1 : Fin 3) = {0,1} := by decide
  have h32 : Finset.Iic (2 : Fin 3) = {0,1,2} := by decide
  cases s <;> fin_cases i <;>
    norm_num [lowerSteps,lowerSteps1,lowerSteps2,lowerSteps3,LowerSplit.left] at hp
  all_goals
    apply Prod.ext <;> ext k <;> fin_cases k <;>
      simp [pathLeftDim,pathRightDim,pathLeftDimLinear,pathRightDimLinear,
        lowerSteps,lowerSteps1,lowerSteps2,lowerSteps3,LowerSplit.left,LowerSplit.right,
        LowerSplit.degree,LowerSplit.pred,horizontalBefore,lowerProductMap,
        IF03.productShuffleMap,inverseCumulative1_apply,inverseCumulative2_apply,inverseCumulative3_apply,
        IF03.splitCoordinates,MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft,
        Equiv.piCongrLeft',MeasurableEquiv.sumPiEquivProdPi,IF03.chamberSimplexMap,
        IF03.cumulativeLinear,lowerPerm1,lowerPerm2,lowerPerm3,
        lowerReversePerm1,lowerReversePerm2,lowerReversePerm3,
        lowerReverseSteps1,lowerReverseSteps2,lowerReverseSteps3,
        finSumFinEquiv,Fin.castAdd,Fin.natAdd,Fin.sum_univ_succ,h10,h20,h21,h30,h31,h32] <;> try ring

theorem lower_path_scalar_integral_on (s : LowerSplit)
    (a : IF01.Coordinates s.left → ℂ) (b : IF01.Coordinates s.right → ℂ)
    (ha : ContinuousOn a (IF01.coordinateSimplex s.left))
    (hb : ContinuousOn b (IF01.coordinateSimplex s.right)) :
    (∑ i ∈ lowerSelected s, ∫ y in IF01.coordinateSimplex s.degree,
      a (pathLeftDim s.degree s.left (lowerSteps s i) y) *
        b (pathRightDim s.degree s.right (lowerSteps s i) y)) =
      (∫ y in IF01.coordinateSimplex s.left, a y) *
        (∫ y in IF01.coordinateSimplex s.right, b y) := by
  have hm (i : Fin (2^s.degree)) (hi : i ∈ lowerSelected s) (y : IF01.Coordinates s.degree) :=
    lower_path_maps_if03 s i (Finset.mem_filter.mp hi).2 y
  cases s
  · exact selected_path_scalar_integral_on 0 1
      (lowerSelected .s01) (lowerReversePerm .s01) lowerReversePerm_all01
      (lowerReversePerm_injective .s01) (reverseN 0) (reverseN 1) (reverseN 1)
      (fun i y => pathLeftDim 1 0 (lowerSteps .s01 i) y)
      (fun i y => pathRightDim 1 1 (lowerSteps .s01 i) y)
      hm a b ha hb
  · exact selected_path_scalar_integral_on 1 0
      (lowerSelected .s10) (lowerReversePerm .s10) lowerReversePerm_all10
      (lowerReversePerm_injective .s10) (reverseN 1) (reverseN 0) (reverseN 1)
      (fun i y => pathLeftDim 1 1 (lowerSteps .s10 i) y)
      (fun i y => pathRightDim 1 0 (lowerSteps .s10 i) y)
      hm a b ha hb
  · exact selected_path_scalar_integral_on 0 2
      (lowerSelected .s02) (lowerReversePerm .s02) lowerReversePerm_all02
      (lowerReversePerm_injective .s02) (reverseN 0) (reverseN 2) (reverseN 2)
      (fun i y => pathLeftDim 2 0 (lowerSteps .s02 i) y)
      (fun i y => pathRightDim 2 2 (lowerSteps .s02 i) y)
      hm a b ha hb
  · exact selected_path_scalar_integral_on 1 1
      (lowerSelected .s11) (lowerReversePerm .s11) lowerReversePerm_all11
      (lowerReversePerm_injective .s11) (reverseN 1) (reverseN 1) (reverseN 2)
      (fun i y => pathLeftDim 2 1 (lowerSteps .s11 i) y)
      (fun i y => pathRightDim 2 1 (lowerSteps .s11 i) y)
      hm a b ha hb
  · exact selected_path_scalar_integral_on 2 0
      (lowerSelected .s20) (lowerReversePerm .s20) lowerReversePerm_all20
      (lowerReversePerm_injective .s20) (reverseN 2) (reverseN 0) (reverseN 2)
      (fun i y => pathLeftDim 2 2 (lowerSteps .s20 i) y)
      (fun i y => pathRightDim 2 0 (lowerSteps .s20 i) y)
      hm a b ha hb
  · exact selected_path_scalar_integral_on 0 3
      (lowerSelected .s03) (lowerReversePerm .s03) lowerReversePerm_all03
      (lowerReversePerm_injective .s03) (reverseN 0) (reverseN 3) (reverseN 3)
      (fun i y => pathLeftDim 3 0 (lowerSteps .s03 i) y)
      (fun i y => pathRightDim 3 3 (lowerSteps .s03 i) y)
      hm a b ha hb
  · exact selected_path_scalar_integral_on 1 2
      (lowerSelected .s12) (lowerReversePerm .s12) lowerReversePerm_all12
      (lowerReversePerm_injective .s12) (reverseN 1) (reverseN 2) (reverseN 3)
      (fun i y => pathLeftDim 3 1 (lowerSteps .s12 i) y)
      (fun i y => pathRightDim 3 2 (lowerSteps .s12 i) y)
      hm a b ha hb
  · exact selected_path_scalar_integral_on 2 1
      (lowerSelected .s21) (lowerReversePerm .s21) lowerReversePerm_all21
      (lowerReversePerm_injective .s21) (reverseN 2) (reverseN 1) (reverseN 3)
      (fun i y => pathLeftDim 3 2 (lowerSteps .s21 i) y)
      (fun i y => pathRightDim 3 1 (lowerSteps .s21 i) y)
      hm a b ha hb
  · exact selected_path_scalar_integral_on 3 0
      (lowerSelected .s30) (lowerReversePerm .s30) lowerReversePerm_all30
      (lowerReversePerm_injective .s30) (reverseN 3) (reverseN 0) (reverseN 3)
      (fun i y => pathLeftDim 3 3 (lowerSteps .s30 i) y)
      (fun i y => pathRightDim 3 0 (lowerSteps .s30 i) y)
      hm a b ha hb

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24.Euclidean
