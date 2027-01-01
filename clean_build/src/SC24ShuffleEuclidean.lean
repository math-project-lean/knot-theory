import SC24PairIntegration
import SC24UniversalPrism

/-! The six literal monotone product simplices used by the universal
Alexander–Whitney prism, compared with IF03's cumulative-coordinate
product integral. The finite permutations and orientation signs are
computed in the kernel. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
open Set MeasureTheory
open scoped BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24.Euclidean
open Universal SC22R1

/-- The six horizontal-step lists, in the same order as the universal
prism's original subset recursion. -/
def steps22 : Fin 6 → List ℕ := ![[0,1],[0,2],[1,2],[0,3],[1,3],[2,3]]

theorem steps22_list : (subsets 4).filter (fun A => A.length = 2) =
    List.ofFn steps22 := by decide

def pathLeftLinear (A : List ℕ) : IF01.Coordinates 4 →ₗ[ℝ] IF01.Coordinates 2 where
  toFun z i := ∑ j : Fin 4, if horizontalBefore A (j.val+1) = i.val+1 then z j else 0
  map_add' z w := by
    ext i
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp_all
  map_smul' c z := by ext i; simp [Finset.mul_sum]

def pathRightLinear (A : List ℕ) : IF01.Coordinates 4 →ₗ[ℝ] IF01.Coordinates 2 where
  toFun z i := ∑ j : Fin 4, if j.val+1-horizontalBefore A (j.val+1) = i.val+1 then z j else 0
  map_add' z w := by
    ext i
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp_all
  map_smul' c z := by ext i; simp [Finset.mul_sum]

def pathLeft (A : List ℕ) : IF01.Coordinates 4 →L[ℝ] IF01.Coordinates 2 :=
  (pathLeftLinear A).toContinuousLinearMap

def pathRight (A : List ℕ) : IF01.Coordinates 4 →L[ℝ] IF01.Coordinates 2 :=
  (pathRightLinear A).toContinuousLinearMap

def perm22 (i : Fin 6) : Equiv.Perm (Fin 4) where
  toFun := ![![0,1,2,3], ![0,2,1,3], ![2,0,1,3], ![0,2,3,1], ![2,0,3,1], ![2,3,0,1]] i
  invFun := ![![0,1,2,3], ![0,2,1,3], ![1,2,0,3], ![0,3,1,2], ![1,3,0,2], ![2,3,0,1]] i
  left_inv := by intro j; fin_cases i <;> fin_cases j <;> rfl
  right_inv := by intro j; fin_cases i <;> fin_cases j <;> rfl

instance blockOrder22Decidable : DecidableRel (IF03.blockOrder 2 2) :=
  fun i j => inferInstanceAs (Decidable
    ((∃ a b : Fin 2, a ≤ b ∧ i = a.castAdd 2 ∧ j = b.castAdd 2) ∨
     (∃ a b : Fin 2, a ≤ b ∧ i = a.natAdd 2 ∧ j = b.natAdd 2)))

instance orderShuffle22Decidable : DecidablePred (IF03.IsOrderShuffle 4 (IF03.blockOrder 2 2)) :=
  fun σ => inferInstanceAs (Decidable (∀ i j, IF03.blockOrder 2 2 i j → σ.symm i ≤ σ.symm j))

theorem perm22_injective : Function.Injective perm22 := by decide

theorem perm22_all :
    Finset.univ.filter (IF03.IsOrderShuffle 4 (IF03.blockOrder 2 2)) =
      Finset.univ.image perm22 := by decide

def reverse2 : Equiv.Perm (Fin 2) where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

def reverse4 : Equiv.Perm (Fin 4) where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

def reverseShuffle22 : Equiv.Perm (Fin 6) where
  toFun := ![5,4,2,3,1,0]
  invFun := ![5,4,2,3,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- A two-form's evaluation in its original coordinate frame. -/
theorem two_evaluate (a : (IF01.Coordinates 2) [⋀^Fin 2]→L[ℝ] ℂ)
    (u v : IF01.Coordinates 2) :
    a ![u,v] = (u 0 * v 1 - u 1 * v 0) • a (Pi.basisFun ℝ (Fin 2)) := by
  change a.toAlternatingMap ![u,v] = _
  rw [IF02.complex_top_form_evaluation 2 (Pi.basisFun ℝ (Fin 2))]
  congr 1
  simp only [Module.Basis.det_apply, Pi.basisFun_det]
  change Matrix.det ![u,v] = _
  simp [Matrix.det_fin_two]

theorem two_comp_evaluate (a : (IF01.Coordinates 2) [⋀^Fin 2]→L[ℝ] ℂ)
    (L : IF01.Coordinates 4 →L[ℝ] IF01.Coordinates 2)
    (u v : IF01.Coordinates 4) :
    (a.compContinuousLinearMap L) ![u,v] =
      ((L u) 0 * (L v) 1 - (L u) 1 * (L v) 0) • a (Pi.basisFun ℝ (Fin 2)) := by
  change a (fun i => L (![u,v] i)) = _
  have he : (fun i => L (![u,v] i)) = ![L u,L v] := by
    ext i
    fin_cases i <;> rfl
  rw [he]
  exact two_evaluate a (L u) (L v)

/-- Every individual monotone product simplex has the original shuffle
sign and no factorial or normalization multiplier. -/
theorem path_wedge_coefficient (i : Fin 6)
    (a b : (IF01.Coordinates 2) [⋀^Fin 2]→L[ℝ] ℂ) :
    SC03.complexWedge₂₂
      (a.compContinuousLinearMap (pathLeft (steps22 i)))
      (b.compContinuousLinearMap (pathRight (steps22 i))) (Pi.basisFun ℝ (Fin 4)) =
        shuffleSign (steps22 i) •
          (a (Pi.basisFun ℝ (Fin 2)) * b (Pi.basisFun ℝ (Fin 2))) := by
  rw [SC03.complexWedge₂₂_apply]
  simp_rw [two_comp_evaluate]
  fin_cases i <;>
    norm_num [pathLeft, pathRight, pathLeftLinear, pathRightLinear, steps22,
      horizontalBefore, shuffleSign, Fin.sum_univ_succ, Pi.basisFun_apply,
      Pi.single_apply, Complex.real_smul] <;> ring


theorem inverseCumulative2_apply (y : IF01.Coordinates 2) :
    IF03.inverseCumulative 2 y = ![y 0, y 1 - y 0] := by
  apply (IF03.cumulativeEquiv 2).injective
  change IF03.cumulativeEquiv 2 ((IF03.cumulativeEquiv 2).symm y) = _
  rw [LinearEquiv.apply_symm_apply]
  change y = IF03.cumulativeLinear 2 ![y 0,y 1-y 0]
  have h0 : Finset.Iic (0 : Fin 2) = {0} := by decide
  have h1 : Finset.Iic (1 : Fin 2) = {0,1} := by decide
  ext i
  fin_cases i <;> simp [IF03.cumulativeLinear, h0, h1]

/-- IF03's prefix cumulative coordinates and the original monotone
product paths differ by two output reversals and one source reversal.
The two output reversals have product orientation +1. -/
theorem path_maps_if03 (i : Fin 6) (y : IF01.Coordinates 4) :
    (pathLeft (steps22 i) y, pathRight (steps22 i) y) =
      (fun k => (IF03.productShuffleMap 2 2 (perm22 (reverseShuffle22 i))
          (fun j => y (reverse4 j))).1 (reverse2 k),
       fun k => (IF03.productShuffleMap 2 2 (perm22 (reverseShuffle22 i))
          (fun j => y (reverse4 j))).2 (reverse2 k)) := by
  have h0 : Finset.Iic (0 : Fin 4) = {0} := by decide
  have h1 : Finset.Iic (1 : Fin 4) = {0,1} := by decide
  have h2 : Finset.Iic (2 : Fin 4) = {0,1,2} := by decide
  have h3 : Finset.Iic (3 : Fin 4) = {0,1,2,3} := by decide
  fin_cases i <;> apply Prod.ext <;> ext k <;> fin_cases k <;>
    simp [pathLeft, pathRight, pathLeftLinear, pathRightLinear, steps22,
      horizontalBefore, IF03.productShuffleMap, inverseCumulative2_apply,
      IF03.splitCoordinates, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft,
      Equiv.piCongrLeft', MeasurableEquiv.sumPiEquivProdPi, IF03.chamberSimplexMap,
      IF03.cumulativeLinear, perm22, reverseShuffle22, reverse4, reverse2,
      finSumFinEquiv, Fin.castAdd, Fin.natAdd,
      Fin.sum_univ_succ, h0,h1,h2,h3] <;> ring

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24.Euclidean
