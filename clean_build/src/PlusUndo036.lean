import PlusRead036
import SixVanish036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 13000
set_option linter.unusedSectionVars false

open scoped BigOperators ContDiff

namespace Knot036.Tail

open Knot036.Chart
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.P007I13.OperatorNormalization
open Knot036.Cutoff
open P038Geometry

universe u
variable {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

local notation "Alt" => NativeAlternating 4 2 W
local notation "Output" => W × Alt
local notation "Coordinates" => W × (Fin 3 → W)
local notation "ComplexForm" => (Plane [⋀^Fin 2]→L[ℝ] ℂ)

private def pairOne (k : Fin 6) : NativeOrdered 4 1 ℂ :=
  (continuousMultilinearCurryFin1 ℝ Plane ℂ).symm
    (Complex.ofRealCLM.comp (EuclideanSpace.proj (pairSecond k)))

private def slotForm (k : Fin 6) : ComplexForm :=
  NativeInvariantSmoothing.realAlternationLinear 4 2 ℂ
    (firstProduct (EuclideanSpace.proj (pairFirst k)) (pairOne k))

private theorem slotForm_apply (k : Fin 6) (x y : Plane) :
    slotForm k ![x,y] =
      (↑(x (pairFirst k) * y (pairSecond k) - y (pairFirst k) * x (pairSecond k)) : ℂ) := by
  have hProduct (v w : Plane) :
      firstProduct (EuclideanSpace.proj (pairFirst k)) (pairOne k) ![v,w] =
        (↑(v (pairFirst k) * w (pairSecond k)) : ℂ) := by
    rw [firstProduct_apply, pairOne, continuousMultilinearCurryFin1_symm_apply]
    change v (pairFirst k) • (↑(w (pairSecond k)) : ℂ) = _
    rw [Complex.real_smul, Complex.ofReal_mul]
  rw [slotForm, realAlternationLinear_two, hProduct, hProduct, Complex.ofReal_sub]

private theorem slotForm_unit (k l : Fin 6) :
    slotForm k ![unit (pairFirst l), unit (pairSecond l)] = if k = l then 1 else 0 := by
  rw [slotForm_apply]
  fin_cases k <;> fin_cases l <;>
    norm_num [pairFirst, pairSecond, unit, EuclideanSpace.single_apply]

private def slotInFrame (R : Frame4) (k : Fin 6) : ComplexForm :=
  (slotForm k).compContinuousLinearMap R.symm.toContinuousLinearMap

private theorem slotInFrame_apply (R : Frame4) (k l : Fin 6) :
    slotInFrame R k ![R (unit (pairFirst l)), R (unit (pairSecond l))] =
      if k = l then 1 else 0 := by
  change slotForm k (fun j => R.symm
    ((![R (unit (pairFirst l)), R (unit (pairSecond l))] : Fin 2 → Plane) j)) = _
  have he : (fun j => R.symm
    ((![R (unit (pairFirst l)), R (unit (pairSecond l))] : Fin 2 → Plane) j)) =
      ![unit (pairFirst l), unit (pairSecond l)] := by
    funext j
    fin_cases j <;> exact R.symm_apply_apply _
  rw [he, slotForm_unit]

private def readCoordinates (C : W ≃ₗᵢ[ℝ] RGB) : Fibre ≃L[ℝ] Coordinates :=
  (normalizedTargetComponents C).symm

private def plusIndex : Fin 6 → Fin 3 := ![0,1,2,0,1,2]

private def plusCoeff (C : W ≃ₗᵢ[ℝ] RGB) (k : Fin 6) : Fibre →L[ℝ] W :=
  (ContinuousLinearMap.proj (plusIndex k)).comp
    ((ContinuousLinearMap.snd ℝ W (Fin 3 → W)).comp (readCoordinates C).toContinuousLinearMap)

private def putCoefficient (a : ComplexForm) : W →L[ℝ] Alt :=
  (show W →ₗ[ℝ] Alt from
    { toFun := fun w => (Complex.reCLM.smulRight w).compContinuousAlternatingMap a
      map_add' := by
        intro w v
        apply ContinuousAlternatingMap.ext
        intro x
        exact smul_add (a x).re w v
      map_smul' := by
        intro c w
        apply ContinuousAlternatingMap.ext
        intro x
        exact smul_comm (a x).re c w }).toContinuousLinearMap

private theorem putCoefficient_apply (a : ComplexForm) (w : W) (v : Fin 2 → Plane) :
    putCoefficient a w v = (a v).re • w := rfl

def plusUndo (C : W ≃ₗᵢ[ℝ] RGB) (R : Frame4) : Fibre →L[ℝ] Output :=
  ((ContinuousLinearMap.fst ℝ W (Fin 3 → W)).comp (readCoordinates C).toContinuousLinearMap).prod
    (∑ k : Fin 6, (putCoefficient (slotInFrame R k)).comp (plusCoeff C k))

private theorem plusUndo_value (C : W ≃ₗᵢ[ℝ] RGB) (R : Frame4) (b : Fibre) :
    plusUndo C R b =
      ( (readCoordinates C b).1,
        ∑ k : Fin 6, putCoefficient (slotInFrame R k) (plusCoeff C k b) ) := by
  apply Prod.ext
  · rfl
  · change (∑ k : Fin 6, (putCoefficient (slotInFrame R k)).comp (plusCoeff C k)) b = _
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply]

theorem plusUndo_left (C : W ≃ₗᵢ[ℝ] RGB) (R : Frame4) (t : Output)
    (h : ∀ k : Fin 6, t.2 ![R (unit (pairFirst k)), R (unit (pairSecond k))] =
      t.2 ![R (unit (pairFirst (complementaryPair k))),
        R (unit (pairSecond (complementaryPair k)))]) :
    plusUndo C R (plusRead C (fun j => R (unit j)) t) = t := by
  let b := plusRead C (fun j => R (unit j)) t
  let A : Alt := ∑ k : Fin 6, putCoefficient (slotInFrame R k) (plusCoeff C k b)
  have hb : readCoordinates C b = (t.1, fun j : Fin 3 => t.2 ![R (unit 0), R (unit j.succ)]) := by
    unfold b readCoordinates
    rw [plusRead_apply, ContinuousLinearEquiv.symm_apply_apply]
  change plusUndo C R b = t
  rw [plusUndo_value]
  apply Prod.ext
  · exact (show (readCoordinates C b).1 = t.1 from congrArg Prod.fst hb)
  · change A = t.2
    apply sub_eq_zero.mp
    apply Knot036.Coh.six_vanish (A - t.2) R
    intro l
    let v : Fin 2 → Plane := ![R (unit (pairFirst l)), R (unit (pairSecond l))]
    change A v - t.2 v = 0
    apply sub_eq_zero.mpr
    let ev := ContinuousAlternatingMap.apply ℝ Plane W v
    change ev (∑ k : Fin 6, putCoefficient (slotInFrame R k) (plusCoeff C k b)) = t.2 v
    rw [map_sum]
    change (∑ k : Fin 6, putCoefficient (slotInFrame R k) (plusCoeff C k b) v) = t.2 v
    simp only [putCoefficient_apply, v, slotInFrame_apply]
    have hSum : (∑ k : Fin 6, (if k = l then (1 : ℂ) else 0).re • plusCoeff C k b) =
        plusCoeff C l b := by
      rw [Fintype.sum_eq_single l]
      · simp
      · intro k hk
        simp [hk]
    rw [hSum]
    change (readCoordinates C b).2 (plusIndex l) = _
    rw [hb]
    fin_cases l
    · rfl
    · rfl
    · rfl
    · exact (h 3).symm
    · exact (h 4).symm
    · exact (h 5).symm

theorem plusUndo_smooth (C : W ≃ₗᵢ[ℝ] RGB) (U : Set Plane) (R : Plane → Frame4)
    (h : ContDiffOn ℝ ∞ (fun z => (R z).symm.toContinuousLinearMap) U) :
    ContDiffOn ℝ ∞ (fun z => plusUndo C (R z)) U := by
  have hSlot (k : Fin 6) : ContDiffOn ℝ ∞ (fun z => slotInFrame (R z) k) U := by
    exact SC01.contDiffOn_alternatingPullback (a := fun _ : Plane => slotForm k) contDiffOn_const h
  have hValue (b : Fibre) : ContDiffOn ℝ ∞ (fun z => plusUndo C (R z) b) U := by
    have hTerm (k : Fin 6) :
        ContDiffOn ℝ ∞ (fun z => putCoefficient (slotInFrame (R z) k) (plusCoeff C k b)) U := by
      let L := ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ Plane ℂ W (Fin 2)
        (Complex.reCLM.smulRight (plusCoeff C k b))
      exact L.contDiff.comp_contDiffOn (hSlot k)
    have hSum : ContDiffOn ℝ ∞ (fun z =>
        ∑ k : Fin 6, putCoefficient (slotInFrame (R z) k) (plusCoeff C k b)) U :=
      ContDiffOn.sum (fun k _ => hTerm k)
    exact ((contDiffOn_const (c := (readCoordinates C b).1)).prodMk hSum).congr
      (fun z _ => plusUndo_value C (R z) b)
  let b (j : Fin 12) : Fibre := EuclideanSpace.single j (1 : ℝ)
  have hColumns : ContDiffOn ℝ ∞ (fun z =>
      ∑ j : Fin 12, (EuclideanSpace.proj j : Fibre →L[ℝ] ℝ).smulRight (plusUndo C (R z) (b j))) U := by
    apply ContDiffOn.sum
    intro j _
    exact (contDiffOn_const (c := (EuclideanSpace.proj j : Fibre →L[ℝ] ℝ))).smulRight (hValue (b j))
  apply hColumns.congr
  intro z _
  apply ContinuousLinearMap.ext
  intro x
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj]
  have hx : (∑ j : Fin 12, x j • b j) = x := by
    simpa only [b, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 12) ℝ).sum_repr x
  calc
    plusUndo C (R z) x = plusUndo C (R z) (∑ j : Fin 12, x j • b j) :=
      congrArg (plusUndo C (R z)) hx.symm
    _ = _ := by simp only [map_sum, map_smul]

#print axioms plusUndo
#print axioms plusUndo_left
#print axioms plusUndo_smooth

end Knot036.Tail
end