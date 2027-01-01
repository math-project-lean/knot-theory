import ChartPulse
import NormalColour
import PhysicalBlocks

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


abbrev Colours := Fin 4 → Plane → ColOp
abbrev unit (k : Fin 4) : Plane := EuclideanSpace.single k 1

def coupled (A : FirstMatrix) (B : ZeroMatrix) (c : Colours) : ZeroMatrix :=
  fun z => B z + ∑ j, A j z * spread (c j z)

def originalForm (C : Connection RGB) : Colours :=
  fun j z => C z (unit j)

def turnedForm (C : Connection RGB) (T : Plane → ColOp) : Colours :=
  fun j z => gauged C T z (unit j)

def localForm (C : Connection RGB) (y : Plane) (R : Frame4) : Colours :=
  fun j x => gauged C (turn C y) (y + R x) (R (unit j))

def regularColour (c : Colours) (W : Set Plane) : Prop :=
  (∀ j, ContDiffOn ℝ ∞ (c j) W) ∧ (∀ j x, x ∈ W → (c j x).adjoint = -c j x)

theorem coupled_smooth (A : FirstMatrix) (B : ZeroMatrix) (c : Colours)
    (U : Set Plane) (hA : ∀ i, ContDiffOn ℝ ∞ (A i) U) (hB : ContDiffOn ℝ ∞ B U)
    (hc : ∀ j, ContDiffOn ℝ ∞ (c j) U) : ContDiffOn ℝ ∞ (coupled A B c) U := by
  have h (j : Fin 4) : ContDiffOn ℝ ∞ (fun z => spread (c j z)) U :=
    spread.contDiff.comp_contDiffOn (hc j)
  exact hB.add (ContDiffOn.sum (fun j _ => (hA j).mul (h j)))

variable {U : Set Plane} (C : Connection RGB)
  (hU : IsOpen U) (hc : ContDiffOn ℝ ∞ C U)
  (hsk : ∀ z ∈ U, ∀ v, (C z v).adjoint = -C z v)

include hc hsk in
theorem original_regular : regularColour (originalForm C) U :=
  ⟨fun j => hc.clm_apply contDiffOn_const,fun j z hz => hsk z hz (unit j)⟩

include hU hc hsk in
theorem turn_regular (y : Plane) (hy : y ∈ U) :
    ContDiff ℝ ∞ (turn C y) ∧
      (∀ z, (turn C y z).adjoint * turn C y z = 1 ∧
        turn C y z * (turn C y z).adjoint = 1) ∧
      regularColour (turnedForm C (turn C y)) U := by
  have hs := (hU.eventually_mem hy).mono hsk
  have hd := (hc.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have ht := turn_smooth C y hs hd
  have ho := turn_ortho C y hs hd
  exact ⟨ht,ho,fun j => gauged_smooth U C _ hc ht _,fun j z hz =>
    gauged_skew C _ ht (fun z => (ho z).1) z _ (hsk z hz (unit j))⟩

include hU hc hsk in
theorem local_regular (y : Plane) (hy : y ∈ U) (R : Frame4)
    (W : Set Plane) (hw : ∀ x ∈ W, y + R x ∈ U) :
    regularColour (localForm C y R) W := by
  obtain ⟨ht,ho,_⟩ := turn_regular C hU hc hsk y hy
  have hm : ContDiff ℝ ∞ (fun x => y + R x) :=
    contDiff_const.add R.toContinuousLinearMap.contDiff
  refine ⟨fun j => ?_,fun j x hx => ?_⟩
  · have h := (gauged_smooth U C _ hc ht (R (unit j))).comp hm.contDiffOn (show
      MapsTo (fun x => y + R x) W U from hw)
    exact h
  · exact gauged_skew C _ ht (fun z => (ho z).1) _ _ (hsk _ (hw x hx) _)

include hU hc hsk in
theorem local_value (y : Plane) (hy : y ∈ U) (R : Frame4) :
    (∀ k, localForm C y R k 0 = 0) ∧
    (∀ j k, fderiv ℝ (localForm C y R k) 0 (unit j) =
      (1/2:ℝ) • connectionField C y (R (unit j)) (R (unit k))) := by
  have hs := (hU.eventually_mem hy).mono hsk
  have hd := (hc.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  constructor
  · intro k
    rw [localForm, map_zero, add_zero]
    exact turn_centre C y hs hd _
  · intro j k
    let f := fun z => gauged C (turn C y) z (R (unit k))
    have ht := turn_smooth C y hs hd
    have hd' : DifferentiableAt ℝ f y :=
      ((gauged_smooth U C _ hc ht _).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    have hm : HasFDerivAt (fun x => y + R x) R.toContinuousLinearMap 0 :=
      R.toContinuousLinearMap.hasFDerivAt.const_add y
    have heq : y + R 0 = y := by simp
    have h1 : HasFDerivAt f (fderiv ℝ f y) ((fun x => y + R x) 0) := by
      change HasFDerivAt f _ (y + R 0)
      rw [heq]
      exact hd'.hasFDerivAt
    have h0 := h1.comp 0 hm
    have he : fderiv ℝ (localForm C y R k) 0 =
        (fderiv ℝ f y).comp R.toContinuousLinearMap := h0.fderiv
    rw [he]
    exact turn_curvature C y hs hd _ _

#print axioms Colours
#print axioms unit
#print axioms coupled
#print axioms originalForm
#print axioms turnedForm
#print axioms localForm
#print axioms regularColour
#print axioms coupled_smooth
#print axioms original_regular
#print axioms turn_regular
#print axioms local_regular
#print axioms local_value
end Knot036.Chart
end
