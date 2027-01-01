import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import LocalPair

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace Knot036.Tail

open scoped ContDiff BigOperators Matrix
open Knot036.Chart

local notation "PS" => (Plane × ℝ)
local notation "PSC" n:arg => (PS [⋀^Fin n]→L[ℝ] ℂ)

theorem cartan_time (A : PS → PSC 1) (x : Plane) (s : ℝ)
    (h : ContDiffAt ℝ ∞ A (x, s)) (v : Plane) :
    HasDerivAt (fun t : ℝ => A (x, t) ![(v, 0)])
      (fderiv ℝ (fun z : Plane => A (z, s) ![((0 : Plane), 1)]) x v +
        extDeriv A (x, s) ![((0 : Plane), 1), (v, 0)]) s := by
  let time : PS := (0, 1)
  let space : PS := (v, 0)
  let horizontal (p : PS) := A p ![space]
  let vertical (p : PS) := A p ![time]
  have hA : DifferentiableAt ℝ A (x, s) := h.differentiableAt (by simp)
  have hHorizontal : DifferentiableAt ℝ horizontal (x, s) :=
    (ContinuousAlternatingMap.apply ℝ PS ℂ ![space]).differentiableAt.comp (x, s) hA
  have hVertical : DifferentiableAt ℝ vertical (x, s) :=
    (ContinuousAlternatingMap.apply ℝ PS ℂ ![time]).differentiableAt.comp (x, s) hA
  have hTimeSlice : HasDerivAt (fun t : ℝ => (x, t)) time s :=
    (hasDerivAt_const s x).prodMk (hasDerivAt_id' s)
  have hTime : HasDerivAt (fun t : ℝ => horizontal (x, t))
      (fderiv ℝ horizontal (x, s) time) s :=
    hHorizontal.hasFDerivAt.comp_hasDerivAt s hTimeSlice
  have hSpaceSlice : HasFDerivAt (fun y : Plane => (y, s))
      (ContinuousLinearMap.inl ℝ Plane ℝ) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const s x)
  have hSpace : fderiv ℝ (fun y : Plane => vertical (y, s)) x v =
      fderiv ℝ vertical (x, s) space := by
    change fderiv ℝ (vertical ∘ fun y : Plane => (y,s)) x v = _
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, space] using
      congrArg (fun D : Plane →L[ℝ] ℂ => D v) (hVertical.hasFDerivAt.comp x hSpaceSlice).fderiv
  have hExterior : extDeriv A (x, s) ![time, space] =
      fderiv ℝ horizontal (x, s) time - fderiv ℝ vertical (x, s) space := by
    have hzero : (0 : Fin 2).removeNth (![time, space] : Fin 2 → PS) = ![space] := by
      funext j
      fin_cases j <;> rfl
    have hone : (1 : Fin 2).removeNth (![time, space] : Fin 2 → PS) = ![time] := by
      funext j
      fin_cases j <;> rfl
    have ht : (![time, space] : Fin 2 → PS) 0 = time := rfl
    have hv : (![time, space] : Fin 2 → PS) 1 = space := rfl
    rw [extDeriv_apply hA, Fin.sum_univ_two, hzero, hone, ht, hv]
    change (1 : ℤ) • fderiv ℝ horizontal (x, s) time +
      (-1 : ℤ) • fderiv ℝ vertical (x, s) space = _
    simp only [one_smul, neg_one_zsmul, sub_eq_add_neg]
  have hDerivEq : fderiv ℝ (fun z : Plane => vertical (z, s)) x v +
      extDeriv A (x, s) ![time, space] = fderiv ℝ horizontal (x, s) time := by
    rw [hSpace, hExterior]
    abel
  change HasDerivAt (fun t : ℝ => horizontal (x, t))
    (fderiv ℝ (fun z : Plane => vertical (z, s)) x v + extDeriv A (x, s) ![time, space]) s
  rw [hDerivEq]
  exact hTime

#print axioms cartan_time

end Knot036.Tail
end
