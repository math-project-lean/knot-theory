import FormExterior036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open scoped BigOperators

namespace Knot036.Tail

open Knot036.Chart

private abbrev PrismSpace := Plane × ℝ

/-- For a closed form on a product with a real parameter, differentiating the
horizontal component in the parameter agrees with the horizontal exterior
derivative of the component obtained by inserting the parameter direction. -/
theorem prism_differential {k : ℕ}
    (a : Plane × ℝ → (Plane × ℝ) [⋀^Fin (k + 1)]→L[ℝ] ℂ)
    (x : Plane) (t : ℝ) (ha : DifferentiableAt ℝ a (x, t))
    (hc : extDeriv a (x, t) = 0) (v : Fin (k + 1) → Plane) :
    (extDeriv (fun y : Plane ↦
      ((a (y, t)).curryLeft (0, 1)).compContinuousLinearMap
        (ContinuousLinearMap.inl ℝ Plane ℝ)) x) v =
      fderiv ℝ (fun y : Plane × ℝ ↦ a y (fun i ↦ (v i, 0))) (x, t) (0, 1) := by
  let e : PrismSpace := (0, 1)
  let inl : Plane →L[ℝ] PrismSpace := ContinuousLinearMap.inl ℝ Plane ℝ
  let slice : Plane → PrismSpace := fun y ↦ (y, t)
  have hslice : HasFDerivAt slice inl x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x)
  let beta : Plane → Plane [⋀^Fin k]→L[ℝ] ℂ :=
    fun y ↦ ((a (slice y)).curryLeft e).compContinuousLinearMap inl
  let curry :
      (PrismSpace [⋀^Fin (k + 1)]→L[ℝ] ℂ) →L[ℝ]
        (PrismSpace →L[ℝ] PrismSpace [⋀^Fin k]→L[ℝ] ℂ) :=
    ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap
  let restrictForm :
      (PrismSpace [⋀^Fin (k + 1)]→L[ℝ] ℂ) →L[ℝ] (Plane [⋀^Fin k]→L[ℝ] ℂ) :=
    (ContinuousAlternatingMap.compContinuousLinearMapCLM inl).comp
      ((ContinuousLinearMap.apply ℝ (PrismSpace [⋀^Fin k]→L[ℝ] ℂ) e).comp curry)
  have hbeta : DifferentiableAt ℝ beta x := by
    change DifferentiableAt ℝ (restrictForm ∘ (a ∘ slice)) x
    exact restrictForm.differentiableAt.comp x (ha.comp x hslice.differentiableAt)
  let w : Fin (k + 2) → PrismSpace := Fin.cons e (fun i ↦ (v i, 0))
  have hremoveZero : (0 : Fin (k + 2)).removeNth w = fun i ↦ (v i, 0) := by
    funext i
    simp only [Fin.removeNth_apply, Fin.zero_succAbove, w, Fin.cons_succ]
  have hremoveSucc (i : Fin (k + 1)) :
      i.succ.removeNth w = Fin.cons e (fun j ↦ (i.removeNth v j, 0)) := by
    funext j
    cases j using Fin.cases with
    | zero =>
        simp only [Fin.removeNth_apply, Fin.succ_succAbove_zero, w, Fin.cons_zero]
    | succ j =>
        simp only [Fin.removeNth_apply, Fin.succ_succAbove_succ, w, Fin.cons_succ]
  have hcoord (i : Fin (k + 1)) :
      fderiv ℝ (fun y ↦ beta y (i.removeNth v)) x (v i) =
        fderiv ℝ (fun y ↦ a y (i.succ.removeNth w)) (x, t) (w i.succ) := by
    let g : PrismSpace → ℂ := fun y ↦ a y (i.succ.removeNth w)
    let ev := ContinuousAlternatingMap.apply ℝ PrismSpace ℂ (i.succ.removeNth w)
    have hg : DifferentiableAt ℝ g (slice x) := by
      change DifferentiableAt ℝ (ev ∘ a) (x, t)
      exact ev.differentiableAt.comp (x, t) ha
    have hfun : (fun y ↦ beta y (i.removeNth v)) = g ∘ slice := by
      funext y
      change (((a (slice y)).curryLeft e).compContinuousLinearMap inl) (i.removeNth v) =
        a (slice y) (i.succ.removeNth w)
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousAlternatingMap.curryLeft_apply_apply, hremoveSucc i]
      rfl
    rw [hfun, (hg.hasFDerivAt.comp x hslice).fderiv]
    simp only [ContinuousLinearMap.comp_apply, w, Fin.cons_succ, inl,
      ContinuousLinearMap.inl_apply]
    rfl
  have hhead :
      (-1 : ℤ) ^ (0 : Fin (k + 2)).val •
        fderiv ℝ (fun y ↦ a y ((0 : Fin (k + 2)).removeNth w)) (x, t) (w 0) =
        fderiv ℝ (fun y ↦ a y (fun i ↦ (v i, 0))) (x, t) e := by
    simp only [Fin.val_zero, pow_zero, one_smul, hremoveZero, w, Fin.cons_zero]
  have htail : (∑ i : Fin (k + 1), (-1 : ℤ) ^ i.succ.val •
      fderiv ℝ (fun y ↦ a y (i.succ.removeNth w)) (x, t) (w i.succ)) =
      -extDeriv beta x v := by
    rw [extDeriv_apply hbeta v, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, hcoord i]
  have hclosed : extDeriv a (x, t) w = 0 := by
    rw [hc] <;> rfl
  have hsplit := (extDeriv_apply ha w).symm.trans hclosed
  rw [Fin.sum_univ_succ, hhead, htail] at hsplit
  change extDeriv beta x v = fderiv ℝ (fun y ↦ a y (fun i ↦ (v i, 0))) (x, t) e
  exact (eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using hsplit)).symm

#print axioms prism_differential

end Knot036.Tail
