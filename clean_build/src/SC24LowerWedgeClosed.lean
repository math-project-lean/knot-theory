import SC24LowerWedgeBase

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
open Set
open scoped ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
open SC03
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem one_one_apply (a b : E [⋀^Fin 1]→L[ℝ] ℂ) (v : Fin 2 → E) :
    complexWedge₁ 1 a b v =
      a (fun _ => v 0) * b (fun _ => v 1) - a (fun _ => v 1) * b (fun _ => v 0) := by
  have h0 : (0 : Fin 2).removeNth v = fun _ => v 1 := by ext j; fin_cases j <;> rfl
  have h1 : (1 : Fin 2).removeNth v = fun _ => v 0 := by ext j; fin_cases j <;> rfl
  rw [complexWedge₁_apply]
  simp [Fin.sum_univ_succ,h0,h1] <;> ring

theorem one_one_coefficient_derivative
    (a b : E → E [⋀^Fin 1]→L[ℝ] ℂ) (U : Set E) (x w : E)
    (ha : DifferentiableWithinAt ℝ a U x) (hb : DifferentiableWithinAt ℝ b U x)
    (hU : UniqueDiffWithinAt ℝ U x) (v : Fin 2 → E) :
    coeffDerivative 2 (fun y => complexWedge₁ 1 (a y) (b y)) U x w v =
      (a x (fun _ => v 0) * coeffDerivative 1 b U x w (fun _ => v 1) +
        b x (fun _ => v 1) * coeffDerivative 1 a U x w (fun _ => v 0)) -
      (a x (fun _ => v 1) * coeffDerivative 1 b U x w (fun _ => v 0) +
        b x (fun _ => v 0) * coeffDerivative 1 a U x w (fun _ => v 1)) := by
  have ha' (u : Fin 1 → E) := coefficient_hasFDerivWithinAt 1 a U x ha u
  have hb' (u : Fin 1 → E) := coefficient_hasFDerivWithinAt 1 b U x hb u
  have h := ((ha' (fun _ => v 0)).mul (hb' (fun _ => v 1))).sub
    ((ha' (fun _ => v 1)).mul (hb' (fun _ => v 0)))
  have hd := congrArg (fun L : E →L[ℝ] ℂ => L w) (h.fderivWithin hU)
  have he : (fun y => complexWedge₁ 1 (a y) (b y) v) =
      (fun y => a y (fun _ => v 0) * b y (fun _ => v 1) -
        a y (fun _ => v 1) * b y (fun _ => v 0)) := by
    funext y
    exact one_one_apply (a y) (b y) v
  unfold coeffDerivative
  rw [he]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousAlternatingMap.apply_apply,smul_eq_mul] at hd
  have hda (u : Fin 1 → E) := (ha' u).fderivWithin hU
  have hdb (u : Fin 1 → E) := (hb' u).fderivWithin hU
  simp only [hda,hdb,ContinuousLinearMap.comp_apply,ContinuousAlternatingMap.apply_apply]
  exact hd

theorem one_one_wedge_closed
    (a b : E → E [⋀^Fin 1]→L[ℝ] ℂ) (U : Set E) (x : E)
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (hx : x ∈ U) (hU : UniqueDiffWithinAt ℝ U x)
    (hDa : extDerivWithin a U x = 0) (hDb : extDerivWithin b U x = 0) :
    extDerivWithin (fun y => complexWedge₁ 1 (a y) (b y)) U x = 0 := by
  have hax := (ha x hx).differentiableWithinAt (by simp)
  have hbx := (hb x hx).differentiableWithinAt (by simp)
  have hw := ((complexWedge₁_smooth ha hb) x hx).differentiableWithinAt (by simp)
  ext v
  have ha01 := congrArg (fun A : E [⋀^Fin 2]→L[ℝ] ℂ => A ![v 0,v 1]) hDa
  have ha02 := congrArg (fun A : E [⋀^Fin 2]→L[ℝ] ℂ => A ![v 0,v 2]) hDa
  have ha12 := congrArg (fun A : E [⋀^Fin 2]→L[ℝ] ℂ => A ![v 1,v 2]) hDa
  have hb01 := congrArg (fun A : E [⋀^Fin 2]→L[ℝ] ℂ => A ![v 0,v 1]) hDb
  have hb02 := congrArg (fun A : E [⋀^Fin 2]→L[ℝ] ℂ => A ![v 0,v 2]) hDb
  have hb12 := congrArg (fun A : E [⋀^Fin 2]→L[ℝ] ℂ => A ![v 1,v 2]) hDb
  rw [extDerivWithin_apply_one_native a U x hax hU] at ha01 ha02 ha12
  rw [extDerivWithin_apply_one_native b U x hbx hU] at hb01 hb02 hb12
  simp [singletonVec_eq_const] at ha01 ha02 ha12 hb01 hb02 hb12
  rw [extDerivWithin_apply_two_native _ U x hw hU v]
  simp [one_one_coefficient_derivative a b U x _ hax hbx hU]
  linear_combination (b x (fun _ => v 2))*ha01 - (b x (fun _ => v 1))*ha02 +
    (b x (fun _ => v 0))*ha12 - (a x (fun _ => v 2))*hb01 +
    (a x (fun _ => v 1))*hb02 - (a x (fun _ => v 0))*hb12

theorem one_two_wedge_closed
    (a : E → E [⋀^Fin 1]→L[ℝ] ℂ) (b : E → E [⋀^Fin 2]→L[ℝ] ℂ)
    (U : Set E) (x : E) (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (hx : x ∈ U) (hU : UniqueDiffWithinAt ℝ U x)
    (hDa : extDerivWithin a U x = 0) (hDb : extDerivWithin b U x = 0) :
    extDerivWithin (fun y => complexWedge₁ 2 (a y) (b y)) U x = 0 := by
  rw [localWedgeLeibniz₁₂ a b U x ha hb hx hU,hDa,hDb]
  ext v
  simp [complexWedge₂₂_apply,complexWedge₁_apply]

theorem lowerWedge_closed (s : LowerSplit)
    (a : E → E [⋀^Fin s.left]→L[ℝ] ℂ)
    (b : E → E [⋀^Fin s.right]→L[ℝ] ℂ)
    (U : Set E) (x : E) (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (hx : x ∈ U) (hU : UniqueDiffWithinAt ℝ U x)
    (hDa : extDerivWithin a U x = 0) (hDb : extDerivWithin b U x = 0) :
    extDerivWithin (fun y => lowerWedge s (a y) (b y)) U x = 0 := by
  cases s
  · exact scalar_wedge_closed 1 a b U x ha hb hx hU hDa hDb
  · exact scalar_wedge_closed 1 b a U x hb ha hx hU hDb hDa
  · exact scalar_wedge_closed 2 a b U x ha hb hx hU hDa hDb
  · exact one_one_wedge_closed a b U x ha hb hx hU hDa hDb
  · exact scalar_wedge_closed 2 b a U x hb ha hx hU hDb hDa
  · exact scalar_wedge_closed 3 a b U x ha hb hx hU hDa hDb
  · exact one_two_wedge_closed a b U x ha hb hx hU hDa hDb
  · exact one_two_wedge_closed b a U x hb ha hx hU hDb hDa
  · exact scalar_wedge_closed 3 b a U x hb ha hx hU hDb hDa

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
