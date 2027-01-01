import SC24ClosedWedge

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

theorem scalar_wedge_closed (k : ℕ)
    (a : E → E [⋀^Fin 0]→L[ℝ] ℂ) (b : E → E [⋀^Fin k]→L[ℝ] ℂ)
    (U : Set E) (x : E) (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (hx : x ∈ U) (hU : UniqueDiffWithinAt ℝ U x)
    (hDa : extDerivWithin a U x = 0) (hDb : extDerivWithin b U x = 0) :
    extDerivWithin (fun y => complexWedge₀ k (a y) (b y)) U x = 0 := by
  rw [localWedgeLeibniz₀ k a b U x ha hb hx hU,hDa,hDb]
  ext v
  simp [complexWedge₁_apply,complexWedge₀]

theorem one_three_apply (a : E [⋀^Fin 1]→L[ℝ] ℂ)
    (b : E [⋀^Fin 3]→L[ℝ] ℂ) (v : Fin 4 → E) :
    complexWedge₁ 3 a b v =
      a (fun _ => v 0) * b ![v 1,v 2,v 3] -
      a (fun _ => v 1) * b ![v 0,v 2,v 3] +
      a (fun _ => v 2) * b ![v 0,v 1,v 3] -
      a (fun _ => v 3) * b ![v 0,v 1,v 2] := by
  have h0 : (0 : Fin 4).removeNth v = ![v 1,v 2,v 3] := by ext j; fin_cases j <;> rfl
  have h1 : (1 : Fin 4).removeNth v = ![v 0,v 2,v 3] := by ext j; fin_cases j <;> rfl
  have h2 : (2 : Fin 4).removeNth v = ![v 0,v 1,v 3] := by ext j; fin_cases j <;> rfl
  have h3 : (3 : Fin 4).removeNth v = ![v 0,v 1,v 2] := by ext j; fin_cases j <;> rfl
  rw [complexWedge₁_apply]
  simp [Fin.sum_univ_succ,h0,h1,h2,h3] <;> norm_num <;> abel

theorem one_three_coefficient_derivative
    (a : E → E [⋀^Fin 1]→L[ℝ] ℂ) (b : E → E [⋀^Fin 3]→L[ℝ] ℂ)
    (U : Set E) (x w : E)
    (ha : DifferentiableWithinAt ℝ a U x) (hb : DifferentiableWithinAt ℝ b U x)
    (hU : UniqueDiffWithinAt ℝ U x) (v : Fin 4 → E) :
    coeffDerivative 4 (fun y => complexWedge₁ 3 (a y) (b y)) U x w v =
      (a x (fun _ => v 0) * coeffDerivative 3 b U x w ![v 1,v 2,v 3] +
        b x ![v 1,v 2,v 3] * coeffDerivative 1 a U x w (fun _ => v 0)) -
      (a x (fun _ => v 1) * coeffDerivative 3 b U x w ![v 0,v 2,v 3] +
        b x ![v 0,v 2,v 3] * coeffDerivative 1 a U x w (fun _ => v 1)) +
      (a x (fun _ => v 2) * coeffDerivative 3 b U x w ![v 0,v 1,v 3] +
        b x ![v 0,v 1,v 3] * coeffDerivative 1 a U x w (fun _ => v 2)) -
      (a x (fun _ => v 3) * coeffDerivative 3 b U x w ![v 0,v 1,v 2] +
        b x ![v 0,v 1,v 2] * coeffDerivative 1 a U x w (fun _ => v 3)) := by
  have ha' (u : Fin 1 → E) := coefficient_hasFDerivWithinAt 1 a U x ha u
  have hb' (u : Fin 3 → E) := coefficient_hasFDerivWithinAt 3 b U x hb u
  have h := ((((ha' (fun _ => v 0)).mul (hb' ![v 1,v 2,v 3])).sub
    ((ha' (fun _ => v 1)).mul (hb' ![v 0,v 2,v 3]))).add
    ((ha' (fun _ => v 2)).mul (hb' ![v 0,v 1,v 3]))).sub
    ((ha' (fun _ => v 3)).mul (hb' ![v 0,v 1,v 2]))
  have hd := congrArg (fun L : E →L[ℝ] ℂ => L w) (h.fderivWithin hU)
  have he : (fun y => complexWedge₁ 3 (a y) (b y) v) =
      (fun y => a y (fun _ => v 0) * b y ![v 1,v 2,v 3] -
        a y (fun _ => v 1) * b y ![v 0,v 2,v 3] +
        a y (fun _ => v 2) * b y ![v 0,v 1,v 3] -
        a y (fun _ => v 3) * b y ![v 0,v 1,v 2]) := by
    funext y
    exact one_three_apply (a y) (b y) v
  unfold coeffDerivative
  rw [he]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousAlternatingMap.apply_apply,smul_eq_mul] at hd
  have hda (u : Fin 1 → E) := (ha' u).fderivWithin hU
  have hdb (u : Fin 3 → E) := (hb' u).fderivWithin hU
  simp only [hda,hdb,ContinuousLinearMap.comp_apply,ContinuousAlternatingMap.apply_apply]
  exact hd

theorem one_three_wedge_closed
    (a : E → E [⋀^Fin 1]→L[ℝ] ℂ) (b : E → E [⋀^Fin 3]→L[ℝ] ℂ)
    (U : Set E) (x : E) (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (hx : x ∈ U) (hU : UniqueDiffWithinAt ℝ U x)
    (hDa : extDerivWithin a U x = 0) (hDb : extDerivWithin b U x = 0) :
    extDerivWithin (fun y => complexWedge₁ 3 (a y) (b y)) U x = 0 := by
  have hax := (ha x hx).differentiableWithinAt (by simp)
  have hbx := (hb x hx).differentiableWithinAt (by simp)
  have hw := ((complexWedge₁_smooth ha hb) x hx).differentiableWithinAt (by simp)
  ext v
  have ha01 := congrArg (fun A : E [⋀^Fin 2]→L[ℝ] ℂ => A ![v 0,v 1]) hDa
  rw [extDerivWithin_apply_one_native a U x hax hU] at ha01
  simp [singletonVec_eq_const] at ha01
  have ha02 := congrArg (fun A : E [⋀^Fin 2]→L[ℝ] ℂ => A ![v 0,v 2]) hDa
  rw [extDerivWithin_apply_one_native a U x hax hU] at ha02
  simp [singletonVec_eq_const] at ha02
  have ha03 := congrArg (fun A : E [⋀^Fin 2]→L[ℝ] ℂ => A ![v 0,v 3]) hDa
  rw [extDerivWithin_apply_one_native a U x hax hU] at ha03
  simp [singletonVec_eq_const] at ha03
  have ha04 := congrArg (fun A : E [⋀^Fin 2]→L[ℝ] ℂ => A ![v 0,v 4]) hDa
  rw [extDerivWithin_apply_one_native a U x hax hU] at ha04
  simp [singletonVec_eq_const] at ha04
  have ha12 := congrArg (fun A : E [⋀^Fin 2]→L[ℝ] ℂ => A ![v 1,v 2]) hDa
  rw [extDerivWithin_apply_one_native a U x hax hU] at ha12
  simp [singletonVec_eq_const] at ha12
  have ha13 := congrArg (fun A : E [⋀^Fin 2]→L[ℝ] ℂ => A ![v 1,v 3]) hDa
  rw [extDerivWithin_apply_one_native a U x hax hU] at ha13
  simp [singletonVec_eq_const] at ha13
  have ha14 := congrArg (fun A : E [⋀^Fin 2]→L[ℝ] ℂ => A ![v 1,v 4]) hDa
  rw [extDerivWithin_apply_one_native a U x hax hU] at ha14
  simp [singletonVec_eq_const] at ha14
  have ha23 := congrArg (fun A : E [⋀^Fin 2]→L[ℝ] ℂ => A ![v 2,v 3]) hDa
  rw [extDerivWithin_apply_one_native a U x hax hU] at ha23
  simp [singletonVec_eq_const] at ha23
  have ha24 := congrArg (fun A : E [⋀^Fin 2]→L[ℝ] ℂ => A ![v 2,v 4]) hDa
  rw [extDerivWithin_apply_one_native a U x hax hU] at ha24
  simp [singletonVec_eq_const] at ha24
  have ha34 := congrArg (fun A : E [⋀^Fin 2]→L[ℝ] ℂ => A ![v 3,v 4]) hDa
  rw [extDerivWithin_apply_one_native a U x hax hU] at ha34
  simp [singletonVec_eq_const] at ha34
  have hb0123 := congrArg (fun A : E [⋀^Fin 4]→L[ℝ] ℂ => A ![v 0,v 1,v 2,v 3]) hDb
  rw [extDerivWithin_apply_three_native b U x hbx hU] at hb0123
  simp at hb0123
  have hb0124 := congrArg (fun A : E [⋀^Fin 4]→L[ℝ] ℂ => A ![v 0,v 1,v 2,v 4]) hDb
  rw [extDerivWithin_apply_three_native b U x hbx hU] at hb0124
  simp at hb0124
  have hb0134 := congrArg (fun A : E [⋀^Fin 4]→L[ℝ] ℂ => A ![v 0,v 1,v 3,v 4]) hDb
  rw [extDerivWithin_apply_three_native b U x hbx hU] at hb0134
  simp at hb0134
  have hb0234 := congrArg (fun A : E [⋀^Fin 4]→L[ℝ] ℂ => A ![v 0,v 2,v 3,v 4]) hDb
  rw [extDerivWithin_apply_three_native b U x hbx hU] at hb0234
  simp at hb0234
  have hb1234 := congrArg (fun A : E [⋀^Fin 4]→L[ℝ] ℂ => A ![v 1,v 2,v 3,v 4]) hDb
  rw [extDerivWithin_apply_three_native b U x hbx hU] at hb1234
  simp at hb1234
  rw [exterior_four_apply _ U x hw hU v]
  simp [one_three_coefficient_derivative a b U x _ hax hbx hU]
  linear_combination
    (b x ![v 2,v 3,v 4]) * ha01 - (b x ![v 1,v 3,v 4]) * ha02 + (b x ![v 1,v 2,v 4]) * ha03 - (b x ![v 1,v 2,v 3]) * ha04 + (b x ![v 0,v 3,v 4]) * ha12 - (b x ![v 0,v 2,v 4]) * ha13 + (b x ![v 0,v 2,v 3]) * ha14 + (b x ![v 0,v 1,v 4]) * ha23 - (b x ![v 0,v 1,v 3]) * ha24 + (b x ![v 0,v 1,v 2]) * ha34 - (a x (fun _ => v 4)) * hb0123 + (a x (fun _ => v 3)) * hb0124 - (a x (fun _ => v 2)) * hb0134 + (a x (fun _ => v 1)) * hb0234 - (a x (fun _ => v 0)) * hb1234

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
