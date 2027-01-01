import SC24ClosedSimplexStokes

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

theorem wedge_coefficient_derivative
    (a b : E → E [⋀^Fin 2]→L[ℝ] ℂ) (U : Set E) (x w : E)
    (ha : DifferentiableWithinAt ℝ a U x) (hb : DifferentiableWithinAt ℝ b U x)
    (hU : UniqueDiffWithinAt ℝ U x) (v : Fin 4 → E) :
    coeffDerivative 4 (fun y => complexWedge₂₂ (a y) (b y)) U x w v =
      (a x ![v 0,v 1] * coeffDerivative 2 b U x w ![v 2,v 3] +
        b x ![v 2,v 3] * coeffDerivative 2 a U x w ![v 0,v 1]) -
      (a x ![v 0,v 2] * coeffDerivative 2 b U x w ![v 1,v 3] +
        b x ![v 1,v 3] * coeffDerivative 2 a U x w ![v 0,v 2]) +
      (a x ![v 0,v 3] * coeffDerivative 2 b U x w ![v 1,v 2] +
        b x ![v 1,v 2] * coeffDerivative 2 a U x w ![v 0,v 3]) +
      (a x ![v 2,v 3] * coeffDerivative 2 b U x w ![v 0,v 1] +
        b x ![v 0,v 1] * coeffDerivative 2 a U x w ![v 2,v 3]) -
      (a x ![v 1,v 3] * coeffDerivative 2 b U x w ![v 0,v 2] +
        b x ![v 0,v 2] * coeffDerivative 2 a U x w ![v 1,v 3]) +
      (a x ![v 1,v 2] * coeffDerivative 2 b U x w ![v 0,v 3] +
        b x ![v 0,v 3] * coeffDerivative 2 a U x w ![v 1,v 2]) := by
  have ha' (u : Fin 2 → E) := coefficient_hasFDerivWithinAt 2 a U x ha u
  have hb' (u : Fin 2 → E) := coefficient_hasFDerivWithinAt 2 b U x hb u
  have h := (((((ha' ![v 0,v 1]).mul (hb' ![v 2,v 3])).sub
    ((ha' ![v 0,v 2]).mul (hb' ![v 1,v 3]))).add
    ((ha' ![v 0,v 3]).mul (hb' ![v 1,v 2]))).add
    ((ha' ![v 2,v 3]).mul (hb' ![v 0,v 1]))).sub
    ((ha' ![v 1,v 3]).mul (hb' ![v 0,v 2]))
  have h' := h.add ((ha' ![v 1,v 2]).mul (hb' ![v 0,v 3]))
  have hd := congrArg (fun L : E →L[ℝ] ℂ => L w) (h'.fderivWithin hU)
  have he : (fun y => (complexWedge₂₂ (a y) (b y)) v) =
      (fun y => a y ![v 0,v 1] * b y ![v 2,v 3] -
        a y ![v 0,v 2] * b y ![v 1,v 3] +
        a y ![v 0,v 3] * b y ![v 1,v 2] +
        a y ![v 2,v 3] * b y ![v 0,v 1] -
        a y ![v 1,v 3] * b y ![v 0,v 2] +
        a y ![v 1,v 2] * b y ![v 0,v 3]) := by
    funext y
    exact complexWedge₂₂_apply (a y) (b y) v
  unfold coeffDerivative
  rw [he]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousAlternatingMap.apply_apply, smul_eq_mul] at hd
  have hda (u : Fin 2 → E) := (ha' u).fderivWithin hU
  have hdb (u : Fin 2 → E) := (hb' u).fderivWithin hU
  simp only [hda, hdb, ContinuousLinearMap.comp_apply,
    ContinuousAlternatingMap.apply_apply]
  exact hd


theorem exterior_four_apply
    (a : E → E [⋀^Fin 4]→L[ℝ] ℂ) (U : Set E) (x : E)
    (ha : DifferentiableWithinAt ℝ a U x)
    (hU : UniqueDiffWithinAt ℝ U x) (v : Fin 5 → E) :
    (extDerivWithin a U x) v =
      coeffDerivative 4 a U x (v 0) ![v 1,v 2,v 3,v 4] -
      coeffDerivative 4 a U x (v 1) ![v 0,v 2,v 3,v 4] +
      coeffDerivative 4 a U x (v 2) ![v 0,v 1,v 3,v 4] -
      coeffDerivative 4 a U x (v 3) ![v 0,v 1,v 2,v 4] +
      coeffDerivative 4 a U x (v 4) ![v 0,v 1,v 2,v 3] := by
  have h0 : (0 : Fin 5).removeNth v = ![v 1,v 2,v 3,v 4] := by
    ext j
    fin_cases j <;> rfl
  have h1 : (1 : Fin 5).removeNth v = ![v 0,v 2,v 3,v 4] := by
    ext j
    fin_cases j <;> rfl
  have h2 : (2 : Fin 5).removeNth v = ![v 0,v 1,v 3,v 4] := by
    ext j
    fin_cases j <;> rfl
  have h3 : (3 : Fin 5).removeNth v = ![v 0,v 1,v 2,v 4] := by
    ext j
    fin_cases j <;> rfl
  have h4 : (4 : Fin 5).removeNth v = ![v 0,v 1,v 2,v 3] := by
    ext j
    fin_cases j <;> rfl
  rw [extDerivWithin_apply ha hU]
  simp [Fin.sum_univ_succ, h0,h1,h2,h3,h4, coeffDerivative] <;> norm_num <;> abel


/-- The ordinary middle wedge of two closed coefficient forms is closed
in every ambient dimension, including the five-dimensional prism. -/
theorem middle_wedge_closed
    (a b : E → E [⋀^Fin 2]→L[ℝ] ℂ) (U : Set E) (x : E)
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (hx : x ∈ U) (hU : UniqueDiffWithinAt ℝ U x)
    (hDa : extDerivWithin a U x = 0) (hDb : extDerivWithin b U x = 0) :
    extDerivWithin (fun y => complexWedge₂₂ (a y) (b y)) U x = 0 := by
  have hax := (ha x hx).differentiableWithinAt (by simp)
  have hbx := (hb x hx).differentiableWithinAt (by simp)
  have hw := ((complexWedge₂₂_smooth ha hb) x hx).differentiableWithinAt (by simp)
  ext v
  have ha012 := congrArg (fun A : E [⋀^Fin 3]→L[ℝ] ℂ => A ![v 0,v 1,v 2]) hDa
  rw [extDerivWithin_apply_two_native a U x hax hU] at ha012
  simp at ha012
  have ha013 := congrArg (fun A : E [⋀^Fin 3]→L[ℝ] ℂ => A ![v 0,v 1,v 3]) hDa
  rw [extDerivWithin_apply_two_native a U x hax hU] at ha013
  simp at ha013
  have ha014 := congrArg (fun A : E [⋀^Fin 3]→L[ℝ] ℂ => A ![v 0,v 1,v 4]) hDa
  rw [extDerivWithin_apply_two_native a U x hax hU] at ha014
  simp at ha014
  have ha023 := congrArg (fun A : E [⋀^Fin 3]→L[ℝ] ℂ => A ![v 0,v 2,v 3]) hDa
  rw [extDerivWithin_apply_two_native a U x hax hU] at ha023
  simp at ha023
  have ha024 := congrArg (fun A : E [⋀^Fin 3]→L[ℝ] ℂ => A ![v 0,v 2,v 4]) hDa
  rw [extDerivWithin_apply_two_native a U x hax hU] at ha024
  simp at ha024
  have ha034 := congrArg (fun A : E [⋀^Fin 3]→L[ℝ] ℂ => A ![v 0,v 3,v 4]) hDa
  rw [extDerivWithin_apply_two_native a U x hax hU] at ha034
  simp at ha034
  have ha123 := congrArg (fun A : E [⋀^Fin 3]→L[ℝ] ℂ => A ![v 1,v 2,v 3]) hDa
  rw [extDerivWithin_apply_two_native a U x hax hU] at ha123
  simp at ha123
  have ha124 := congrArg (fun A : E [⋀^Fin 3]→L[ℝ] ℂ => A ![v 1,v 2,v 4]) hDa
  rw [extDerivWithin_apply_two_native a U x hax hU] at ha124
  simp at ha124
  have ha134 := congrArg (fun A : E [⋀^Fin 3]→L[ℝ] ℂ => A ![v 1,v 3,v 4]) hDa
  rw [extDerivWithin_apply_two_native a U x hax hU] at ha134
  simp at ha134
  have ha234 := congrArg (fun A : E [⋀^Fin 3]→L[ℝ] ℂ => A ![v 2,v 3,v 4]) hDa
  rw [extDerivWithin_apply_two_native a U x hax hU] at ha234
  simp at ha234
  have hb012 := congrArg (fun A : E [⋀^Fin 3]→L[ℝ] ℂ => A ![v 0,v 1,v 2]) hDb
  rw [extDerivWithin_apply_two_native b U x hbx hU] at hb012
  simp at hb012
  have hb013 := congrArg (fun A : E [⋀^Fin 3]→L[ℝ] ℂ => A ![v 0,v 1,v 3]) hDb
  rw [extDerivWithin_apply_two_native b U x hbx hU] at hb013
  simp at hb013
  have hb014 := congrArg (fun A : E [⋀^Fin 3]→L[ℝ] ℂ => A ![v 0,v 1,v 4]) hDb
  rw [extDerivWithin_apply_two_native b U x hbx hU] at hb014
  simp at hb014
  have hb023 := congrArg (fun A : E [⋀^Fin 3]→L[ℝ] ℂ => A ![v 0,v 2,v 3]) hDb
  rw [extDerivWithin_apply_two_native b U x hbx hU] at hb023
  simp at hb023
  have hb024 := congrArg (fun A : E [⋀^Fin 3]→L[ℝ] ℂ => A ![v 0,v 2,v 4]) hDb
  rw [extDerivWithin_apply_two_native b U x hbx hU] at hb024
  simp at hb024
  have hb034 := congrArg (fun A : E [⋀^Fin 3]→L[ℝ] ℂ => A ![v 0,v 3,v 4]) hDb
  rw [extDerivWithin_apply_two_native b U x hbx hU] at hb034
  simp at hb034
  have hb123 := congrArg (fun A : E [⋀^Fin 3]→L[ℝ] ℂ => A ![v 1,v 2,v 3]) hDb
  rw [extDerivWithin_apply_two_native b U x hbx hU] at hb123
  simp at hb123
  have hb124 := congrArg (fun A : E [⋀^Fin 3]→L[ℝ] ℂ => A ![v 1,v 2,v 4]) hDb
  rw [extDerivWithin_apply_two_native b U x hbx hU] at hb124
  simp at hb124
  have hb134 := congrArg (fun A : E [⋀^Fin 3]→L[ℝ] ℂ => A ![v 1,v 3,v 4]) hDb
  rw [extDerivWithin_apply_two_native b U x hbx hU] at hb134
  simp at hb134
  have hb234 := congrArg (fun A : E [⋀^Fin 3]→L[ℝ] ℂ => A ![v 2,v 3,v 4]) hDb
  rw [extDerivWithin_apply_two_native b U x hbx hU] at hb234
  simp at hb234
  rw [exterior_four_apply _ U x hw hU v]
  simp [wedge_coefficient_derivative a b U x _ hax hbx hU]
  linear_combination
    (b x ![v 3,v 4]) * ha012 - (b x ![v 2,v 4]) * ha013 + (b x ![v 2,v 3]) * ha014 + (b x ![v 1,v 4]) * ha023 - (b x ![v 1,v 3]) * ha024 + (b x ![v 1,v 2]) * ha034 - (b x ![v 0,v 4]) * ha123 + (b x ![v 0,v 3]) * ha124 - (b x ![v 0,v 2]) * ha134 + (b x ![v 0,v 1]) * ha234 + (a x ![v 3,v 4]) * hb012 - (a x ![v 2,v 4]) * hb013 + (a x ![v 2,v 3]) * hb014 + (a x ![v 1,v 4]) * hb023 - (a x ![v 1,v 3]) * hb024 + (a x ![v 1,v 2]) * hb034 - (a x ![v 0,v 4]) * hb123 + (a x ![v 0,v 3]) * hb124 - (a x ![v 0,v 2]) * hb134 + (a x ![v 0,v 1]) * hb234

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
