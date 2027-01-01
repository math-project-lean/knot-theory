import SC24TopWedgeClosed

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
open Set
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
open SC03
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def topWedge (p : Fin 5) :
    E [⋀^Fin p.val]→L[ℝ] ℂ → E [⋀^Fin (4-p.val)]→L[ℝ] ℂ → E [⋀^Fin 4]→L[ℝ] ℂ :=
  match p with
  | ⟨0,_⟩ => complexWedge₀ 4
  | ⟨1,_⟩ => complexWedge₁ 3
  | ⟨2,_⟩ => complexWedge₂₂
  | ⟨3,_⟩ => fun a b => -complexWedge₁ 3 b a
  | ⟨4,_⟩ => fun a b => complexWedge₀ 4 b a
  | ⟨Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ _)))), h⟩ => by omega

theorem topWedge_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : Fin 5) (a : E [⋀^Fin p.val]→L[ℝ] ℂ)
    (b : E [⋀^Fin (4-p.val)]→L[ℝ] ℂ) (L : F →L[ℝ] E) :
    (topWedge p a b).compContinuousLinearMap L =
      topWedge p (a.compContinuousLinearMap L) (b.compContinuousLinearMap L) := by
  fin_cases p
  · exact complexWedge₀_comp 4 a b L
  · exact complexWedge₁_comp 3 a b L
  · exact complexWedge₂₂_comp a b L
  · change (-complexWedge₁ 3 b a).compContinuousLinearMap L =
      -complexWedge₁ 3 (b.compContinuousLinearMap L) (a.compContinuousLinearMap L)
    have h := congrArg Neg.neg (complexWedge₁_comp 3 b a L)
    exact h
  · exact complexWedge₀_comp 4 b a L

theorem topWedge_smooth
    (p : Fin 5) {U : Set E}
    (a : E → E [⋀^Fin p.val]→L[ℝ] ℂ)
    (b : E → E [⋀^Fin (4-p.val)]→L[ℝ] ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    ContDiffOn ℝ ∞ (fun y => topWedge p (a y) (b y)) U := by
  fin_cases p
  · exact complexWedge₀_smooth 4 a b U ha hb
  · exact complexWedge₁_smooth ha hb
  · exact complexWedge₂₂_smooth ha hb
  · exact (complexWedge₁_smooth hb ha).neg
  · exact complexWedge₀_smooth 4 b a U hb ha

theorem exterior_closed_neg (k : ℕ) (a : E → E [⋀^Fin k]→L[ℝ] ℂ)
    (U : Set E) (x : E) (ha : DifferentiableWithinAt ℝ a U x)
    (hU : UniqueDiffWithinAt ℝ U x) (hD : extDerivWithin a U x = 0) :
    extDerivWithin (fun y => -a y) U x = 0 := by
  have he : (fun y => -a y) = (-1 : ℝ) • a := by
    funext y
    exact (neg_one_smul ℝ (a y)).symm
  rw [he,extDerivWithin_smul]
  · simp [hD]
  · exact hU

theorem topWedge_closed (p : Fin 5)
    (a : E → E [⋀^Fin p.val]→L[ℝ] ℂ)
    (b : E → E [⋀^Fin (4-p.val)]→L[ℝ] ℂ)
    (U : Set E) (x : E) (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (hx : x ∈ U) (hU : UniqueDiffWithinAt ℝ U x)
    (hDa : extDerivWithin a U x = 0) (hDb : extDerivWithin b U x = 0) :
    extDerivWithin (fun y => topWedge p (a y) (b y)) U x = 0 := by
  fin_cases p
  · exact scalar_wedge_closed 4 a b U x ha hb hx hU hDa hDb
  · exact one_three_wedge_closed a b U x ha hb hx hU hDa hDb
  · exact middle_wedge_closed a b U x ha hb hx hU hDa hDb
  · exact exterior_closed_neg 4 (fun y => complexWedge₁ 3 (b y) (a y)) U x
      (((complexWedge₁_smooth hb ha) x hx).differentiableWithinAt (by simp)) hU
      (one_three_wedge_closed b a U x hb ha hx hU hDb hDa)
  · exact scalar_wedge_closed 4 b a U x hb ha hx hU hDb hDa

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
