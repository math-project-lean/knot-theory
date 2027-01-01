import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03OneTwoWedgeFormula
noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "A" k => (E [⋀^Fin k]→L[ℝ] ℂ)

def coeffDerivative (k : ℕ) (a : E → A k) (U : Set E)
    (x w : E) (v : Fin k → E) : ℂ :=
  fderivWithin ℝ (fun y => a y v) U x w

theorem coefficient_hasFDerivWithinAt (k : ℕ) (a : E → A k) (U : Set E) (x : E)
    (ha : DifferentiableWithinAt ℝ a U x) (v : Fin k → E) :
    HasFDerivWithinAt (fun y => a y v)
      ((ContinuousAlternatingMap.apply ℝ E ℂ v).comp (fderivWithin ℝ a U x)) U x :=
  (ContinuousAlternatingMap.apply ℝ E ℂ v).hasFDerivAt.comp_hasFDerivWithinAt x ha.hasFDerivWithinAt

theorem complexWedge₁₂_coefficientDerivative
    (a : E → A 1) (b : E → A 2) (U : Set E) (x w : E) (v : Fin 3 → E)
    (ha : DifferentiableWithinAt ℝ a U x) (hb : DifferentiableWithinAt ℝ b U x)
    (hU : UniqueDiffWithinAt ℝ U x) :
    coeffDerivative 3 (fun y => complexWedge₁ 2 (a y) (b y)) U x w v =
      (coeffDerivative 1 a U x w (fun _ => v 0) * b x ![v 1,v 2] +
        a x (fun _ => v 0) * coeffDerivative 2 b U x w ![v 1,v 2]) -
      (coeffDerivative 1 a U x w (fun _ => v 1) * b x ![v 0,v 2] +
        a x (fun _ => v 1) * coeffDerivative 2 b U x w ![v 0,v 2]) +
      (coeffDerivative 1 a U x w (fun _ => v 2) * b x ![v 0,v 1] +
        a x (fun _ => v 2) * coeffDerivative 2 b U x w ![v 0,v 1]) := by
  have A₀ := coefficient_hasFDerivWithinAt 1 a U x ha (fun _ => v 0)
  have A₁ := coefficient_hasFDerivWithinAt 1 a U x ha (fun _ => v 1)
  have A₂ := coefficient_hasFDerivWithinAt 1 a U x ha (fun _ => v 2)
  have B₀ := coefficient_hasFDerivWithinAt 2 b U x hb ![v 1,v 2]
  have B₁ := coefficient_hasFDerivWithinAt 2 b U x hb ![v 0,v 2]
  have B₂ := coefficient_hasFDerivWithinAt 2 b U x hb ![v 0,v 1]
  have H := (((A₀.mul B₀).sub (A₁.mul B₁)).add (A₂.mul B₂))
  have he : (fun y => complexWedge₁ 2 (a y) (b y) v) =
    ((fun y => a y (fun _ => v 0)) * (fun y => b y ![v 1,v 2]) -
     (fun y => a y (fun _ => v 1)) * (fun y => b y ![v 0,v 2]) +
     (fun y => a y (fun _ => v 2)) * (fun y => b y ![v 0,v 1])) :=
    funext (fun y => complexWedge₁₂_apply (a y) (b y) v)
  unfold coeffDerivative
  rw [he,H.fderivWithin hU,A₀.fderivWithin hU,A₁.fderivWithin hU,A₂.fderivWithin hU,
    B₀.fderivWithin hU,B₁.fderivWithin hU,B₂.fderivWithin hU]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

#print axioms complexWedge₁₂_coefficientDerivative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
