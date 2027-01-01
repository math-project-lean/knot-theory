import TurnDifferential036
import AssembleMotion036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


theorem phase_plain (a d e h : Axis2 → ℝ) (f g P : Axis2 → Axis2)
    (Q : Axis2 → Axis2 →L[ℝ] Axis2) (x : Axis2) (hd : DifferentiableAt ℝ Q x)
    (hn : ∀ z, ‖Q x z‖ = ‖z‖) (hs : (Q x).det * (Q x).det = 1)
    (ho : (Q x).det * (fderiv ℝ P x).det = |(fderiv ℝ P x).det|)
    (hc : ∀ v z, fderiv ℝ Q x v z +
        pairRead e h (P x) (fderiv ℝ P x v) • planeTurn (Q x z) =
      Q x (pairRead a d x v • planeTurn z))
    (he : ∀ᶠ y in 𝓝 x, g (P y) = Q y (f y)) :
    phaseCompatible (fun y => 1 * a y) (fun y => 1 * d y) (fun y => 1 * e y)
      (fun y => 1 * h y) f g P x := by
  simp only [one_mul]
  refine ⟨Q,hd,he,?_,hs,ho,hc⟩
  rw [normTwo_sq,normTwo_sq, hn]

theorem phase_power (n : ℕ) (a d e h : Axis2 → ℝ) (f g P : Axis2 → Axis2)
    (Q : Axis2 → Axis2 →L[ℝ] Axis2) (x : Axis2) (hd : DifferentiableAt ℝ Q x)
    (hn : ∀ z, ‖Q x z‖ = ‖z‖) (hs : ∀ᶠ y in 𝓝 x, (Q y).det * (Q y).det = 1)
    (ho : (Q x).det * (fderiv ℝ P x).det = |(fderiv ℝ P x).det|)
    (hc : ∀ v z, fderiv ℝ Q x v z +
        pairRead e h (P x) (fderiv ℝ P x v) • planeTurn (Q x z) =
      Q x (pairRead a d x v • planeTurn z))
    (he : ∀ᶠ y in 𝓝 x, g (P y) = turnPower n (Q y) (f y)) :
    phaseCompatible (fun y => n * a y) (fun y => n * d y) (fun y => n * e y)
      (fun y => n * h y) f g P x := by
  have hi := hs.self_of_nhds
  have h₀ : ‖Q x (axialBasis 0)‖ = 1 := (hn _).trans ((EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 0)
  have hD := turnPower_det n (Q x) h₀
  refine ⟨(fun y => turnPower n (Q y)),
    ((turnPower_smooth n).contDiffAt.differentiableAt (by simp)).comp x hd, he,?_,?_,?_,?_⟩
  · rw [normTwo_sq,normTwo_sq,turnPower_norm n (Q x) h₀ hi]
  · rw [hD]; exact hi
  · rw [hD]; exact ho
  · intro v z
    have hmul (a d : Axis2 → ℝ) (y w : Axis2) :
        pairRead (fun r => n * a r) (fun r => n * d r) y w = n * pairRead a d y w := by
      unfold pairRead
      ring
    rw [hmul,hmul]
    exact turnPower_connection n Q x v _ _ hd hs hn (hc v) z
#print axioms phase_plain
#print axioms phase_power
end Knot036.Chart
end
