import BlockFrames036
import PhaseGauge036
import PairMotion036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


def restrictFrame (L : Plane →L[ℝ] Axis2) (J : Axis2 →L[ℝ] Plane) :
    TangentMat →L[ℝ] Axis2 →L[ℝ] Axis2 :=
  ((ContinuousLinearMap.compL ℝ Axis2 Plane Axis2).flip J).comp
    ((ContinuousLinearMap.compL ℝ Plane Plane Axis2) L)

theorem restrict_frame_apply (L : Plane →L[ℝ] Axis2) (J : Axis2 →L[ℝ] Plane)
    (M : TangentMat) (v : Axis2) :
    restrictFrame L J M v = L (M (J v)) := rfl

theorem restrict_smooth (L : Plane →L[ℝ] Axis2) (J : Axis2 →L[ℝ] Plane)
    (B : Plane → TangentMat) (x : Axis2) (h : ContDiffAt ℝ ∞ B (axisBase x)) :
    ContDiffAt ℝ ∞ (fun u => restrictFrame L J (B (axisBase u))) x :=
  (restrictFrame L J).contDiff.contDiffAt.comp x (h.comp x inclAxis.contDiff.contDiffAt)

theorem restrict_transition (L : Plane →L[ℝ] Axis2) (J : Axis2 →L[ℝ] Plane)
    (hl : ∀ z, L (J z) = z) (B : Plane → TangentMat) (D E : TangentMat)
    (a b : ℝ) (x v : Axis2)
    (hd : DifferentiableAt ℝ B (axisBase x))
    (h : fderiv ℝ B (axisBase x) (axisBase v) + E * B (axisBase x) = B (axisBase x) * D)
    (hi : ∀ z, B (axisBase x) (J z) = J (restrictFrame L J (B (axisBase x)) z))
    (ha : ∀ z, D (J z) = J (a • planeTurn z))
    (hb : ∀ z, E (J z) = J (b • planeTurn z)) (z : Axis2) :
    let Q := fun u => restrictFrame L J (B (axisBase u))
    fderiv ℝ Q x v z + b • planeTurn (Q x z) = Q x (a • planeTurn z) := by
  change DifferentiableAt ℝ B (inclAxis x) at hd
  let A := restrictFrame L J
  have h₁ := hd.comp x inclAxis.differentiableAt
  have h₂ : fderiv ℝ (A ∘ B ∘ ⇑inclAxis) x v = A (fderiv ℝ B (axisBase x) (axisBase v)) := by
    rw [fderiv_comp x A.differentiableAt h₁, fderiv_comp x hd inclAxis.differentiableAt,
      A.fderiv,inclAxis.fderiv]
    rfl
  have hv := congrArg (fun T : TangentMat => L (T (J z))) h
  change L (fderiv ℝ B (axisBase x) (axisBase v) (J z) + E (B (axisBase x) (J z))) =
    L (B (axisBase x) (D (J z))) at hv
  rw [map_add,hi,hb,hl,ha] at hv
  change (fderiv ℝ (A ∘ B ∘ ⇑inclAxis) x v) z + _ = _
  rw [h₂]
  exact hv
#print axioms restrictFrame
#print axioms restrict_frame_apply
#print axioms restrict_smooth
#print axioms restrict_transition
end Knot036.Chart
end
