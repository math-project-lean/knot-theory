import PatchIndex036
import TopTest036
import NativeHomotopy036
import GridTests036
import TraceTerms036
import JoinedCells036
import SmoothPrimitive036
import AxisTranslation036
import VerticalAxis036
import SliceFrame036
import ConeDegree036
import Stokes22036
import WeakPair036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000

namespace Knot036.Tail

open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets NativeInvariantSmoothing P038Geometry
open Knot036.Coh Knot036.Gaussian

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
local notation "AA" => NativeAlternating 4 2 W
local notation "TT" => W × NativeAlternating 4 2 W
variable {U : Set Plane} {ρ : Plane → ℝ} {R : Plane → Frame4} {Γ : TangentConn}
    {H : Plane → NativeAlternating 4 2 W →L[ℝ] NativeAlternating 4 2 W}
    {P : (Plane → NativeOrdered 4 1 W) → Plane → W × NativeAlternating 4 2 W}
    {T : Plane → (W × NativeAlternating 4 2 W) →L[ℝ] Fibre}

private theorem view2_derivative (L : W →L[ℝ] ℂ) (a : Plane → AA) (z : Plane)
    (ha : DifferentiableAt ℝ a z) (v : Fin 3 → Plane) :
    extDeriv (fun y => view2 L (a y)) z v = L (extDeriv a z v) := by
  have hView : DifferentiableAt ℝ (fun y => view2 L (a y)) z :=
    (view2 L).differentiableAt.comp z ha
  rw [extDeriv_apply hView v, extDeriv_apply ha v, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  let g : Plane → W := fun y => a y (i.removeNth v)
  have hg : DifferentiableAt ℝ g z :=
    ha.continuousAlternatingMap_apply (g := fun j _ => (i.removeNth v) j)
      (fun _ => differentiableAt_const _)
  have hRead : (fun y => view2 L (a y) (i.removeNth v)) = L ∘ g := by
    funext y
    exact view2_value L (a y) (i.removeNth v)
  rw [hRead, fderiv_comp z L.differentiableAt hg, L.fderiv, ContinuousLinearMap.comp_apply,
    map_zsmul]

/-- The local dual equation forces the exterior derivative of every
linear view of the alternating part to vanish. -/
theorem dual_closed (d : flat_patch U ρ R Γ H P T) (b : Plane → TT)
    (hsm : ContDiffOn ℝ ∞ b U)
    (hb : ∀ z ∈ U, H z (b z).2 = (b z).2) (h0 : ∀ z ∈ U, (b z).1 = 0)
    (hp : local_dual_eq U ρ P T b) (L : W →L[ℝ] ℂ) (z : Plane) (hz : z ∈ U) :
    extDeriv (fun y => view2 L (b y).2) z = 0 := by
  let a : Plane → AA := fun y => (b y).2
  have hA : ContDiffOn ℝ ∞ a U := hsm.snd
  have hdA (x : Plane) (hx : x ∈ U) : DifferentiableAt ℝ a x :=
    (hA.contDiffAt (d.1.domain.mem_nhds hx)).differentiableAt (by simp)
  have hInner (w : W) (v : Fin 3 → Plane) : inner ℝ w (extDeriv a z v) = 0 := by
    let K : W →L[ℝ] ℂ := Complex.ofRealCLM.comp (innerSL ℝ w)
    let β : Plane → PE 2 := fun y => view2 K (a y)
    have hValue (x : Plane) (_hx : x ∈ U) (u v : Plane) :
        β x ![u, v] = (↑(inner ℝ w ((b x).2 ![u, v])) : ℂ) := by
      simp only [β, view2_value, K, a, ContinuousLinearMap.comp_apply,
        Complex.ofRealCLM_apply, innerSL_apply_apply]
    have hβ : ContDiffOn ℝ ∞ β U := (view2 K).contDiff.comp_contDiffOn hA
    have hImag (x : Plane) (hx : x ∈ U) (v : Fin 3 → Plane) :
        (extDerivWithin β U x v).im = 0 := by
      rw [Knot036.Forms.d_open d.1.domain hx β]
      change (extDeriv (fun y => view2 K (a y)) x v).im = 0
      simpa only [K, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.ofReal_im]
        using congrArg Complex.im (view2_derivative K a x (hdA x hx) v)
    have hWeak := test_weak_two d b hb h0 w β hValue hβ hp
    have hClosed := weak_closed U d.1.domain β hβ hWeak hImag z hz
    rw [Knot036.Forms.d_open d.1.domain hz β] at hClosed
    have hReal := congrArg (fun D : PE 3 => (D v).re) hClosed
    change (extDeriv (fun y => view2 K (a y)) z v).re = 0 at hReal
    rw [view2_derivative K a z (hdA z hz) v] at hReal
    simpa only [K, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      Complex.ofReal_re, innerSL_apply_apply] using hReal
  apply ContinuousAlternatingMap.ext
  intro v
  change extDeriv (fun y => view2 L (a y)) z v = 0
  have hv : extDeriv a z v = 0 :=
    (inner_self_eq_zero (𝕜 := ℝ)).mp (hInner (extDeriv a z v) v)
  rw [view2_derivative L a z (hdA z hz) v, hv, map_zero]

#print axioms dual_closed

end Knot036.Tail
