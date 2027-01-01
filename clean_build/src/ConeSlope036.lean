import SectorFinitePart
import CovariantDeck036
import SignedChart
import RecoverParallel036
import SymbolTransport036
import FamilyTurns036
import SplitAction036
import KadFrame
import ActualResidual036
import CartanAngles036
import ColourModelAction036
import PowerSlope036
import TurnPower036
import K036IncomingRetainedTensor
import K036CylinderIncoming
import TargetBackBound
import PhysicalMixed
import CapClosedOutside
import TargetDeckObservation
import OrdinarySymbol
import DualColumn
import IncomingCapGap
import EraseActual
import SheetOrbit036
import RawDensity036

noncomputable section

open Set Filter Topology

namespace Knot036.Chart

open private normal_line_deriv from PowerSlope036

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

theorem cone_slope (pow : Axis2 → Axis2) (hp : Continuous pow)
    (hs : ∀ (r : ℝ), 0 < r → ∀ z, pow (r • z) = r • pow z)
    (f g : ℝ → Axis2) (a b : Axis2) (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0)
    (hf₀ : f 0 = 0) (hg₀ : g 0 = 0)
    (he : ∀ᶠ t in 𝓝 (0 : ℝ), pow (f t) = g t) : pow a = b := by
  let N : Filter ℝ := 𝓝[>] (0 : ℝ)
  haveI : N.NeBot := by
    dsimp only [N]
    infer_instance
  have hNear : N ≤ 𝓝 (0 : ℝ) := nhdsWithin_le_nhds
  have hPos : ∀ᶠ t in N, 0 < t := self_mem_nhdsWithin
  have hF : Tendsto (fun t : ℝ => t⁻¹ • f t) N (𝓝 a) :=
    hf.tendsto_slope_zero_right.congr' (Eventually.of_forall (fun t => by
      change t⁻¹ • (f (0 + t) - f 0) = t⁻¹ • f t
      rw [zero_add, hf₀, sub_zero]))
  have hG : Tendsto (fun t : ℝ => t⁻¹ • g t) N (𝓝 b) :=
    hg.tendsto_slope_zero_right.congr' (Eventually.of_forall (fun t => by
      change t⁻¹ • (g (0 + t) - g 0) = t⁻¹ • g t
      rw [zero_add, hg₀, sub_zero]))
  have hpAt : ContinuousAt pow a := hp.continuousAt
  have hLeft : Tendsto (fun t : ℝ => pow (t⁻¹ • f t)) N (𝓝 (pow a)) :=
    hpAt.tendsto.comp hF
  have hEq : (fun t : ℝ => pow (t⁻¹ • f t)) =ᶠ[N] (fun t => t⁻¹ • g t) := by
    filter_upwards [hPos, he.filter_mono hNear] with t ht hfg
    change pow (t⁻¹ • f t) = t⁻¹ • g t
    rw [hs (t⁻¹) (inv_pos.mpr ht), hfg]
  exact tendsto_nhds_unique (hLeft.congr' hEq) hG

theorem lifted_cone (pow : Axis2 → Axis2) (hp : Continuous pow)
    (hs : ∀ (r : ℝ), 0 < r → ∀ z, pow (r • z) = r • pow z)
    (φ ψ : Plane → Plane) (u z : Axis2)
    (hφ : DifferentiableAt ℝ φ (axisBase u)) (hψ : DifferentiableAt ℝ ψ (axisBase u))
    (h₁ : planeLast (φ (axisBase u)) = 0) (h₂ : planeLast (ψ (axisBase u)) = 0)
    (he : ∀ᶠ t : ℝ in 𝓝 0, pow (planeLast (φ (axisBase u + t • axisNorm z))) =
      planeLast (ψ (axisBase u + t • axisNorm (pow z)))) :
    pow (planeLast (fderiv ℝ φ (axisBase u) (axisNorm z))) =
      planeLast (fderiv ℝ ψ (axisBase u) (axisNorm (pow z))) := by
  refine cone_slope pow hp hs
    (fun t => planeLast (φ (axisBase u + t • axisNorm z)))
    (fun t => planeLast (ψ (axisBase u + t • axisNorm (pow z)))) _ _
    (normal_line_deriv φ (axisBase u) (axisNorm z) hφ)
    (normal_line_deriv ψ (axisBase u) (axisNorm (pow z)) hψ) ?_ ?_ he
  · simpa only [zero_smul, add_zero] using h₁
  · simpa only [zero_smul, add_zero] using h₂

#print axioms cone_slope
#print axioms lifted_cone

end Knot036.Chart
end
