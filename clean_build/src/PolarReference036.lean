import MakeScalar036
import ThreeTest036
import StarSlots036
import RetainedLift
import VerticalPart036
import FlatSourceMatch036
import GradientReading036
import FlatClosedSourceFrame036
import RetainedClosedIntegral
import RetainedEndIntegral
import PhysicalControls
import TargetReading036
import OriginalSamples
import RightCapTarget
import ReverseCapBound
import CapSamples
import RankTurn
import ClosedTargetFrame
import IncomingWeighted
import IncomingProjected
import OutgoingProjected
import OutgoingWeighted
import BothSlices
import AddedData
import FlatClosedTargetFrame036
import FlatBothSlices036
import CapTangentSquare
import OrdinaryProjected
import OutgoingCentre
import FlatSlots
import IncomingSlots
import OutgoingZone
import OutgoingSlots

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
namespace Knot036.Membrane
open KnotHolonomy.ContractRevision20261109.SourceCapSmallConePair


@[reducible] private def sphereTopologyM : TopologicalSpace TauCeti.Sphere2 :=
  inferInstanceAs (TopologicalSpace ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
attribute [local instance] sphereTopologyM

def reflSign (b : Bool) : ℝ := if b then 1 else -1

def poleModel (b : Bool) (u : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt (1 + ‖u‖ ^ 2))⁻¹ • !₂[reflSign b, u.re, u.im]

private theorem polar_fraction (r : unitInterval) :
    0 ≤ Real.arctan r.val / Real.pi ∧ Real.arctan r.val / Real.pi < 1 := by
  refine ⟨div_nonneg (Real.arctan_nonneg.mpr r.property.1) Real.pi_pos.le, ?_⟩
  apply (div_lt_iff₀ Real.pi_pos).2
  linarith [Real.arctan_lt_pi_div_two r.val, Real.pi_pos]

def polarTime (b : Bool) (r : unitInterval) : unitInterval :=
  if b then
    ⟨Real.arctan r.val / Real.pi, ⟨(polar_fraction r).1, (polar_fraction r).2.le⟩⟩
  else
    ⟨1 - Real.arctan r.val / Real.pi,
      ⟨sub_nonneg.mpr (polar_fraction r).2.le, sub_le_self _ (polar_fraction r).1⟩⟩

theorem polarTime_cont (b : Bool) : Continuous (polarTime b) := by
  have h : Continuous (fun r : unitInterval => Real.arctan r.val / Real.pi) :=
    (Real.continuous_arctan.comp continuous_subtype_val).div_const _
  cases b
  · exact (continuous_const.sub h).subtype_mk _
  · exact h.subtype_mk _

theorem polarTime_zero (b : Bool) : (polarTime b 0).val = if b then 0 else 1 := by
  cases b <;> simp [polarTime]

theorem polarTime_inside (b : Bool) (t : unitInterval) (ht : 0 < t.val) :
    0 < (polarTime b t).val ∧ (polarTime b t).val < 1 := by
  have hp : 0 < Real.arctan t.val / Real.pi :=
    div_pos (Real.arctan_pos.mpr ht) Real.pi_pos
  have hq := (polar_fraction t).2
  cases b
  · exact ⟨sub_pos.mpr hq, sub_lt_self _ hp⟩
  · exact ⟨hp, hq⟩

theorem poleModel_read (b : Bool) (t : unitInterval) (z : Circle) :
    (TauCeti.suspensionToSphere.toFun (polarTime b t, z)).val = poleModel b (polarDiskPoint t z).val := by
  have hMul : Real.pi * (Real.arctan t.val / Real.pi) = Real.arctan t.val := by
    field_simp [Real.pi_ne_zero]
  have hAngle : Real.pi * (polarTime b t).val =
      if b then Real.arctan t.val else Real.pi - Real.arctan t.val := by
    cases b
    · change Real.pi * (1 - Real.arctan t.val / Real.pi) = Real.pi - Real.arctan t.val
      rw [mul_sub, mul_one, hMul]
    · exact hMul
  let scale := (Real.sqrt (1 + t.val ^ 2))⁻¹
  have hCos : Real.cos (Real.pi * (polarTime b t).val) = scale * reflSign b := by
    rw [hAngle]
    cases b <;> simp [reflSign, scale, Real.cos_arctan, one_div]
  have hSin : Real.sin (Real.pi * (polarTime b t).val) = scale * t.val := by
    rw [hAngle]
    cases b <;> simp [scale, Real.sin_arctan, div_eq_mul_inv, mul_comm]
  have hn : ‖(polarDiskPoint t z).val‖ = t.val := by
    change ‖(t.val : ℂ) * (z : ℂ)‖ = t.val
    rw [norm_mul, Complex.norm_of_nonneg t.property.1, Circle.norm_coe, mul_one]
  have hr : (polarDiskPoint t z).val.re = t.val * (z : ℂ).re := by
    change ((t.val : ℂ) * (z : ℂ)).re = t.val * (z : ℂ).re
    simp [Complex.mul_re]
  have hi : (polarDiskPoint t z).val.im = t.val * (z : ℂ).im := by
    change ((t.val : ℂ) * (z : ℂ)).im = t.val * (z : ℂ).im
    simp [Complex.mul_im]
  change !₂[Real.cos (Real.pi * (polarTime b t).val),
      Real.sin (Real.pi * (polarTime b t).val) * (z : ℂ).re,
      Real.sin (Real.pi * (polarTime b t).val) * (z : ℂ).im] =
    poleModel b (polarDiskPoint t z).val
  unfold poleModel
  rw [hn, hr, hi, hCos, hSin]
  apply (WithLp.ext_iff 2).mpr
  funext j
  fin_cases j <;> simp [scale, PiLp.smul_apply, smul_eq_mul, mul_assoc]

private def poleLinear : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Complex.reCLM.smulRight (EuclideanSpace.single 1 1) +
    Complex.imCLM.smulRight (EuclideanSpace.single 2 1)

private theorem poleLinear_apply (v : ℂ) : poleLinear v = !₂[0, v.re, v.im] := by
  apply (WithLp.ext_iff 2).mpr
  funext j
  fin_cases j <;>
    norm_num [poleLinear, ContinuousLinearMap.smulRight_apply, PiLp.add_apply,
      PiLp.smul_apply, EuclideanSpace.single_apply, smul_eq_mul]

private theorem pole_numerator (b : Bool) (v : ℂ) :
    (!₂[reflSign b, v.re, v.im] : EuclideanSpace ℝ (Fin 3)) =
      EuclideanSpace.single 0 (reflSign b) + poleLinear v := by
  rw [poleLinear_apply]
  apply (WithLp.ext_iff 2).mpr
  funext j
  fin_cases j <;> norm_num [PiLp.add_apply, EuclideanSpace.single_apply]

private theorem normalization_derivative :
    HasFDerivAt (𝕜 := ℝ) (fun u : ℂ => (Real.sqrt (1 + ‖u‖ ^ 2))⁻¹) 0 (0 : ℂ) := by
  have hRe : HasFDerivAt (𝕜 := ℝ) (fun u : ℂ => u.re) Complex.reCLM (0 : ℂ) :=
    Complex.reCLM.hasFDerivAt
  have hIm : HasFDerivAt (𝕜 := ℝ) (fun u : ℂ => u.im) Complex.imCLM (0 : ℂ) :=
    Complex.imCLM.hasFDerivAt
  have hReSq : HasFDerivAt (𝕜 := ℝ) (fun u : ℂ => u.re * u.re) 0 (0 : ℂ) := by
    simpa using! hRe.mul hRe
  have hImSq : HasFDerivAt (𝕜 := ℝ) (fun u : ℂ => u.im * u.im) 0 (0 : ℂ) := by
    simpa using! hIm.mul hIm
  have hPoly : HasFDerivAt (𝕜 := ℝ) (fun u : ℂ => 1 + u.re * u.re + u.im * u.im) 0 (0 : ℂ) := by
    simpa using! ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) (0 : ℂ)).add hReSq).add hImSq
  have hFun : (fun u : ℂ => 1 + ‖u‖ ^ 2) =
      fun u => 1 + u.re * u.re + u.im * u.im := by
    funext u
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hn : HasFDerivAt (𝕜 := ℝ) (fun u : ℂ => 1 + ‖u‖ ^ 2) 0 (0 : ℂ) := hFun.symm ▸ hPoly
  have hd : DifferentiableAt ℝ (fun r : ℝ => (Real.sqrt r)⁻¹) (1 + ‖(0 : ℂ)‖ ^ 2) :=
    ((Real.hasDerivAt_sqrt (by simp)).differentiableAt).inv (by simp)
  simpa only [Function.comp_def, ContinuousLinearMap.comp_zero] using!
    hd.hasFDerivAt.comp (0 : ℂ) hn

private theorem poleModel_hasFDeriv (b : Bool) : HasFDerivAt (poleModel b) poleLinear (0 : ℂ) := by
  have hn : HasFDerivAt (𝕜 := ℝ) (fun u : ℂ => !₂[reflSign b, u.re, u.im]) poleLinear (0 : ℂ) := by
    simp only [pole_numerator]
    simpa only [zero_add] using!
      (hasFDerivAt_const (𝕜 := ℝ) (EuclideanSpace.single 0 (reflSign b) : EuclideanSpace ℝ (Fin 3))
        (0 : ℂ)).add poleLinear.hasFDerivAt
  simpa [poleModel] using! normalization_derivative.smul hn

theorem poleModel_diff (b : Bool) : DifferentiableAt ℝ (poleModel b) 0 :=
  (poleModel_hasFDeriv b).differentiableAt

theorem poleModel_deriv (b : Bool) (v : ℂ) :
    fderiv ℝ (poleModel b) 0 v = !₂[0, v.re, v.im] :=
  (congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L v)
    (poleModel_hasFDeriv b).fderiv).trans (poleLinear_apply v)

#print axioms reflSign
#print axioms poleModel
#print axioms polarTime
#print axioms poleModel_read
#print axioms polarTime_cont
#print axioms polarTime_zero
#print axioms polarTime_inside
#print axioms poleModel_diff
#print axioms poleModel_deriv
end Knot036.Membrane
end
