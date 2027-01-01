import PrismIntegral036
import PrismDifferential036
import Swing036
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
open Set
open Filter
open Function
open MeasureTheory
open Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus


open SC01
open Manifold
open scoped Manifold
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M] {k : ℕ}
local notation "eu" => 𝓘(ℝ,Plane)

variable [IsManifold (eu) ∞ M]
local notation "PS" => (Plane × ℝ)
local notation "euS" => 𝓘(ℝ,Plane × ℝ)
local notation "piH" => (eu).prod 𝓘(ℝ,ℝ)
local notation "PSC" n:arg => ((Plane × ℝ) [⋀^Fin n]→L[ℝ] ℂ)

private theorem prism_d_time (a : Plane × ℝ → PE k) (ha : ContDiff ℝ ∞ a) (x : Plane) :
    Continuous (fun t : ℝ => extDeriv (fun y => a (y,t)) x) := by
  let inl := ContinuousLinearMap.inl ℝ Plane ℝ
  let d (t : ℝ) : Plane →L[ℝ] PE k := fderiv ℝ a (x, t) ∘SL inl
  let alt := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ Plane ℂ
  have hSlice (t : ℝ) : fderiv ℝ (fun y : Plane => a (y, t)) x = d t := by
    have hLine : HasFDerivAt (fun y : Plane => (y, t)) inl x := by
      convert (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x) using 1 <;>
        ext y <;> rfl
    exact ((ha.differentiable (by simp) (x, t)).hasFDerivAt.comp x hLine).fderiv
  have hD : Continuous (fderiv ℝ a) := ha.continuous_fderiv (by simp)
  have hTime : Continuous (fun t : ℝ => (x, t)) := continuous_const.prodMk continuous_id
  let pre := (ContinuousLinearMap.compL ℝ Plane (Plane × ℝ) (PE k)).flip inl
  have hd : Continuous d := pre.continuous.comp (hD.comp hTime)

  have he (t : ℝ) : extDeriv (fun y => a (y,t)) x = alt (d t) := congrArg alt (hSlice t)
  exact (alt.continuous.comp hd).congr (fun t => (he t).symm)

theorem prism_closed {a : PS → PSC (k+1)} (ha : ContDiff ℝ ∞ a)
    (hd : ∀ z, extDeriv a z = 0) (x : Plane) :
    extDeriv (lower a) x = crossSec a x 1 - crossSec a x 0 := by
  let g := along a
  have hg := along_smooth ha
  let b : ℝ → PE (k+1) := fun t => extDeriv (fun y => g (y,t)) x
  have hb : Continuous b := prism_d_time g hg x
  have hD : extDeriv (lower a) x = ∫ t in Icc (0:ℝ) 1, b t := prism_integral g hg x
  rw [hD]
  apply ContinuousAlternatingMap.ext
  intro v
  let L := ContinuousAlternatingMap.apply ℝ Plane ℂ v
  change L (∫ t in Icc (0:ℝ) 1, b t) = crossSec a x 1 v - crossSec a x 0 v
  rw [← L.integral_comp_comm (hb.integrableOn_Icc),← prism_top ha x v]
  exact setIntegral_congr_fun measurableSet_Icc fun t _ =>
    prism_differential a x t (ha.differentiable (by simp) _) (hd _) v

theorem chart_swing_d {H : M × ℝ → M} (hH : ContMDiff (piH) (eu) ∞ H)
    (a : NForm M (k+1)) (ha : dForm a = 0)
    {f : Plane → M} (hf : ContMDiff (eu) (eu) ∞ f) (x : Plane) :
    extDeriv (swing H a f) x =
      face (fun y => H (f y,1)) a.val x - face (fun y => H (f y,0)) a.val x := by
  let r := sweep H f
  have hr := sweep_smooth hH hf
  have hd (z : PS) : extDeriv (side r a.val) z = 0 := by
    rw [← side_d a r z (Eventually.of_forall (fun _ => hr.contMDiffAt)),ha]
    exact ContinuousAlternatingMap.ext (fun _ => rfl)
  unfold swing
  rw [prism_closed (side_smooth a _ hr) hd x]
  exact congrArg₂ (· - ·) (side_slice r 1 a.val x hr.contMDiffAt).symm
    (side_slice r 0 a.val x hr.contMDiffAt).symm

#print axioms prism_closed
#print axioms chart_swing_d
end Knot036.Tail
end
