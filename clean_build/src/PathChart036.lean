import ChartPulse
import Velocity036
import Walk036
import FormFace036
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

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace V Y] {γ : ℝ}
local notation "yv" => 𝓘(ℝ,V)
local notation "tr" => 𝓘(ℝ,ℝ)
local notation "yvP" => (yv).prod (tr)
local notation "Dr" => PartialDiffeomorph (yvP) (eu) (Y × ℝ) M ∞

variable {ι : Type w} (C : ι → Patch M) (ρ : ι → Plane → ℝ) (R : ι → Plane → Frame4)
variable (e : PartialDiffeomorph (𝓘(ℝ,V).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Plane) (Y × ℝ) M ∞) (r : M → ℝ)
local notation "metricV" => (V →L[ℝ] V →L[ℝ] ℝ)

def pathChart (e : Dr) (γ s : ℝ) (c d : Patch M) (z : Plane) : Plane :=
  d (walk e γ s (c.symm z))

theorem path_smooth [CompactSpace Y] [T2Space M] (h : collared e γ r) (s : ℝ)
    (c d : Patch M) (z : Plane) (hz : z ∈ c.target) (hy : walk e γ s (c.symm z) ∈ d.source) :
    ContDiffAt ℝ ∞ (pathChart e γ s c d) z := by
  apply contMDiffAt_iff_contDiffAt.mp
  exact (d.contMDiffOn.contMDiffAt (d.open_source.mem_nhds hy)).comp z
    ((walk_smooth e r h s).contMDiffAt.comp z
      (c.symm.contMDiffOn.contMDiffAt (c.open_target.mem_nhds hz)))

theorem path_vel [CompactSpace Y] [T2Space M] (h : collared e γ r) (s : ℝ)
    (c d : Patch M) (z : Plane) (hz : z ∈ c.target) (hy : walk e γ s (c.symm z) ∈ d.source)
    (v : Plane) :
    vel (eu) (eu) d.symm (pathChart e γ s c d z) (fderiv ℝ (pathChart e γ s c d) z v) =
      vel (eu) (eu) (walk e γ s) (c.symm z) (vel (eu) (eu) c.symm z v) := by
  have h1 := (walk_smooth e r h s).mdifferentiable (by simp) (c.symm z)
  have h2 := c.symm.mdifferentiableAt (by simp) hz
  have h3 := d.mdifferentiableAt (by simp) hy
  have he : fderiv ℝ (pathChart e γ s c d) z =
      (vel (eu) (eu) d (walk e γ s (c.symm z))).comp
        ((vel (eu) (eu) (walk e γ s) (c.symm z)).comp (vel (eu) (eu) c.symm z)) := by
    rw [← vel_space]
    exact (vel_comp (eu) (eu) (eu) (f:=walk e γ s ∘ (c.symm : Plane → M)) (x:=z) h3 (h1.comp z h2)).trans
      (congrArg (vel (eu) (eu) d (walk e γ s (c.symm z))).comp (vel_comp (eu) (eu) (eu) (f:=(c.symm : Plane → M)) (x:=z) h1 h2))
  rw [he,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  exact vel_left (eu) (eu) d hy _

#print axioms pathChart
#print axioms path_smooth
#print axioms path_vel
end Knot036.Tail
end
