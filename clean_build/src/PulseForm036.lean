import EntryCharts036
import PulseBase036
import CapColour036
import Signal036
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


open SC01 Manifold
open scoped Manifold
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M] {k : ℕ}
local notation "eu" => 𝓘(ℝ,Plane)

variable [IsManifold (eu) ∞ M]
local notation "PS" => (Plane × ℝ)
local notation "euS" => 𝓘(ℝ,Plane × ℝ)
local notation "PSC" n:arg => ((Plane × ℝ) [⋀^Fin n]→L[ℝ] ℂ)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace V Y] {γ : ℝ}

open P037MetricGluing
variable {ι : Type w} (C : ι → Patch M) (ρ : ι → Plane → ℝ) (R : ι → Plane → Frame4)
variable (e : PartialDiffeomorph (𝓘(ℝ,V).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Plane) (Y × ℝ) M ∞) (r : M → ℝ)
variable [CompactSpace Y] [T2Space M]
theorem pulse_smooth (h : collared e γ r) (a : NForm M 1) (c : Patch M) (s : ℝ) :
    ContDiffOn ℝ ∞ (pulse e γ a s ∘ c.symm) c.target := by
  let f := fun z : Plane => side (sweep (travel e γ) c.symm) a.val (z,s) ![(0,1)]
  have hf : ContDiffOn ℝ ∞ f c.target := by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    have h1 := side_patch e r h c a (z,s) hz
    exact (ContinuousAlternatingMap.apply ℝ PS ℂ ![(0,1)]).contDiff.contDiffAt.comp z
      (h1.comp z (contDiffAt_id.prodMk contDiffAt_const))
  exact hf.congr fun z hz => pulse_chart e r h c a z hz s

def pulseForm (h : collared e γ r) (a : NForm M 1) (s : ℝ) : NForm M 0 := by
  refine ⟨fun p => (bias M (pulse e γ a s p)).val p,form_chart_test _ (fun c => ?_)⟩
  have hv := (view0 (ContinuousLinearMap.id ℝ ℂ)).contDiff.comp_contDiffOn
    (pulse_smooth e r h a c s)
  exact hv.congr (fun z _ => ContinuousAlternatingMap.ext fun v => rfl)

theorem pulse_signal (h : collared e γ r) (a : NForm M 1) (s : ℝ) (p : M) :
    signal (pulseForm e r h a s) p = pulse e γ a s p := rfl

theorem moving_deriv (h : collared e γ r) (c : Patch M) (a : NForm M 1)
    (z : Plane) (hz : z ∈ c.target) (s : ℝ) (v : Plane) :
    HasDerivAt (fun t => coord c (moved e r h t a).val z ![v])
      (coord c (dForm (pulseForm e r h a s)).val z ![v] +
        side (sweep (travel e γ) c.symm) (dForm a).val (z,s) ![(0,1),(v,0)]) s := by
  let f := sweep (travel e γ) c.symm
  have he : signal (pulseForm e r h a s) ∘ c.symm =ᶠ[𝓝 z]
      fun y => side f a.val (y,s) ![(0,1)] := by
    filter_upwards [c.open_target.mem_nhds hz] with y hy
    exact pulse_chart e r h c a y hy s
  have hh : ∀ᶠ q in 𝓝 (z,s), ContMDiffAt (euS) (eu) ∞ f q := by
    filter_upwards [continuous_fst.continuousAt.eventually (c.open_target.mem_nhds hz)] with q hq
    exact sweep_patch e r h c q hq
  rw [signal_deriv _ _ z hz,he.fderiv_eq,side_d a f (z,s) hh]
  simp only [moving_slot e r h c a z hz]
  exact cartan_time _ z s (side_patch e r h c a (z,s) hz) v
#print axioms pulse_smooth
#print axioms pulseForm
#print axioms pulse_signal
#print axioms moving_deriv
end Knot036.Tail
end
