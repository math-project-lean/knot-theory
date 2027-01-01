import PulseForm036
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
local notation "PSC" n:arg => ((Plane × ℝ) [⋀^Fin n]→L[ℝ] ℂ)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace V Y] {γ : ℝ}
local notation "yv" => 𝓘(ℝ,V)
local notation "tr" => 𝓘(ℝ,ℝ)
local notation "yvP" => (yv).prod (tr)
local notation "Dr" => PartialDiffeomorph (yvP) (eu) (Y × ℝ) M ∞

open P037MetricGluing
variable {ι : Type w} (C : ι → Patch M) (ρ : ι → Plane → ℝ) (R : ι → Plane → Frame4)
variable (e : PartialDiffeomorph (𝓘(ℝ,V).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Plane) (Y × ℝ) M ∞) (r : M → ℝ)
variable [CompactSpace Y] [T2Space M]
def temporal_zero (e : Dr) (γ : ℝ) (r : M → ℝ) (b : NForm M 1) : Prop :=
  ∀ p s, 0 < r p → 0 < r p+s → pulse e γ b s p = 0

theorem moving_zero_d (h : collared e γ r) (b : NForm M 1) (hb : temporal_zero e γ r b)
    (c : Patch M) (z : Plane) (hz : z ∈ c.target) (hp : 0 < r (c.symm z))
    (s : ℝ) (ht : 0 < r (c.symm z)+s) (v : Plane) :
    coord c (dForm (pulseForm e r h b s)).val z ![v] = 0 := by
  have hr : ContinuousAt (r ∘ c.symm) z := h.2.2.1.continuousAt.comp
    (c.symm.contMDiffOn.continuousOn.continuousAt (c.open_target.mem_nhds hz))
  have he : signal (pulseForm e r h b s) ∘ c.symm =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hr.eventually (lt_mem_nhds hp),
      (hr.add (continuousAt_const (y:=s))).eventually (lt_mem_nhds ht)] with x hx hx'
    exact hb _ _ hx hx'
  rw [signal_deriv _ _ z hz,he.fderiv_eq]
  simp

theorem moving_zero_deriv (h : collared e γ r) (b : NForm M 1) (hb : temporal_zero e γ r b)
    (c : Patch M) (z : Plane) (hz : z ∈ c.target) (hp : 0 < r (c.symm z))
    (s : ℝ) (ht : 0 < r (c.symm z)+ -s) (v : Plane) :
    HasDerivAt (fun t => coord c (moved e r h (-t) b).val z ![v])
      (-(side (sweep (travel e γ) c.symm) (dForm b).val (z,-s) ![(0,1),(v,0)])) s := by
  have hd := moving_deriv e r h c b z hz (-s) v
  rw [moving_zero_d e r h b hb c z hz hp _ ht,zero_add] at hd
  simpa only [neg_smul,one_smul,neg_mul,mul_neg,mul_one,Function.comp_def] using hd.scomp s (hasDerivAt_id' s).neg

theorem moving_cont (h : collared e γ r) (c : Patch M) (a : NForm M 2)
    (z : Plane) (hz : z ∈ c.target) (v : Plane) :
    Continuous (fun t : ℝ => -(side (sweep (travel e γ) c.symm) a.val (z,-t) ![(0,1),(v,0)])) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hf : ContinuousAt (fun u : ℝ => (z,-u)) t := continuousAt_const.prodMk continuousAt_id.neg
  exact ((ContinuousAlternatingMap.apply ℝ PS ℂ ![(0,1),(v,0)]).continuous.continuousAt.comp
    ((side_patch e r h c a (z,-t) hz).continuousAt.comp (f:=fun u => (z,-u)) hf)).neg
#print axioms temporal_zero
#print axioms moving_zero_d
#print axioms moving_zero_deriv
#print axioms moving_cont
end Knot036.Tail
end
