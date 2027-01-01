import PulseBase036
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
local notation "piH" => (eu).prod 𝓘(ℝ,ℝ)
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
local notation "metricV" => (V →L[ℝ] V →L[ℝ] ℝ)
variable [CompactSpace Y] [T2Space M]
theorem ray_plot (h : collared e γ r) (p : M) (s : ℝ) (hp : 0 < r p) (ht : 0 < r p+s) :
    ∃ (y : Y) (g : Plane → M) (f : Plane → ℝ) (v : Plane),
    ContMDiff (eu) (eu) ∞ g ∧ ContDiff ℝ ∞ f ∧ 0 < f 0 ∧
    (g =ᶠ[𝓝 0] fun z => e (y, f z)) ∧
    ∀ b : NForm M 1, face g b.val 0 ![v] = pulse e γ b s p := by
  obtain ⟨y,hy⟩ := collar_read e r h p hp
  let L : Plane →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hL : L (unit 0) = 1 := by simp [L,unit]
  let a := fun z => s + L z
  let f := fun z => r p + a z
  let g := fun z => walk e γ (a z) p
  have ha : ContDiff ℝ ∞ a := contDiff_const.add L.contDiff
  have hf : ContDiff ℝ ∞ f := contDiff_const.add ha
  have hz : a 0 = s := by simp [a]
  have hg : ContMDiff (eu) (eu) ∞ g :=
    (travel_smooth e r h).comp (contMDiff_const.prodMk ha.contMDiff)
  have hpos : 0 < f 0 := by rw [show f 0 = r p+a 0 from rfl,hz]; exact ht
  refine ⟨y,g,f,unit 0,hg,hf,hpos,?_,?_⟩
  · filter_upwards [hf.continuous.continuousAt.eventually (lt_mem_nhds hpos)] with z hz'
    have hh := travel_value e r h y (r p) (a z) hp.le (le_of_lt hz')
    rw [hy] at hh
    exact hh
  · have hh : ContMDiff (tr) (eu) ∞ (fun t => walk e γ t p) :=
      (travel_smooth e r h).comp (contMDiff_const.prodMk contMDiff_id)
    have hv := vel_comp (eu) (tr) (eu) (f:=a) (x:=(0:Plane)) (hh.mdifferentiable (by simp) (a 0))
      (ha.contMDiff.mdifferentiable (by simp) 0)
    have hd : fderiv ℝ a 0 = L := (L.hasFDerivAt.const_add s).fderiv
    rw [vel_space,hd,hz] at hv
    have he : vel (eu) (eu) g 0 (unit 0) = timeVel e γ p s := by
      have H := DFunLike.congr_fun hv (unit 0)
      rw [ContinuousLinearMap.comp_apply,hL] at H
      exact H
    intro b
    change b.val (walk e γ (a 0) p) (fun j => vel (eu) (eu) g 0 (![unit 0] j)) = _
    rw [hz]
    apply congrArg (b.val (walk e γ s p))
    funext j
    fin_cases j
    exact he
#print axioms ray_plot
end Knot036.Tail
end
