import MetricPost036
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

theorem collar_target (h : collared e γ r) (p : M) (hp : 0 < r p) :
    p ∈ e.target ∧ (e.symm p).2 = r p := by
  obtain ⟨y,hy⟩ := collar_read e r h p hp
  have hx : (y,r p) ∈ e.source := by
    rw [h.2.1]; exact lt_trans (neg_lt_zero.mpr h.1) hp
  have h1 := e.toPartialEquiv.map_source hx
  have h2 : e.symm (e (y,r p)) = (y,r p) := e.toPartialEquiv.left_inv hx
  rw [hy] at h1 h2
  exact ⟨h1,congrArg Prod.snd h2⟩

theorem walk_post (h : collared e γ r) (s : ℝ) (p : M) (hp : 0 < r p)
    (ht : 0 < r p + s) : e.symm (walk e γ s p) = ((e.symm p).1,(e.symm p).2+s) := by
  obtain ⟨y,hy⟩ := collar_read e r h p hp
  have hx : (y,r p) ∈ e.source := by rw [h.2.1]; exact lt_trans (neg_lt_zero.mpr h.1) hp
  have hq : (y,r p+s) ∈ e.source := by rw [h.2.1]; exact lt_trans (neg_lt_zero.mpr h.1) ht
  have h2 : e.symm (e (y,r p)) = (y,r p) := e.toPartialEquiv.left_inv hx
  have hw := travel_value e r h y (r p) s hp.le ht.le
  rw [hy] at h2 hw
  rw [walk,hw,h2]
  exact e.toPartialEquiv.left_inv hq

theorem vel_plus (s : ℝ) (q : Y × ℝ) :
    vel (yvP) (yvP) (fun a : Y × ℝ => (a.1,a.2+s)) q = ContinuousLinearMap.id ℝ (V × ℝ) := by
  let f := fun t : ℝ => t+s
  have hf : MDifferentiableAt (tr) (tr) f q.2 :=
    mdifferentiableAt_iff_differentiableAt.mpr (differentiableAt_id.add_const _)
  have hs : MDifferentiableAt (yvP) (tr) Prod.snd q := mdifferentiableAt_snd
  have hh : MDifferentiableAt (yvP) (yv) Prod.fst q := mdifferentiableAt_fst
  have he : vel (tr) (tr) f q.2 = ContinuousLinearMap.id ℝ ℝ := by
    rw [vel_space]
    exact ((hasFDerivAt_id (𝕜:=ℝ) q.2).add_const s).fderiv
  have ha := vel_prod (yvP) (yv) (tr) hh (hf.comp q hs)
  rw [vel_comp (yvP) (tr) (tr) hf hs, he] at ha
  have h1 : vel (yvP) (yv) Prod.fst q = ContinuousLinearMap.fst ℝ V ℝ := mfderiv_fst
  have h2 : vel (yvP) (tr) Prod.snd q = ContinuousLinearMap.snd ℝ V ℝ := mfderiv_snd
  rw [h1,h2] at ha
  exact ha

theorem along_metric (G : M → Metric4) (g : Y → metricV) (h : product_metric e G g)
    (p : M) (hp : p ∈ e.target) (v w : Plane) : G p v w =
      realProductForm (g (e.symm p).1) (vel (eu) (yvP) e.symm p v) (vel (eu) (yvP) e.symm p w) := by
  have he := h (e.symm p) (e.toPartialEquiv.map_target hp)
    (vel (eu) (yvP) e.symm p v) (vel (eu) (yvP) e.symm p w)
  rw [vel_right (yvP) (eu) e hp,vel_right (yvP) (eu) e hp,
    show e (e.symm p) = p from e.toPartialEquiv.right_inv hp] at he
  exact he

#print axioms collar_target
#print axioms walk_post
#print axioms vel_plus
#print axioms along_metric
end Knot036.Tail
end
