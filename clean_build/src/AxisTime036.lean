import AlongMetric036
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
theorem time_post (h : collared e γ r) (p : M) (s : ℝ) (hp : 0 < r p) (ht : 0 < r p+s) :
    vel (eu) (yvP) e.symm (walk e γ s p)
      (vel (tr) (eu) (fun t => walk e γ t p) s 1) = (0,1) := by
  let f := fun t => walk e γ t p
  have he : ((e.symm : M → Y × ℝ) ∘ f) =ᶠ[𝓝 s] fun t => ((e.symm p).1,(e.symm p).2+t) := by
    filter_upwards [(continuous_const.add continuous_id).continuousAt.eventually (lt_mem_nhds ht)]
      with t ht'
    exact walk_post e r h _ _ hp ht'
  have hf : ContMDiff (tr) (eu) ∞ f :=
    (travel_smooth e r h).comp (contMDiff_const.prodMk contMDiff_id)
  have hb : 0 < r (walk e γ s p) := (walk_height e r h s p hp ht.le).symm ▸ ht
  have he' := vel_same (tr) (yvP) he
  rw [vel_comp (tr) (eu) (yvP) (f:=f) (x:=s) (e.symm.mdifferentiableAt (by simp)
      (collar_target e r h _ hb).1) (hf.mdifferentiable (by simp) s)] at he'
  have hv : MDifferentiableAt (tr) (yv) (fun _ : ℝ => (e.symm p).1) s := mdifferentiableAt_const
  have hu : HasFDerivAt (fun t : ℝ => (e.symm p).2+t) (ContinuousLinearMap.id ℝ ℝ) s :=
    (hasFDerivAt_id s).const_add _
  have hv' : vel (tr) (yv) (fun _ : ℝ => (e.symm p).1) s = 0 := mfderiv_const
  have hu' := vel_prod (tr) (yv) (tr) hv
    (mdifferentiableAt_iff_differentiableAt.mpr hu.differentiableAt)
  rw [hv',vel_space,hu.fderiv] at hu'
  exact DFunLike.congr_fun (he'.trans hu') 1
#print axioms time_post
end Knot036.Tail
end
