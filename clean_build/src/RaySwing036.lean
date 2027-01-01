import RankOneSide036
import TamePrimitive036
import RayPlot036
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
theorem ray_swing (h : collared e γ r) (a : NForm M 2) (y : Y)
    (g : Plane → M) (f : Plane → ℝ) (hg : ContMDiff (eu) (eu) ∞ g)
    (hf : ContDiff ℝ ∞ f) (hp : 0 < f 0) (he : g =ᶠ[𝓝 0] fun z => e (y,f z)) :
    swing (collarHom e γ) a g 0 = 0 := by
  let u := fun q : PS => collarTime γ (f q.1) q.2
  let l := fun t => e (y,t)
  have hu : ContDiff ℝ ∞ u := (collarTime_smooth γ).comp
    ((hf.comp contDiff_fst).prodMk contDiff_snd)
  have ht : -γ < f 0 := (neg_lt_zero.mpr h.1).trans hp
  have hz (t : ℝ) : side (sweep (collarHom e γ) g) a.val (0,t) = 0 := by
    have hh : sweep (collarHom e γ) g =ᶠ[𝓝 (0,t)] l ∘ u := by
      have hv : ∀ᶠ z in 𝓝 (0:Plane), g z = e (y,f z) ∧ -γ < f z :=
        he.and (hf.continuous.continuousAt.eventually (lt_mem_nhds ht))
      filter_upwards [continuous_fst.continuousAt.eventually hv] with q hq
      unfold sweep
      rw [hq.1,collarHom_value e γ _ (by rw [h.2.1]; exact hq.2)]
      rfl
    have hq : (y,u (0,t)) ∈ e.source := by
      rw [h.2.1]
      exact collarTime_gt h.1 ht t
    have hl : MDifferentiableAt (tr) (eu) l (u (0,t)) :=
      (e.mdifferentiableAt (by simp) hq).comp _
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    rw [side_germ hh,rank_one_side a u l _ (hu.differentiable (by simp) _) hl]
  apply ContinuousAlternatingMap.ext
  intro v
  unfold swing
  rw [lower_eval (side_smooth a _ (sweep_smooth h.smooth hg))]
  simp only [hz]
  change (∫ _t in Icc (0:ℝ) 1, (0:ℂ)) = 0
  exact integral_zero _ _

theorem ray_cap (h : collared e γ r) (v : NForm M 1) (hv : fromCap e γ v) (y : Y)
    (g : Plane → M) (f : Plane → ℝ) (hg : ContMDiff (eu) (eu) ∞ g)
    (hf : ContDiff ℝ ∞ f) (hp : 0 < f 0) (he : g =ᶠ[𝓝 0] fun z => e (y,f z)) :
    face g v.val 0 = 0 := by
  have hh : bottom e γ ∘ g =ᶠ[𝓝 0] bottom e γ ∘ (fun _ : Plane => e (y,f 0)) := by
    filter_upwards [he,hf.continuous.continuousAt.eventually (lt_mem_nhds hp)] with z hz hz'
    dsimp only [comp_apply]
    rw [hz,bottom_end h y _ (by linarith [h.1]),bottom_end h y (f 0) (by linarith [h.1])]
  rw [hv _ _ 0 hg.contMDiffAt contMDiffAt_const hh]
  apply ContinuousAlternatingMap.ext
  intro x
  rw [face_at,mfderiv_const]
  exact (v.val _).map_coord_zero 0 rfl
#print axioms ray_swing
#print axioms ray_cap
end Knot036.Tail
end
