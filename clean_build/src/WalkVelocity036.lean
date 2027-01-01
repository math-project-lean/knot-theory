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

theorem walk_vel (h : collared e γ r) (s : ℝ) (p : M) (hp : 0 < r p)
    (ht : 0 < r p+s) (v : Plane) :
    vel (eu) (yvP) e.symm (walk e γ s p) (vel (eu) (eu) (walk e γ s) p v) =
    vel (eu) (yvP) e.symm p v := by
  let f := fun a : Y × ℝ => (a.1,a.2+s)
  have he : ((e.symm : M → Y × ℝ) ∘ walk e γ s) =ᶠ[𝓝 p] f ∘ (e.symm : M → Y × ℝ) := by
    filter_upwards [h.2.2.1.continuousAt.eventually (lt_mem_nhds hp),
      (h.2.2.1.add (continuous_const (y:=s))).continuousAt.eventually (lt_mem_nhds ht)]
        with z hz hz'
    exact walk_post e r h _ _ hz hz'
  have hf : MDifferentiableAt (yvP) (yvP) f (e.symm p) :=
    mdifferentiableAt_fst.prodMk
      ((mdifferentiableAt_iff_differentiableAt.mpr
        (show DifferentiableAt ℝ (fun t : ℝ => t+s) (e.symm p).2 from
          differentiableAt_id.add_const _)).comp (e.symm p) mdifferentiableAt_snd)
  have hb : 0 < r (walk e γ s p) := (walk_height e r h s p hp ht.le).symm ▸ ht
  have hi := vel_same (eu) (yvP) he
  rw [vel_comp (eu) (eu) (yvP) (e.symm.mdifferentiableAt (by simp) (collar_target e r h _ hb).1)
      ((walk_smooth e r h s).mdifferentiable (by simp) p),
    vel_comp (eu) (yvP) (yvP) hf (e.symm.mdifferentiableAt (by simp) (collar_target e r h p hp).1)] at hi
  have H : vel (yvP) (yvP) f (e.symm p) = ContinuousLinearMap.id ℝ _ := vel_plus s _
  rw [H, ContinuousLinearMap.id_comp] at hi
  exact DFunLike.congr_fun hi v

theorem walk_metric (h : collared e γ r) (G : M → Metric4) (g : Y → metricV)
    (hg : product_metric e G g) (s : ℝ) (p : M) (hp : 0 < r p)
    (ht : 0 < r p+s) (v w : Plane) :
    G (walk e γ s p) (vel (eu) (eu) (walk e γ s) p v) (vel (eu) (eu) (walk e γ s) p w) =
      G p v w := by
  have hb : 0 < r (walk e γ s p) := (walk_height e r h s p hp ht.le).symm ▸ ht
  rw [along_metric e G g hg _ (collar_target e r h _ hb).1,
    along_metric e G g hg _ (collar_target e r h _ hp).1,walk_vel e r h s p hp ht,
    walk_vel e r h s p hp ht,walk_post e r h s p hp ht]

#print axioms walk_vel
#print axioms walk_metric
end Knot036.Tail
end
