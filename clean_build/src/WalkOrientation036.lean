import WalkChoice036
import PathMetric036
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
theorem walk_det_pos (h : collared e γ r) (hs : straight_end C R e) (hb : energy_book C ρ R)
    (s : ℝ) (i j : ι) (z : Plane) (hz : z ∈ (C i).target)
    (hp : 0 < r ((C i).symm z)) (ht : 0 < r ((C i).symm z)+s)
    (hy : walk e γ s ((C i).symm z) ∈ (C j).source) :
    0 < (fderiv ℝ (pathChart e γ s (C i) (C j)) z).det := by
  let p := (C i).symm z
  let D := fun (t : ℝ) (k : ι) => (fderiv ℝ (pathChart e γ t (C i) (C k)) z).det
  let P := fun t => ∃ k, walk e γ t p ∈ (C k).source ∧ 0 < D t k
  have eq (t : ℝ) (k : ι) (hg : walk e γ t p ∈ (C k).source) : P t ↔ 0 < D t k := by
    refine ⟨?_,fun hd => ⟨k,hg,hd⟩⟩
    rintro ⟨k',hk',hd⟩
    exact (walk_det_change C ρ e r h hb.1 t _ k' k z hz hk' hg).mp hd
  have h0 : P 0 := by
    have he : pathChart e γ 0 (C i) (C i) =ᶠ[𝓝 z] id := by
      have hc := h.2.2.1.continuousAt.comp
        ((C i).symm.contMDiffOn.continuousOn.continuousAt ((C i).open_target.mem_nhds hz))
      filter_upwards [(C i).open_target.mem_nhds hz,hc.eventually (lt_mem_nhds hp)] with x hx hx'
      unfold pathChart
      rw [walk_zero e r h _ hx']
      exact (C i).toPartialEquiv.right_inv hx
    refine ⟨i,?_,?_⟩
    · rw [walk_zero e r h p hp]
      exact (C i).toPartialEquiv.map_target hz
    · dsimp [D]
      rw [he.fderiv_eq,fderiv_id]
      change 0 < LinearMap.det (LinearMap.id : Plane →ₗ[ℝ] Plane)
      simp
  have loc (t : ℝ) (ht' : t ∈ Ioi (-r p)) :
      ∀ᶠ u in 𝓝[Ioi (-r p)] t, P t ↔ P u := by
    have ht'' : 0 < r p+t := by change -r p < t at ht'; linarith
    obtain ⟨k,hk⟩ := hb.1.1 (walk e γ t p)
    have hd : D t k ≠ 0 := by
      have hv := transported_volume C ρ R e r h hs hb t i k z hz hp ht'' hk
      intro he
      change ρ i z = |D t k| * _ at hv
      rw [he,abs_zero,zero_mul] at hv
      exact (hb.1.2.2.1 i z hz).ne' hv
    have hd' : ∀ᶠ u in 𝓝 t, 0 < D t k ↔ 0 < D u k := by
      have hc := walk_det_cont e r h t (C i) (C k) z hz hk
      rcases lt_or_gt_of_ne hd with hn | hn
      · filter_upwards [hc.eventually (gt_mem_nhds hn)] with u hu
        exact iff_of_false hn.not_gt (not_lt.mpr (le_of_lt hu))
      · filter_upwards [hc.eventually (lt_mem_nhds hn)] with u hu
        exact iff_of_true hn hu
    have hw : Continuous (fun u => walk e γ u p) :=
      (travel_smooth e r h).continuous.comp (continuous_const.prodMk continuous_id)
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [hd',hw.continuousAt.eventually ((C k).open_source.mem_nhds hk)] with u hu hu'
    exact (eq t k hk).trans (hu.trans (eq u k hu').symm)
  have hn : 0 ∈ Ioi (-r p) := neg_lt_zero.mpr hp
  have hx : s ∈ Ioi (-r p) := by change -r ((C i).symm z) < s; linarith
  have hh := isPreconnected_Ioi.induction₂ (fun t u => P t ↔ P u) loc
    (fun _ _ _ _ _ _ a b => a.trans b) (fun _ _ _ _ a => a.symm) hn hx
  exact (eq s j hy).mp (hh.mp h0)
#print axioms walk_det_pos
end Knot036.Tail
end
