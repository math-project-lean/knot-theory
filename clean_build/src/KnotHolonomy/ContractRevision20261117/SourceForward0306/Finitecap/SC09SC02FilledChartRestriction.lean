import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09FilledBoundaryTarget
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09ActualFiniteTraces
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114 ActualCapInteriorProductForms075
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open GC01 SC01 SC02
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "Mc" => ActualCapInterior x d n hn
local notation "IF" => 𝓡∂ 4

theorem SC02_source_eq_filled (p q : Mc) :
    letI := capFilledChartedSpace x d n hn
    q ∈ (sc02Chart x d n hn p).source ↔ q.val ∈ (extChartAt IF p.val).source := by
  letI := capFilledChartedSpace x d n hn
  let e := capFilledChartAt x d n hn p.val
  have hQ : (q.val ∈ (extChartAt IF p.val).source) ↔ q.val ∈ e.source := by
    rw [extChartAt_source]
    rfl
  rw [hQ]
  constructor
  · exact sc02Chart_mem_original_source x d n hn p q
  · intro h
    have hposModel : 0 < ((IF) (e q.val)).ofLp 0 := by
      have hQ0 := (filledNormal_zero_iff_actualBoundary x d n hn p.val q.val (hQ.mpr h))
      exact lt_of_le_of_ne (e q.val).property
        (fun hzero => (hQ0.mp hzero.symm) q.property)
    refine ⟨?_,?_⟩
    · change q ∈ (e.subtypeRestr (s := capInteriorOpen x d n hn) ⟨p⟩).source
      rwa [OpenPartialHomeomorph.subtypeRestr_source]
    · change (IF) (e q.val) ∈ interior (range (IF))
      rw [interior_range_modelWithCornersEuclideanHalfSpace]
      exact hposModel

theorem SC02_target_eq_filled_positive (p : Mc) :
    letI := capFilledChartedSpace x d n hn
    (sc02Chart x d n hn p).target =
      (extChartAt IF p.val).target ∩ {z : E4 | 0 < z.ofLp 0} := by
  letI := capFilledChartedSpace x d n hn
  let e := extChartAt IF p.val
  let m := sc02Chart x d n hn p
  ext z
  constructor
  · intro hz
    let q := m.symm z
    have hm : q ∈ m.source := m.map_target hz
    have h0 : m q = z := m.right_inv hz
    have he : e q.val = m q := (sc02Chart_val x d n hn p q).symm
    rw [←h0,←he]
    exact ⟨e.map_source ((SC02_source_eq_filled x d n hn p q).mp hm),
      he.symm ▸ sc02ChartHeight_pos x d n hn p q hm⟩
  · rintro ⟨hz,hp⟩
    let q := e.symm z
    have hq : q ∈ e.source := e.map_target hz
    have hne : (e q).ofLp 0 ≠ 0 := by rw [e.right_inv hz]; exact ne_of_gt hp
    have hInterior : q ∈ capInteriorOpen x d n hn := by
      by_contra h
      exact hne ((filledNormal_zero_iff_actualBoundary x d n hn p.val q hq).mpr h)
    let qM : Mc := ⟨q,hInterior⟩
    have hm := (SC02_source_eq_filled x d n hn p qM).mpr hq
    have he : m qM = z := (sc02Chart_val x d n hn p qM).trans (e.right_inv hz)
    rw [← he]
    exact m.map_source hm

#print axioms SC02_source_eq_filled
#print axioms SC02_target_eq_filled_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
