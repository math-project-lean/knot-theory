import GuardBand036
import WalkBack036
import FieldInt036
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
local notation "PSC" n:arg => ((Plane × ℝ) [⋀^Fin n]→L[ℝ] ℂ)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace V Y] {γ : ℝ}

open P037MetricGluing
variable {ι : Type w} (C : ι → Patch M) (ρ : ι → Plane → ℝ) (R : ι → Plane → Frame4)
variable (e : PartialDiffeomorph (𝓘(ℝ,V).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Plane) (Y × ℝ) M ∞) (r : M → ℝ)

variable [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  (μ : Measure M) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]

variable [CompactSpace Y]
theorem retreat_support (h : collared e γ r) (q s : ℝ) (hq : 0 < q-2) (hs : 0 ≤ s)
    (u : NForm M k) (hu : supportF u ⊆ stripBand r q) :
    supportF (moved e r h (-s) u) ⊆ stripBand r (q+s) := by
  apply closure_minimal _ ((isClosed_le continuous_const h.2.2.1).inter
    (isClosed_le h.2.2.1 continuous_const))
  intro p hp
  have ht : walk e γ (-s) p ∈ stripBand r q := by
    by_contra hn
    exact hp (pb_zero_at u (walk_smooth e r h (-s)) (zero_outside u (fun hg => hn (hu hg))))
  obtain ⟨h1,h2⟩ := ht
  have hx : s < r p := by
    by_contra! hl
    have hlow := travel_low e r h p (-s) (by simpa only [neg_neg,max_eq_right hs] using hl)
    rw [max_eq_left (neg_nonpos.mpr hs)] at hlow
    exact (not_lt.mpr hlow) (hq.trans_le h1)
  rw [walk_height e r h (-s) p (by linarith) (by linarith)] at h1 h2
  change q+s-2 ≤ r p ∧ r p ≤ q+s+2
  exact ⟨by linarith,by linarith⟩

theorem moved_weak (h : collared e γ r) (hs : straight_end C R e)
    (hb : energy_book C ρ R) (hv : volume_charts C ρ μ) (hk : ∀ t, IsCompact {p | r p ≤ t})
    (q s : ℝ) (hq : 0 < q-2) (hs' : 0 ≤ s) (a : NForm M 1) (ha : weak_div C R μ a)
    (u : NForm M 0) (hu : supportF u ⊆ stripBand r q) :
    (∫ p, field_pair C R (dForm u) (moved e r h s a) p ∂μ) = 0 := by
  let v := moved e r h (-s) u
  have h1 := strip_compact r h.2.2.1 hk q
  have h2 := strip_compact r h.2.2.1 hk (q+s)
  have hv' : supportF v ⊆ stripBand r (q+s) := retreat_support e r h q s hq hs' u hu
  have hd : dForm v = moved e r h (-s) (dForm u) := pb_d u _
  have hg := field_cont C ρ R hb (dForm v) a
  have hi := walk_integral C ρ R e r μ h hs hb hv s _ h1
    (fun p hp => ⟨hq.trans_le hp.1,by linarith [hp.1]⟩) _ hg
  rw [strip_walk e r h s q hq hs'] at hi
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=stripBand r q) (fun p hp =>
    field_vanish C R (dForm u) _ p (zero_outside _ (fun hg => hp (hu (d_support u hg)))))]
  refine Eq.trans ?_ (hi.trans ?_)
  · apply setIntegral_congr_fun h1.isClosed.measurableSet
    intro p hp
    have h3 := hq.trans_le hp.1
    have h4 : 0 < r p+s := by linarith
    dsimp only
    rw [← moved_pair C ρ R e r h hs hb s (dForm v) a p h3 h4,hd]
    exact field_at C ρ R hb _ _ _ p (moved_back e r h _ p s h3 h4).symm
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp =>
      field_vanish C R (dForm v) a p (zero_outside _ (fun hg => hp (hv' (d_support v hg)))))]
    exact ha v (h2.of_isClosed_subset isClosed_closure hv')
#print axioms retreat_support
#print axioms moved_weak
end Knot036.Tail
end
