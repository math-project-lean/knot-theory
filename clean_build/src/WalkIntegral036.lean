import GlueImage036
import ChartImage036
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

variable [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  (μ : Measure M) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]

variable [CompactSpace Y]
theorem walk_integral (h : collared e γ r) (hs : straight_end C R e) (hb : energy_book C ρ R)
    (hv : volume_charts C ρ μ) (s : ℝ) (S : Set M) (hk : IsCompact S)
    (hr : ∀ p ∈ S, 0 < r p ∧ 0 < r p+s) (g : M → ℝ) (hg : Continuous g) :
    (∫ p in S, g (walk e γ s p) ∂μ) = ∫ p in walk e γ s '' S, g p ∂μ := by
  have hf := (walk_smooth e r h s).continuous
  have hi : InjOn (walk e γ s) S := by
    intro p hp q hq he
    have he' := congrArg (walk e γ (-s)) he
    rw [walk_inverse e r h s p (hr p hp).1 (hr p hp).2.le,
      walk_inverse e r h s q (hr q hq).1 (hr q hq).2.le] at he'
    exact he'
  apply glue_image μ S hk _ hf hi g hg
  intro p hp
  obtain ⟨i,hi'⟩ := hb.1.1 p
  obtain ⟨j,hj'⟩ := hb.1.1 (walk e γ s p)
  refine ⟨(C i).source ∩ walk e γ s ⁻¹' (C j).source,
    (C i).open_source.inter ((C j).open_source.preimage hf), ⟨hi', hj'⟩, ?_⟩
  intro T hT hsub hm
  have h1 : T ⊆ (C i).source := fun _ hq => (hsub hq).2.1
  have h2 : walk e γ s '' T ⊆ (C j).source := by
    rintro _ ⟨q,hq,rfl⟩
    exact (hsub hq).2.2
  refine chart_image C ρ μ hb.1 hv i j T hT h1 _ hf (hi.mono (hsub.trans inter_subset_left)) h2 hm g hg ?_ ?_
  · rintro _ ⟨q,hq,rfl⟩
    apply (path_smooth e r h s (C i) (C j) _ ((C i).toPartialEquiv.map_source (h1 hq)) ?_).differentiableAt (by simp)
    rw [show (C i).symm ((C i) q) = q from (C i).toPartialEquiv.left_inv (h1 hq)]
    exact (hsub hq).2.2
  · rintro _ ⟨q,hq,rfl⟩
    have he : (C i).symm ((C i) q) = q := (C i).toPartialEquiv.left_inv (h1 hq)
    obtain ⟨h3,h4⟩ := hr q (hsub hq).1
    exact transported_volume C ρ R e r h hs hb s i j _ ((C i).toPartialEquiv.map_source (h1 hq))
      (by rw [he]; exact h3) (by rw [he]; exact h4) (by rw [he]; exact (hsub hq).2.2)

theorem walk_band (h : collared e γ r) (l u s : ℝ) (hl : 0 < l) (hs : 0 < l+s) :
    walk e γ s '' {p | l ≤ r p ∧ r p ≤ u} = {p | l+s ≤ r p ∧ r p ≤ u+s} := by
  ext p
  constructor
  · rintro ⟨q,⟨h1,h2⟩,rfl⟩
    change l+s ≤ r (walk e γ s q) ∧ r (walk e γ s q) ≤ u+s
    rw [walk_height e r h s q (hl.trans_le h1) (by linarith)]
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨h1,h2⟩
    refine ⟨walk e γ (-s) p,?_,?_⟩
    · change l ≤ r _ ∧ r _ ≤ u
      rw [walk_height e r h (-s) p (hs.trans_le h1) (by linarith)]
      exact ⟨by linarith,by linarith⟩
    · simpa only [neg_neg] using walk_inverse e r h (-s) p (hs.trans_le h1) (by linarith)
#print axioms walk_integral
#print axioms walk_band
end Knot036.Tail
end
