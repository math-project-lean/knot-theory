import StreamEnd036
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

variable [IsManifold (eu) ∞ M] {ι : Type v}
variable (C : ι → Patch M) (ρ : ι → Plane → ℝ)

variable (R : ι → Plane → Frame4)

variable [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  (μ : Measure M) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]

variable {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
local notation "O" => NativeOrdered 4 1 W
local notation "AA" => NativeAlternating 4 2 W

variable (A B : W →L[ℝ] ℂ)
    (hh : ∀ v w, inner ℝ v w = inner ℝ (A v) (A w) + inner ℝ (B v) (B w))

include hh in
theorem primal_end (r H : M → ℝ) (hr : steady_end C ρ R μ r H)
    (n : ℕ) (hn : 0 < n) {J : Type*} [Zero J] (G : J → NForm M 2) (h0 : G 0 = 0)
    (hc : ∃ K : Set M, IsCompact K ∧ ∀ j, supportF (G j) ⊆ K)
    (hd : ∀ j, dForm (G j) = 0) (hp : ∀ j, j ≠ 0 → 0 < ∫ p, cross C ρ (G j) (G j) p ∂μ) :
    ∃ q : ℝ, ∀ (s : ι → Plane → O) (t : ι → Plane → AA) (a b : NForm M 1) (j : J),
      primal_data C ρ R s t →
      chart_field C a (fun i z => view1 A (s i z)) →
      chart_field C b (fun i z => view1 B (s i z)) →
      chart_field C 0 (fun i z => view2 A (t i z)) →
      chart_field C (G j) (fun i z => view2 B (t i z)) →
      ∀ F : ℕ → ℝ, sample_mass μ n H q (stream C R a b) F →
        slowBound F ∧ ((∀ i, F i ^ 2 ≤ F 0 ^ 2) → (∀ i z, z ∈ (C i).target → s i z = 0) ∧ j = 0) := by
  obtain ⟨q,hq⟩ := stream_end C ρ R μ r H hr n hn G h0 hc hd hp
  refine ⟨q,?_⟩
  intro s t a b j hs ha hb hu hv F hF
  have he := primal_forms C ρ R μ hr.1.1 hr.1.2.1 s t hs
  obtain ⟨hf,hl⟩ := hq a b j (he A a 0 ha hu) (he B b (G j) hb hv) F hF
  refine ⟨hf,fun h => ?_⟩
  obtain ⟨za,zb,zj⟩ := hl h
  refine ⟨fun i z hz => ?_,zj⟩
  exact split_one_zero A B hh _ (chart_field_zero C _ a ha za i z hz)
    (chart_field_zero C _ b hb zb i z hz)

theorem column_fields (J : ℂ →L[ℝ] W) (ha : ∀ z, A (J z) = 0) (hb : ∀ z, B (J z) = z)
    (a : NForm M 2) :
    let t := fun i z => J.compContinuousAlternatingMap (coord (C i) a.val z)
    chart_field C 0 (fun i z => view2 A (t i z)) ∧
    chart_field C a (fun i z => view2 B (t i z)) := by
  constructor
  · intro i z hz
    apply ContinuousAlternatingMap.ext
    intro v
    exact (ha _).symm
  · intro i z hz
    apply ContinuousAlternatingMap.ext
    intro v
    exact (hb _).symm

#print axioms primal_end
#print axioms column_fields
end Knot036.Tail
end
