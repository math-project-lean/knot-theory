import KnotHolonomy.FullContracts20261013.ASDWeightedGauge
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Sequences
import Mathlib.Geometry.Manifold.VectorBundle.Basic

/- Draft: no native execution or kernel validation yet. -/
noncomputable section
open Set Filter Bundle Manifold
open scoped Topology Manifold
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ProofExecution20261113.EndGaugeClosureSequences
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open ASDSectors ASDWeightedGauge
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : FramedSU2Bundle.{u} d G)

/-- The original total space has a countable trivialization cover. -/
theorem originalTotal_secondCountable : SecondCountableTopology (OriginalTotal E) := by
  letI : ChartedSpace (ASDGeometry.Complement G × SU2Model) (OriginalTotal E) :=
    FiberBundle.chartedSpace'
  obtain ⟨s, hs, hcover⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun q : ASDGeometry.Complement G =>
      (trivializationAt SU2Model E.Fiber q).baseSet)
    (fun q => (trivializationAt SU2Model E.Fiber q).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt SU2Model E.Fiber q))
  let z : ASDGeometry.Complement G → OriginalTotal E := fun q => ⟨q, 0⟩
  apply ChartedSpace.secondCountable_of_countable_cover
    (ASDGeometry.Complement G × SU2Model) (s := z '' s)
  · apply Set.eq_univ_iff_forall.mpr
    intro x
    have hx : x.proj ∈ ⋃ q ∈ s, (trivializationAt SU2Model E.Fiber q).baseSet := by
      rw [hcover]; trivial
    simp only [mem_iUnion] at hx ⊢
    obtain ⟨q, hq, hxq⟩ := hx
    refine ⟨z q, ⟨q, hq, rfl⟩, ?_⟩
    change x ∈ (trivializationAt SU2Model E.Fiber q).source
    exact (Trivialization.mem_source _).2 hxq
  · exact hs.image z

/-- Compact-open on the literal forward and inverse maps is first countable. -/
theorem continuousGauge_firstCountable : FirstCountableTopology (ContinuousGauge E) := by
  letI : SecondCountableTopology (OriginalTotal E) := originalTotal_secondCountable E
  letI : LocallyCompactSpace (ASDGeometry.Complement G) :=
    ChartedSpace.locallyCompactSpace (Model 4) (ASDGeometry.Complement G)
  letI : ChartedSpace (ASDGeometry.Complement G × SU2Model) (OriginalTotal E) :=
    FiberBundle.chartedSpace'
  letI : LocallyCompactSpace (OriginalTotal E) :=
    ChartedSpace.locallyCompactSpace (ASDGeometry.Complement G × SU2Model) (OriginalTotal E)
  exact TopologicalSpace.firstCountableTopology_induced _ _
    (fun u : ContinuousGauge E => (ContinuousGauge.forward E u, ContinuousGauge.backward E u))

variable (H : EndGeometry E) {ν : ℕ} {omega : ℝ}
  (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G)
  (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection)
  (DE : NativeEndConnection E H Aref) (m : ℕ)

/-- Actual original core graph admits a single converging sequence at every closure point. -/
theorem gaugeJetSet_sequence (x : Gauge E H atlas g μ Aref DE m) :
    ∃ u : ℕ → SmoothCore E H atlas g μ Aref DE m,
      Tendsto (fun n => coreGraphMap E H atlas g μ Aref DE m (u n)) atTop (𝓝 x.val) := by
  letI : FirstCountableTopology (ContinuousGauge E) := continuousGauge_firstCountable E
  have hx : x.val ∈ closure (range (coreGraphMap E H atlas g μ Aref DE m)) := x.property
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp hx
  choose u hu using hv
  refine ⟨u, ?_⟩
  simpa only [hu] using hlim
end KnotHolonomy.ProofExecution20261113.EndGaugeClosureSequences
