import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeOrbitsSeparateEveryActualRestrictedQuotient
import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
import KnotHolonomy.ProofExecution20261113.EndGaugeClosureSequences
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Metrizable.Urysohn

noncomputable section
open Set Function Filter TopologicalSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open scoped _root_.Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6700000
set_option synthInstance.maxHeartbeats 500000

open Bundle Manifold
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors ASDWeightedGauge
open KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeOrbitsSeparateEveryActualRestrictedQuotient

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualWeakGaugeGraphExtractsTheSameArrowForEveryConvergingPair

universe u

section BundleTopology

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

/-- Two limits over one base point can be compared in the very same trivialization. -/
private theorem totalHausdorff : T2Space (OriginalTotal E) := by
  apply t2_iff_nhds.mpr
  intro x y h
  have hp := FiberBundle.continuous_proj SU2Model E.Fiber
  have he : x.proj = y.proj :=
    tendsto_nhds_unique' h ((hp.tendsto x).mono_left inf_le_left)
      ((hp.tendsto y).mono_left inf_le_right)
  let e := trivializationAt SU2Model E.Fiber x.proj
  have hx : x ∈ e.source := FiberBundle.mem_trivializationAt_proj_source
  have hy : y ∈ e.source := by
    apply (Trivialization.mem_source _).mpr
    change y.proj ∈ e.baseSet
    rw [← he]
    exact (Trivialization.mem_source _).mp hx
  have eq : e x = e y :=
    tendsto_nhds_unique' h ((e.continuousAt hx).tendsto.mono_left inf_le_left)
      ((e.continuousAt hy).tendsto.mono_left inf_le_right)
  exact e.toOpenPartialHomeomorph.injOn hx hy eq

/-- Metrize the given compact-open pair topology, retaining both directions. -/
private theorem gaugePseudoMetrizable : PseudoMetrizableSpace (ContinuousGauge E) := by
  let _ : SecondCountableTopology (OriginalTotal E) :=
    EndGaugeClosureSequences.originalTotal_secondCountable E
  let _ : LocallyCompactSpace (ASDGeometry.Complement G) :=
    ChartedSpace.locallyCompactSpace (Model 4) (ASDGeometry.Complement G)
  let _ : ChartedSpace (ASDGeometry.Complement G × SU2Model) (OriginalTotal E) :=
    FiberBundle.chartedSpace'
  let _ : LocallyCompactSpace (OriginalTotal E) :=
    ChartedSpace.locallyCompactSpace (ASDGeometry.Complement G × SU2Model) (OriginalTotal E)
  let _ : T2Space (OriginalTotal E) := totalHausdorff E
  let _ : MetrizableSpace (OriginalTotal E) :=
    metrizableSpace_of_t3_secondCountable (OriginalTotal E)
  have hi : _root_.Topology.IsInducing (fun u : ContinuousGauge E =>
      (ContinuousGauge.forward E u, ContinuousGauge.backward E u)) := ⟨rfl⟩
  exact hi.pseudoMetrizableSpace

end BundleTopology

/-- Approximate all three coordinates simultaneously. The two endpoint errors
vanish on the whole sequence. The gauge error can then be restricted along
whichever subsequence the extraction on the dense graph supplies. -/
private theorem extractClosure.{v₁, v₂} {U : Type v₁} {X : Type v₂}
    [PseudoMetricSpace U] [PseudoMetricSpace X] (R : Set (U × X × X))
    (extract : ∀ (w : ℕ → U) (x y : ℕ → X) (a b : X),
      (∀ n, (w n, x n, y n) ∈ R) →
      Tendsto x atTop (𝓝 a) → Tendsto y atTop (𝓝 b) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z : U, Tendsto (w ∘ φ) atTop (𝓝 z))
    (un : ℕ → U) (an bn : ℕ → X) (a b : X)
    (hr : ∀ n, (un n, an n, bn n) ∈ closure R)
    (ha : Tendsto an atTop (𝓝 a)) (hb : Tendsto bn atTop (𝓝 b)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z : U, Tendsto (un ∘ φ) atTop (𝓝 z) := by
  classical
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pos (n : ℕ) : 0 < ε n := by
    unfold ε
    positivity
  have approx (n : ℕ) : ∃ p ∈ R, dist (un n, an n, bn n) p < ε n :=
    Metric.mem_closure_iff.mp (hr n) (ε n) (pos n)
  choose p hp hd using approx
  have bounds (n : ℕ) :
      dist (un n) (p n).1 < ε n ∧
      dist (an n) (p n).2.1 < ε n ∧ dist (bn n) (p n).2.2 < ε n := by
    have hn := hd n
    rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff] at hn
    exact hn
  have hx : Tendsto (fun n => (p n).2.1) atTop (𝓝 a) :=
    ha.congr_dist (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (bounds n).2.1.le) hε)
  have hy : Tendsto (fun n => (p n).2.2) atTop (𝓝 b) :=
    hb.congr_dist (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (bounds n).2.2.le) hε)
  obtain ⟨φ,hφ,z,hz⟩ := extract (fun n => (p n).1)
    (fun n => (p n).2.1) (fun n => (p n).2.2) a b hp hx hy
  have hu : Tendsto (fun n => dist (p n).1 (un n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) ?_ hε
    intro n
    rw [dist_comm]
    exact (bounds n).1.le
  exact ⟨φ,hφ,z,hz.congr_dist (hu.comp hφ.tendsto_atTop)⟩

section Core

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk ν omega)

/-- The dense triples live in the actual subtypes, so both graph
closedness and subsequent extraction refer to their original topology. -/
private def coreTriples : Set (S.Gauge × S.Configuration × S.Configuration) :=
  {p | ∃ (w : ArrowCore S) (x y : ConnCore S), coreArrow S w x y ∧
    (arrowCorePoint S w, connCorePoint S x, connCorePoint S y) = p}

private theorem closureJoint (w : S.Gauge) (a b : S.Configuration) :
    (w,a,b) ∈ closure (coreTriples S) ↔ jointLimit S w a b := by
  classical
  let _ : FirstCountableTopology (ContinuousGauge S.bundle) :=
    EndGaugeClosureSequences.continuousGauge_firstCountable S.bundle
  rw [mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨p,hp,ht⟩
    have reps : ∀ n, ∃ (v : ArrowCore S) (x y : ConnCore S),
        coreArrow S v x y ∧
        (arrowCorePoint S v, connCorePoint S x, connCorePoint S y) = p n := hp
    choose v x y he heq using reps
    have ht' : Tendsto (fun n =>
        (arrowCorePoint S (v n), connCorePoint S (x n), connCorePoint S (y n)))
        atTop (𝓝 (w,a,b)) := ht.congr (fun n => (heq n).symm)
    exact ⟨v,x,y,he,tendsto_subtype_rng.mp ht'.fst_nhds,
      tendsto_subtype_rng.mp ht'.snd_nhds.fst_nhds,
      tendsto_subtype_rng.mp ht'.snd_nhds.snd_nhds⟩
  · rintro ⟨v,x,y,he,hw,hx,hy⟩
    have hw' : Tendsto (arrowCorePoint S ∘ v) atTop (𝓝 w) :=
      tendsto_subtype_rng.mpr hw
    have hx' : Tendsto (connCorePoint S ∘ x) atTop (𝓝 a) :=
      tendsto_subtype_rng.mpr hx
    have hy' : Tendsto (connCorePoint S ∘ y) atTop (𝓝 b) :=
      tendsto_subtype_rng.mpr hy
    exact ⟨fun n => (arrowCorePoint S (v n),connCorePoint S (x n),connCorePoint S (y n)),
      fun n => ⟨v n,x n,y n,he n,rfl⟩,hw'.prodMk_nhds (hx'.prodMk_nhds hy')⟩

private theorem extractCoreTriples (hex : GaugeExtraction S)
    (w : ℕ → S.Gauge) (x y : ℕ → S.Configuration) (a b : S.Configuration)
    (hr : ∀ n, (w n,x n,y n) ∈ coreTriples S)
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z : S.Gauge, Tendsto (w ∘ φ) atTop (𝓝 z) := by
  classical
  have reps : ∀ n, ∃ (v : ArrowCore S) (s t : ConnCore S),
      coreArrow S v s t ∧
      (arrowCorePoint S v,connCorePoint S s,connCorePoint S t) = (w n,x n,y n) := hr
  choose v s t he heq using reps
  have h₁ (n : ℕ) : arrowCorePoint S (v n) = w n := congrArg Prod.fst (heq n)
  have h₂ (n : ℕ) : connCorePoint S (s n) = x n :=
    congrArg Prod.fst (congrArg Prod.snd (heq n))
  have h₃ (n : ℕ) : connCorePoint S (t n) = y n :=
    congrArg Prod.snd (congrArg Prod.snd (heq n))
  have hs : Tendsto (connCorePoint S ∘ s) atTop (𝓝 a) :=
    hx.congr (fun n => (h₂ n).symm)
  have ht : Tendsto (connCorePoint S ∘ t) atTop (𝓝 b) :=
    hy.congr (fun n => (h₃ n).symm)
  obtain ⟨φ,hφ,g,j,hg⟩ := hex v s t a b he
    (tendsto_subtype_rng.mp hs) (tendsto_subtype_rng.mp ht)
  have hmem : (g,j) ∈ closure (range (arrowRead S)) :=
    isClosed_closure.mem_of_tendsto hg
      (Eventually.of_forall fun n => subset_closure (mem_range_self (v (φ n))))
  let z : S.Gauge := ⟨(g,j),hmem⟩
  have hz : Tendsto (fun n => arrowCorePoint S (v (φ n))) atTop (𝓝 z) :=
    tendsto_subtype_rng.mpr hg
  exact ⟨φ,hφ,z,hz.congr (fun n => h₁ (φ n))⟩

end Core

theorem the_actual_weak_gauge_graph_extracts_the_same_arrow_for_every_converging_pair :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions → Measured S →
    S.OriginalDomainGaugeAdmissionOutput ∧
    TopologicalSpace.PseudoMetrizableSpace (ASDWeightedGauge.ContinuousGauge S.bundle) ∧
    IsClosed {p : S.Gauge × S.Configuration × S.Configuration |
      weakArrow S p.1 p.2.1 p.2.2} ∧
    ∀ (un : ℕ → S.Gauge) (an bn : ℕ → S.Configuration) (a b : S.Configuration),
      (∀ n, weakArrow S (un n) (an n) (bn n)) →
      Tendsto an atTop (𝓝 a) → Tendsto bn atTop (𝓝 b) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : S.Gauge,
        Tendsto (un ∘ φ) atTop (𝓝 u) ∧ weakArrow S u a b ∧
        ∀ (cn dn : ℕ → S.Configuration) (c d : S.Configuration),
          (∀ n, weakArrow S (un (φ n)) (cn n) (dn n)) →
          Tendsto cn atTop (𝓝 c) → Tendsto dn atTop (𝓝 d) → weakArrow S u c d := by
  intro K disk ν omega S hGeom hM
  obtain ⟨hDom,hex,_⟩ :=
    the_same_original_gauge_graph_separates_every_restricted_quotient S hGeom hM
  obtain ⟨_,hj,_⟩ :=
    the_same_original_weak_gauge_arrows_give_the_exact_smooth_pair_closure S hGeom hM
  have hmet := gaugePseudoMetrizable S.bundle
  have hrel (w : S.Gauge) (a b : S.Configuration) :
      weakArrow S w a b ↔ (w,a,b) ∈ closure (coreTriples S) :=
    (hj w a b).trans (closureJoint S w a b).symm
  have hclosed : IsClosed {p : S.Gauge × S.Configuration × S.Configuration |
      weakArrow S p.1 p.2.1 p.2.2} := by
    have heq : {p : S.Gauge × S.Configuration × S.Configuration |
        weakArrow S p.1 p.2.1 p.2.2} = closure (coreTriples S) :=
      Set.ext (fun p => hrel p.1 p.2.1 p.2.2)
    rw [heq]
    exact isClosed_closure
  refine ⟨hDom,hmet,hclosed,?_⟩
  intro un an bn a b hr ha hb
  let _ : PseudoMetrizableSpace (ContinuousGauge S.bundle) := hmet
  let _ : PseudoMetricSpace (ContinuousGauge S.bundle) :=
    pseudoMetrizableSpacePseudoMetric (ContinuousGauge S.bundle)
  obtain ⟨φ,hφ,z,hz⟩ := extractClosure (coreTriples S) (extractCoreTriples S hex)
    un an bn a b (fun n => (hrel _ _ _).mp (hr n)) ha hb
  have pass (cn dn : ℕ → S.Configuration) (c d : S.Configuration)
      (he : ∀ n, weakArrow S (un (φ n)) (cn n) (dn n))
      (hc : Tendsto cn atTop (𝓝 c)) (hd : Tendsto dn atTop (𝓝 d)) :
      weakArrow S z c d :=
    hclosed.mem_of_tendsto (hz.prodMk_nhds (hc.prodMk_nhds hd))
      (Eventually.of_forall he)
  exact ⟨φ,hφ,z,hz,pass (an ∘ φ) (bn ∘ φ) a b (fun n => hr (φ n))
    (ha.comp hφ.tendsto_atTop) (hb.comp hφ.tendsto_atTop),pass⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions → Measured S →
    S.OriginalDomainGaugeAdmissionOutput ∧
    TopologicalSpace.PseudoMetrizableSpace (ASDWeightedGauge.ContinuousGauge S.bundle) ∧
    IsClosed {p : S.Gauge × S.Configuration × S.Configuration |
      weakArrow S p.1 p.2.1 p.2.2} ∧
    ∀ (un : ℕ → S.Gauge) (an bn : ℕ → S.Configuration) (a b : S.Configuration),
      (∀ n, weakArrow S (un n) (an n) (bn n)) →
      Tendsto an atTop (𝓝 a) → Tendsto bn atTop (𝓝 b) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : S.Gauge,
        Tendsto (un ∘ φ) atTop (𝓝 u) ∧ weakArrow S u a b ∧
        ∀ (cn dn : ℕ → S.Configuration) (c d : S.Configuration),
          (∀ n, weakArrow S (un (φ n)) (cn n) (dn n)) →
          Tendsto cn atTop (𝓝 c) → Tendsto dn atTop (𝓝 d) → weakArrow S u c d := the_actual_weak_gauge_graph_extracts_the_same_arrow_for_every_converging_pair.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualWeakGaugeGraphExtractsTheSameArrowForEveryConvergingPair
