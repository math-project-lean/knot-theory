import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalFullPerturbedBodyHasItsActualEnergyControl
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 40000
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryZeroTraceAllowsSimultaneousDiagonalActualCurvatureControl

universe u

/-- The exceptional sets are attached to an already fixed choice of
indices. The bound uses only their outer indices. -/
private theorem outside_the_summable_exceptions
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (f : ℕ → X → E) (g : X → E)
    (hbad : ∀ j : ℕ,
      μ {q | (2 : ℝ≥0∞)⁻¹ ^ j ≤ edist (f j q) (g q)} ≤ (2 : ℝ≥0∞)⁻¹ ^ j) :
    ∀ᵐ q ∂μ, Tendsto (fun j => f j q) atTop (𝓝 (g q)) := by
  classical
  let bad : ℕ → Set X := fun j =>
    {q | (2 : ℝ≥0∞)⁻¹ ^ j ≤ edist (f j q) (g q)}
  have hseries : (∑' j, μ (bad j)) ≠ (⊤ : ℝ≥0∞) := by
    have hmajor : (∑' j, μ (bad j)) ≤ ∑' j : ℕ, (2 : ℝ≥0∞)⁻¹ ^ j :=
      ENNReal.tsum_le_tsum hbad
    refine ne_top_of_le_ne_top ?_ hmajor
    simpa only [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      using ENNReal.ofNat_ne_top
  have hnull : μ (Filter.atTop.limsup bad) = 0 :=
    measure_limsup_atTop_eq_zero hseries
  have hout : ∀ᵐ q ∂μ, q ∉ Filter.atTop.limsup bad := by
    rw [ae_iff]
    exact measure_mono_null (fun q h => Classical.not_not.mp h) hnull
  filter_upwards [hout] with q hq
  change q ∈ (Filter.atTop.limsup bad)ᶜ at hq
  rw [limsup_eq_iInf_iSup_of_nat] at hq
  simp only [bad, Set.iSup_eq_iUnion, Set.iInf_eq_iInter, Set.compl_iInter,
    Set.compl_iUnion, Set.mem_iUnion, Set.mem_iInter, Set.mem_compl_iff,
    Set.mem_ofPred_eq, not_le] at hq
  obtain ⟨N, hN⟩ := hq
  refine EMetric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (2 : ℝ≥0∞)⁻¹ ^ r < ε :=
    ENNReal.exists_inv_two_pow_lt hε.ne'
  refine ⟨max N r, fun j hj => ?_⟩
  have hbase : (2 : ℝ≥0∞)⁻¹ ≤ 1 := by
    calc
      (2 : ℝ≥0∞)⁻¹ = 1 - (2 : ℝ≥0∞)⁻¹ := ENNReal.one_sub_inv_two.symm
      _ ≤ 1 := tsub_le_self
  have hdec : (2 : ℝ≥0∞)⁻¹ ^ j ≤ (2 : ℝ≥0∞)⁻¹ ^ r :=
    pow_le_pow_of_le_one (by positivity) hbase ((le_max_right N r).trans hj)
  exact (hN j ((le_max_left N r).trans hj)).trans (hdec.trans_lt hr)

/-- Each row has its own tail constraint and its own convergence in
measure. No monotonicity between rows is needed. -/
private theorem simultaneous_row_thresholds
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (f : ℕ → ℕ → X → E) (g : X → E)
    (P : ℕ → ℕ → Prop)
    (hP : ∀ j, ∀ᶠ n in atTop, P j n)
    (hf : ∀ j, TendstoInMeasure μ (f j) atTop g) :
    ∃ N : ℕ → ℕ, ∀ k : ℕ → ℕ, (∀ j, N j ≤ k j) →
      (∀ j, P j (k j)) ∧
      ∀ᵐ q ∂μ, Tendsto (fun j => f j (k j) q) atTop (𝓝 (g q)) := by
  classical
  have htail (j : ℕ) : ∃ m : ℕ, ∀ n ≥ m, P j n :=
    eventually_atTop.1 (hP j)
  choose m hm using htail
  let t : ℕ → ℕ := fun j => ExistsSeqTendstoAe.seqTendstoAeSeq (hf j) j
  have hbound (j n : ℕ) (hn : t j ≤ n) :
      μ {q | (2 : ℝ≥0∞)⁻¹ ^ j ≤ edist (f j n q) (g q)} ≤ (2 : ℝ≥0∞)⁻¹ ^ j :=
    ExistsSeqTendstoAe.seqTendstoAeSeq_spec (hf j) j n hn
  refine ⟨fun j => max (m j) (t j), ?_⟩
  intro k hk
  constructor
  · intro j
    exact hm j (k j) ((le_max_left _ _).trans (hk j))
  · refine outside_the_summable_exceptions μ (fun j => f j (k j)) g ?_
    intro j
    exact hbound j (k j) ((le_max_right _ _).trans (hk j))

/-- The zero of L² has an a.e. zero representative. After a choice of
indices we need only countably many identifications of representatives. -/
private theorem transfer_to_actual_values
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (e : ℕ → ℕ → Lp E 2 μ)
    (v : ℕ → ℕ → X → E)
    (P : ℕ → ℕ → Prop)
    (hP : ∀ j, ∀ᶠ n in atTop, P j n)
    (he : ∀ j, Tendsto (e j) atTop (𝓝 0))
    (hv : ∀ j n, ∀ᵐ q ∂μ, e j n q = v j n q) :
    ∃ N : ℕ → ℕ, ∀ k : ℕ → ℕ, (∀ j, N j ≤ k j) →
      (∀ j, P j (k j)) ∧
      ∀ᵐ q ∂μ, Tendsto (fun j => v j (k j) q) atTop (𝓝 0) := by
  let f : ℕ → ℕ → X → E := fun j n q => e j n q
  let g : X → E := fun q => (0 : Lp E 2 μ) q
  have hmeasure (j : ℕ) : TendstoInMeasure μ (f j) atTop g :=
    tendstoInMeasure_of_tendsto_Lp (he j)
  obtain ⟨N, hN⟩ := simultaneous_row_thresholds μ f g P hP hmeasure
  refine ⟨N, ?_⟩
  intro k hk
  obtain ⟨hgood, hconv⟩ := hN k hk
  refine ⟨hgood, ?_⟩
  have hchosen : ∀ᵐ q ∂μ, ∀ j, f j (k j) q = v j (k j) q :=
    ae_all_iff.mpr fun j => hv j (k j)
  have hzero : ∀ᵐ q ∂μ, g q = 0 := Lp.coeFn_zero E 2 μ
  filter_upwards [hchosen, hzero, hconv] with q hq hz ht
  rw [hz] at ht
  exact ht.congr fun j => hq j

/-- Replacing the projection of the approximant by the projection of
the limit adds a term tending to zero in the same norm. -/
private theorem cancel_the_approximating_projection
    {Y : Type*} [NormedAddCommGroup Y]
    (slot p perturb : ℕ → Y) (target : Y)
    (hs : Tendsto slot atTop (𝓝 0))
    (hp : Tendsto p atTop (𝓝 target)) :
    let z := fun n => slot n - p n - perturb n
    Tendsto (fun n => target + (perturb n + z n)) atTop (𝓝 0) := by
  let z := fun n => slot n - p n - perturb n
  have hdiff : Tendsto (fun n => slot n - p n) atTop (𝓝 (-target)) := by
    have h := hs.sub hp
    rw [zero_sub] at h
    exact h
  have hsum : Tendsto (fun n => perturb n + z n) atTop (𝓝 (-target)) := by
    refine hdiff.congr fun n => ?_
    change slot n - p n = perturb n + (slot n - p n - perturb n)
    abel
  have hc : Tendsto (fun _ : ℕ => target) atTop (𝓝 target) :=
    tendsto_const_nhds
  have htotal := hc.add hsum
  rw [add_neg_cancel] at htotal
  exact htotal

private theorem actual_error_in_one_row :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ («Π₀» : FamilyAt Knot) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
      (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B : Bool → ℝ)
      (Ω : ActualCore S → Coefficients → PhysicalBodyRead S)
      (b : Coefficients) (x : S.Configuration) (a : ℕ → ActualCore S)
      (y : ℕ → EquationSpace S) (F W : ℕ → ASDClosedGraph.TwoForm S.bundle)
      (H : ASDClosedGraph.TwoForm S.bundle),
      actualFullZeroTrace S «Π₀» V path γ ε C M L B Ω b x a y F W →
      sameNativeWeakCurvature S x H →
      Tendsto (fun n => actualCoreOf S (a n)) atTop (𝓝 x) ∧
      let read := readOriginalFullCurvature S
      let plus := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
      ∃ e : ℕ → PhysicalBodyRead S, Tendsto e atTop (𝓝 0) ∧
        ∀ n, ∀ᵐ q ∂S.measure, e n q =
          read (plus H) q + (Ω (a n) b q + read (plus (W n)) q) := by
  classical
  intro Knot disk ν omega S
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let : MeasurableSpace (NativeP S) := borel _
  intro hν hG hN hFlat hFrames «Π₀» V path γ ε C M L B Ω b x a y F W H htrace hH
  obtain ⟨⟨y₀, hy₀, hLim⟩, hStage⟩ := htrace
  obtain ⟨raw, proj, _, hproj, _, hBoth⟩ :=
    actual_continuous_reads S hν hG hN hFlat hFrames
  let slot : ASDDomains.JetSpace S.measure 2 (S.order-2) →L[ℝ] PhysicalBodyRead S :=
    PiLp.proj 2 _ 0
  let pn := fun n => proj (actualCoreOf S (a n))
  let zn := fun n => slot (y n).val - pn n - Ω (a n) b
  let e := fun n => proj x + (Ω (a n) b + zn n)
  let read := readOriginalFullCurvature S
  let plus := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
  have ha : Tendsto (fun n => actualCoreOf S (a n)) atTop (𝓝 x) :=
    (continuous_fst.tendsto _).comp hLim
  have hpn : Tendsto pn atTop (𝓝 (proj x)) := (hproj.tendsto x).comp ha
  have hy : Tendsto (fun n => slot (y n).val) atTop (𝓝 0) := by
    have hy' : Tendsto (fun n => y n) atTop (𝓝 y₀) :=
      (continuous_snd.tendsto _).comp hLim
    have ht : Tendsto (fun n => slot (y n).val) atTop (𝓝 (slot y₀.val)) :=
      (slot.continuous.tendsto _).comp ((continuous_subtype_val.tendsto _).comp hy')
    rwa [hy₀, map_zero] at ht
  have he : Tendsto e atTop (𝓝 0) :=
    cancel_the_approximating_projection (fun n => slot (y n).val) pn
      (fun n => Ω (a n) b) (proj x) hy hpn
  refine ⟨ha, e, he, ?_⟩
  intro n
  have hz : ∀ᵐ q ∂S.measure, zn n q = read (plus (W n)) q := by
    obtain ⟨_, _, T, d, hproto, _, _, _, hTread, hjet, heq⟩ := hStage n
    obtain ⟨_, hpₙ⟩ := hBoth (actualCoreOf S (a n)) (F n) hproto.2.2
    have hslot := high_graph_zero_slot S d (y n) (plus (F n)) (plus (W n)) T hjet heq
    filter_upwards [hslot, hTread, hpₙ, Lp.coeFn_sub (slot (y n).val) (pn n),
      Lp.coeFn_sub (slot (y n).val - pn n) (Ω (a n) b)] with q hs hd hq hsub htot
    change slot (y n).val q = read (plus (F n)) q + read (plus (W n)) q + read T q at hs
    change pn n q = read (plus (F n)) q at hq
    change read T q = Ω (a n) b q at hd
    change (slot (y n).val - pn n) q = slot (y n).val q - pn n q at hsub
    change zn n q = (slot (y n).val - pn n) q - Ω (a n) b q at htot
    rw [htot, hsub, hs, hq, hd]
    abel
  filter_upwards [hz, (hBoth x H hH).2, Lp.coeFn_add (Ω (a n) b) (zn n),
    Lp.coeFn_add (proj x) (Ω (a n) b + zn n)] with q hw hread hinner houter
  change proj x q = read (plus H) q at hread
  change (Ω (a n) b + zn n) q = Ω (a n) b q + zn n q at hinner
  change e n q = proj x q + (Ω (a n) b + zn n) q at houter
  change e n q = read (plus H) q + (Ω (a n) b q + read (plus (W n)) q)
  rw [houter, hinner, hread, hw]


theorem all_sufficiently_far_core_choices_have_vanishing_pointwise_total_error_for_the_actual_sequence :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ («Π₀» : FamilyAt Knot) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
      (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B : Bool → ℝ)
      (Ω : ActualCore S → Coefficients → PhysicalBodyRead S)
      (b : Coefficients) (x : ℕ → S.Configuration) (a : ℕ → ℕ → ActualCore S)
      (y : ℕ → ℕ → EquationSpace S)
      (F W : ℕ → ℕ → ASDClosedGraph.TwoForm S.bundle)
      (H : ℕ → ASDClosedGraph.TwoForm S.bundle),
      (∀ j, actualFullZeroTrace S «Π₀» V path γ ε C M L B Ω b
        (x j) (a j) (y j) (F j) (W j)) →
      (∀ j, sameNativeWeakCurvature S (x j) (H j)) →
      ∀ δ : ℕ → ℝ, (∀ j, 0 < δ j) →
        ∃ N : ℕ → ℕ, ∀ k : ℕ → ℕ, (∀ j, N j ≤ k j) →
          (∀ j, dist (actualCoreOf S (a j (k j))) (x j) < δ j) ∧
          let read := readOriginalFullCurvature S
          let plus := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
          ∀ᵐ q ∂S.measure,
            Tendsto (fun j => read (plus (H j)) q +
              (Ω (a j (k j)) b q + read (plus (W j (k j))) q)) atTop (𝓝 0) := by
  classical
  intro Knot disk ν omega S
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let : MeasurableSpace (NativeP S) := borel _
  intro hν hG hN hFlat hFrames «Π₀» V path γ ε C M L B Ω b x a y F W H
    htrace hH δ hδ
  let read := readOriginalFullCurvature S
  let plus := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
  let v := fun (j n : ℕ) (q : NativeP S) =>
    read (plus (H j)) q + (Ω (a j n) b q + read (plus (W j n)) q)
  let P := fun j n => dist (actualCoreOf S (a j n)) (x j) < δ j
  have hrow (j : ℕ) :
      Tendsto (fun n => actualCoreOf S (a j n)) atTop (𝓝 (x j)) ∧
      ∃ e : ℕ → PhysicalBodyRead S, Tendsto e atTop (𝓝 0) ∧
        ∀ n, ∀ᵐ q ∂S.measure, e n q = v j n q :=
    actual_error_in_one_row S hν hG hN hFlat hFrames «Π₀» V path γ ε C M L B Ω b
      (x j) (a j) (y j) (F j) (W j) (H j) (htrace j) (hH j)
  have hP (j : ℕ) : ∀ᶠ n in atTop, P j n :=
    Metric.tendsto_nhds.mp (hrow j).1 (δ j) (hδ j)
  have hreps (j : ℕ) : ∃ e : ℕ → PhysicalBodyRead S, Tendsto e atTop (𝓝 0) ∧
      ∀ n, ∀ᵐ q ∂S.measure, e n q = v j n q := (hrow j).2
  choose e he hv using hreps
  exact transfer_to_actual_values S.measure e v P hP he hv

end KnotHolonomy.ProofExecution20261113.OriginalEveryZeroTraceAllowsSimultaneousDiagonalActualCurvatureControl
