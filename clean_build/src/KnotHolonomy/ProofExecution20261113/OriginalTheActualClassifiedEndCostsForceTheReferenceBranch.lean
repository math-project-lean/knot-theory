import KnotHolonomy.ProofExecution20261113.OriginalSmallClassifiedTimesOnEveryFarBandHaveTheReferenceLabel

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 159000
set_option maxHeartbeats 380000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100

open Set Filter Function Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise ENNReal NNReal
open KnotHolonomy.Dots.Interface KnotHolonomy.Family
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (Gauge act)
open KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
open KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison
open KnotHolonomy.ProofExecution20261113
open OriginalFullPerturbedBodyHasItsActualEnergyControl

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.FullContracts20261013.CobordismPerturbations (EndRestrictionOutput)
open OriginalASDLinearizationToNativeFredholm
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalTheTimeTraceGapCostsOnlyTheSquareRootOfNativeEnergy
open OriginalOneOutgoingDiskSeparatesBothActualFlatGaugeOrbits

attribute [local instance] LieRing.ofAssociativeRing

open OriginalSmallClassifiedTimesOnEveryFarBandHaveTheReferenceLabel

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualClassifiedEndCostsForceTheReferenceBranch

universe u

/-- Both thresholds are attached to the same energy budget. In particular,
the conversion from a classified cost never requires a lower bound on U. -/
private theorem cost_threshold (E C : ℝ) (he : 0 < E) (hc : 0 < C) :
    ∃ η : ℝ, 0 < η ∧ η ≤ E ∧ (2 * C)^2 * η ≤ E := by
  have hpos : 0 < (2 * C)^2 := pow_pos (mul_pos (by norm_num) hc) _
  let η := min E (E / (2 * C)^2)
  have hη : 0 < η := lt_min he (div_pos he hpos)
  have hdiv : η ≤ E / (2 * C)^2 := min_le_right _ _
  have hmul := (le_div_iff₀ hpos).mp hdiv
  exact ⟨η, hη, min_le_left _ _, (mul_comm ((2 * C)^2) η).le.trans hmul⟩

section ActualRows

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Take the L² representative of the very same row function appearing in
the cost. The integral is evaluated in the given measure throughout. -/
private theorem square_of_row_norm {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {v : X → V} (hv : MemLp v 2 μ) :
    ‖hv.toLp v‖ ^ 2 = ∫ y, ‖v y‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv.coeFn_toLp] with y hy
  rw [hy, real_inner_self_eq_norm_sq]

private theorem small_row_representative
    (v : X → Triples) (hv : MemLp v 2 μ)
    (E : ℝ) (hint : (∫ y, ‖v y‖ ^ 2 ∂μ) ≤ E) :
    ∃ a' : Lp Triples 2 μ,
      (∀ᵐ y ∂μ, a' y = v y) ∧ ‖a'‖ ≤ 1 * Real.sqrt E := by
  refine ⟨hv.toLp v, hv.coeFn_toLp, ?_⟩
  have hs : ‖hv.toLp v‖ ^ 2 ≤ E := (square_of_row_norm hv).le.trans hint
  calc
    _ = Real.sqrt (‖hv.toLp v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt E := Real.sqrt_le_sqrt hs
    _ = _ := (one_mul _).symm

private theorem classified_row_representative
    (v : X → Triples) (hv : MemLp v 2 μ) (U : Lp Triples 2 μ)
    (E C η : ℝ)
    (hbudget : (2 * C)^2 * η ≤ E)
    (hU : ‖U‖^2 ≤ η)
    (hint : (∫ y, ‖v y‖^2 ∂μ) ≤ (2 * C)^2 * ‖U‖^2) :
    ∃ a' : Lp Triples 2 μ,
      (∀ᵐ y ∂μ, a' y = v y) ∧ ‖a'‖ ≤ 1 * Real.sqrt E := by
  apply small_row_representative v hv E
  calc
    _ ≤ (2 * C)^2 * ‖U‖^2 := hint
    _ ≤ (2 * C)^2 * η := mul_le_mul_of_nonneg_left hU (sq_nonneg _)
    _ ≤ E := hbudget

end ActualRows

/-- Identity gauge at the reference flat. No classification theorem
needs to be applied at the cofinal comparison times. -/
private theorem reference_gauge {K : Representative} (R : FlatConnection K) :
    ∃ g : Gauge K, act g R.val = R.val :=
  ⟨KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge.one K,
    KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act_one R.val⟩

theorem the_actual_classified_end_costs_force_the_reference_branch :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
  ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
  let K := OrientedDoubleTwistEmbedding.actualRepresentative m
  ∀ R F₀ : FlatConnection K,
    R.val.val = (referenceB m hm x.val).form →
    F₀.val.val = (residueB m hm (oldResidue m x)).form →
    ∀ {d : ImmersedDisk K} (S : ASDSetup.Raw.{u} d ν x.val), S.GeometryConditions →
    let P := NativeP S
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    ∃ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      (∀ e, ActualUncutEndRead S e (c e)) ∧
      ∃ ε : ℝ, 0 < ε ∧
      ∀ E C : ℝ, 0 < E → E < ε → 0 < C →
      ∃ η : ℝ, 0 < η ∧ η ≤ E ∧ (2 * C)^2 * η ≤ E ∧
      ∀ (a : ActualCore S) (A : ASDConfiguration.SmoothSU2Connection S.bundle)
        (F : ASDClosedGraph.TwoForm S.bundle),
        sameNativeSmoothPrototype S a A F →
      ∀ (R₁ : EndRestrictionOutput S (CobordismPerturbations.coreConnection S a)),
      let Aout : ∀ t : ℝ, 1 < t → SmoothConnection K := fun t ht =>
        R₁.connection true ⟨t, zero_lt_one.trans ht⟩ ht
      ∀ r : ℝ, 2 ≤ r →
      let T : Set P := (fun y : NativeEndCylinder K true => (c true y).val) ''
        {y | r ≤ y.2.val}
      (∫⁻ q in T, (ENNReal.ofReal ‖readOriginalFullCurvature S F q‖) ^ (2 : ℕ)
        ∂S.measure) ≤ ENNReal.ofReal E →
      let μ := patchedConeMeasure K (ν : ℝ)
      let rows := fun (t : ℝ) (ht : 1 < t) (A₀ : FlatConnection K) =>
        fun y => formRows ν (Aout t ht) y - formRows ν A₀.val y
      let Cost := fun (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 μ) (A₀ : FlatConnection K) =>
        MemLp (rows t ht A₀) 2 μ ∧
        (∫ y, ‖rows t ht A₀ y‖^2 ∂μ) ≤ (2 * C)^2 * ‖U‖^2
      let Classified := fun (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 μ)
          (A₀ J : FlatConnection K) (g : Gauge K) =>
        Cost t ht U A₀ ∧ (J = R ∨ J = F₀) ∧ act g J.val = A₀.val
      (∀ s ≥ r, ∃ t ∈ Ioc s (s+1), ∃ (ht : 1 < t) (U : Lp Triples 2 μ),
        ‖U‖^2 ≤ η ∧ ∃ A₀ J g, Classified t ht U A₀ J g) →
      let β := fun q : ℝ × KnotHolonomy.Family.KnotComplement.Complement K =>
        if ht : 1 < q.1 then rows q.1 ht R q.2 else 0
      let cost := fun (t : ℝ) (U : Lp Triples 2 μ) =>
        ‖U‖^2 + (∫ y, ‖β (t,y)‖^2 ∂μ)
      ((∃ r₀ : ℝ, ∀ s ≥ r₀,
          ∃ t ∈ Ioc s (s+1), ∃ (ht : 1 < t) (U : Lp Triples 2 μ),
            MemLp (rows t ht R) 2 μ ∧ cost t U < η) ∨
       (∃ D : Bool → ℝ → ℝ,
          let total := fun s : ℝ => ∫ z in Ioc s (s+1), D false z + D true z
          Tendsto total atTop (𝓝 0) ∧
          ∀ s ≥ (1 : ℝ),
            ∃ t ∈ Ioc s (s+1), ∃ (ht : 1 < t) (U : Lp Triples 2 μ),
              MemLp (rows t ht R) 2 μ ∧ cost t U ≤ total s)) →
      (∀ t ≥ r, ∀ (ht : 1 < t) (U : Lp Triples 2 μ),
        ‖U‖^2 ≤ η → ∀ A₀ J g, Classified t ht U A₀ J g →
          J = R ∧ act g R.val = A₀.val ∧ Cost t ht U A₀) ∧
      (∀ s ≥ r, ∃ t ∈ Ioc s (s+1), ∃ (ht : 1 < t) (U : Lp Triples 2 μ),
        ‖U‖^2 ≤ η ∧
        ∃ (A₀ : FlatConnection K) (g : Gauge K),
          act g R.val = A₀.val ∧ Cost t ht U A₀ ∧
          ∃ a' : Lp Triples 2 μ,
            (∀ᵐ y ∂μ, a' y = rows t ht A₀ y) ∧ ‖a'‖ ≤ Real.sqrt E) := by
  classical
  intro m hm x hx ν ell hν hell K R F₀ hR hF d S hG P
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  obtain ⟨c, hc, ε, hε, hprop⟩ :=
    small_classified_times_on_every_far_band_have_the_reference_label
      m hm x hx ν ell hν hell R F₀ hR hF S hG
  refine ⟨c, hc, ε, hε, ?_⟩
  intro E C he hlt hC
  obtain ⟨η, hη, hηE, hbudget⟩ := cost_threshold E C he hC
  refine ⟨η, hη, hηE, hbudget, ?_⟩
  intro a A F hProto R₁ Aout r hr T htail μ rows Cost Classified bands β cost supply
  let Mark := fun (t : ℝ) (J : FlatConnection K) =>
    ∃ ht : 1 < t, (J = R ∨ J = F₀) ∧
      ∃ (A₀ : FlatConnection K) (g : Gauge K), act g J.val = A₀.val ∧
      ∃ a' : Lp Triples 2 μ,
        (∀ᵐ y ∂μ, a' y = rows t ht A₀ y) ∧ ‖a'‖ ≤ 1 * Real.sqrt E
  have classifiedMark :
      ∀ (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 μ),
        ‖U‖^2 ≤ η → ∀ A₀ J g, Classified t ht U A₀ J g → Mark t J := by
    intro t ht U hu A₀ J g h
    obtain ⟨⟨hmem, hint⟩, hJ, hg⟩ := h
    exact ⟨ht, hJ, A₀, g, hg,
      classified_row_representative (rows t ht A₀) hmem U E C η hbudget hu hint⟩
  have bandMark : ∀ s ≥ r, ∃ t ∈ Ioc s (s+1), ∃ J, Mark t J := by
    intro s hs
    obtain ⟨t, ht₀, ht, U, hu, A₀, J, g, h⟩ := bands s hs
    exact ⟨t, ht₀, J, classifiedMark t ht U hu A₀ J g h⟩
  -- The threshold for the comparison bands is local to this connection.
  -- It is independent of the start of the classified bands.
  have late :
      ∃ r₀ : ℝ, ∀ s ≥ r₀,
        ∃ t ∈ Ioc s (s+1), ∃ (ht : 1 < t) (U : Lp Triples 2 μ),
          MemLp (rows t ht R) 2 μ ∧ cost t U < η := by
    rcases supply with ready | byLimit
    · exact ready
    obtain ⟨D, hD⟩ := byLimit
    let total := fun s : ℝ => ∫ z in Ioc s (s+1), D false z + D true z
    have hlim : Tendsto total atTop (𝓝 0) := hD.1
    obtain ⟨b, hb⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 η hη)
    refine ⟨max 1 b, ?_⟩
    intro s hs
    have h1 : (1 : ℝ) ≤ s := (le_max_left _ _).trans hs
    have h2 : b ≤ s := (le_max_right _ _).trans hs
    obtain ⟨t, hst, ht, U, hmem, hcost⟩ := hD.2 s h1
    exact ⟨t, hst, ht, U, hmem, lt_of_le_of_lt hcost (hb s h2)⟩
  have far : ∀ s ≥ r, ∃ t ≥ s, ∃ ht : 1 < t, MemLp (rows t ht R) 2 μ ∧
      (∫ y, ‖rows t ht R y‖^2 ∂μ) ≤ η := by
    intro s _
    obtain ⟨r₀, hlate⟩ := late
    obtain ⟨t, hst, ht, U, hmem, hcost⟩ := hlate (max s r₀) (le_max_right _ _)
    have hst' : s ≤ t := (le_max_left _ _).trans hst.1.le
    refine ⟨t, hst', ht, hmem, ?_⟩
    have βeq : ∀ y, β (t,y) = rows t ht R y := by
      intro y
      change (if h : 1 < t then rows t h R y else 0) = rows t ht R y
      rw [dite_eq_left ht]
    calc
      _ = ∫ y, ‖β (t,y)‖^2 ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun y => congrArg (fun v : Triples => ‖v‖^2) (βeq y).symm
      _ ≤ cost t U := le_add_of_nonneg_left (sq_nonneg ‖U‖)
      _ ≤ η := hcost.le
  have farMark : ∀ s ≥ r, ∃ t ≥ s, Mark t R := by
    intro s hs
    obtain ⟨t, ht₀, ht, hmem, hint⟩ := far s hs
    obtain ⟨g, hg⟩ := reference_gauge R
    exact ⟨t, ht₀, ht, Or.inl rfl, R, g, hg,
      small_row_representative (rows t ht R) hmem E (hint.trans hηE)⟩
  have hread := ((hprop a A F hProto R₁ r E hr he hlt).2 htail).2
  have hall : ∀ t ≥ r, ∀ J, Mark t J → J = R :=
    (hread.2 bandMark farMark).1
  have identify : ∀ t ≥ r, ∀ (ht : 1 < t) (U : Lp Triples 2 μ),
      ‖U‖^2 ≤ η → ∀ A₀ J g, Classified t ht U A₀ J g →
        J = R ∧ act g R.val = A₀.val ∧ Cost t ht U A₀ := by
    intro t hrt ht U hu A₀ J g h
    have heq := hall t hrt J (classifiedMark t ht U hu A₀ J g h)
    obtain ⟨hcost, _, hg⟩ := h
    rw [heq] at hg
    exact ⟨heq, hg, hcost⟩
  refine ⟨identify, ?_⟩
  intro s hs
  obtain ⟨t, ht₀, ht, U, hu, A₀, J, g, h⟩ := bands s hs
  obtain ⟨_, hg, hcost⟩ := identify t (hs.trans ht₀.1.le) ht U hu A₀ J g h
  refine ⟨t, ht₀, ht, U, hu, A₀, g, hg, hcost, ?_⟩
  obtain ⟨hmem, hint⟩ := hcost
  obtain ⟨a', ha, hb⟩ :=
    classified_row_representative (rows t ht A₀) hmem U E C η hbudget hu hint
  rw [one_mul] at hb
  exact ⟨a', ha, hb⟩

private theorem checkedExpected :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
  ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
  let K := OrientedDoubleTwistEmbedding.actualRepresentative m
  ∀ R F₀ : FlatConnection K,
    R.val.val = (referenceB m hm x.val).form →
    F₀.val.val = (residueB m hm (oldResidue m x)).form →
    ∀ {d : ImmersedDisk K} (S : ASDSetup.Raw.{u} d ν x.val), S.GeometryConditions →
    let P := NativeP S
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    ∃ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      (∀ e, ActualUncutEndRead S e (c e)) ∧
      ∃ ε : ℝ, 0 < ε ∧
      ∀ E C : ℝ, 0 < E → E < ε → 0 < C →
      ∃ η : ℝ, 0 < η ∧ η ≤ E ∧ (2 * C)^2 * η ≤ E ∧
      ∀ (a : ActualCore S) (A : ASDConfiguration.SmoothSU2Connection S.bundle)
        (F : ASDClosedGraph.TwoForm S.bundle),
        sameNativeSmoothPrototype S a A F →
      ∀ (R₁ : EndRestrictionOutput S (CobordismPerturbations.coreConnection S a)),
      let Aout : ∀ t : ℝ, 1 < t → SmoothConnection K := fun t ht =>
        R₁.connection true ⟨t, zero_lt_one.trans ht⟩ ht
      ∀ r : ℝ, 2 ≤ r →
      let T : Set P := (fun y : NativeEndCylinder K true => (c true y).val) ''
        {y | r ≤ y.2.val}
      (∫⁻ q in T, (ENNReal.ofReal ‖readOriginalFullCurvature S F q‖) ^ (2 : ℕ)
        ∂S.measure) ≤ ENNReal.ofReal E →
      let μ := patchedConeMeasure K (ν : ℝ)
      let rows := fun (t : ℝ) (ht : 1 < t) (A₀ : FlatConnection K) =>
        fun y => formRows ν (Aout t ht) y - formRows ν A₀.val y
      let Cost := fun (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 μ) (A₀ : FlatConnection K) =>
        MemLp (rows t ht A₀) 2 μ ∧
        (∫ y, ‖rows t ht A₀ y‖^2 ∂μ) ≤ (2 * C)^2 * ‖U‖^2
      let Classified := fun (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 μ)
          (A₀ J : FlatConnection K) (g : Gauge K) =>
        Cost t ht U A₀ ∧ (J = R ∨ J = F₀) ∧ act g J.val = A₀.val
      (∀ s ≥ r, ∃ t ∈ Ioc s (s+1), ∃ (ht : 1 < t) (U : Lp Triples 2 μ),
        ‖U‖^2 ≤ η ∧ ∃ A₀ J g, Classified t ht U A₀ J g) →
      let β := fun q : ℝ × KnotHolonomy.Family.KnotComplement.Complement K =>
        if ht : 1 < q.1 then rows q.1 ht R q.2 else 0
      let cost := fun (t : ℝ) (U : Lp Triples 2 μ) =>
        ‖U‖^2 + (∫ y, ‖β (t,y)‖^2 ∂μ)
      ((∃ r₀ : ℝ, ∀ s ≥ r₀,
          ∃ t ∈ Ioc s (s+1), ∃ (ht : 1 < t) (U : Lp Triples 2 μ),
            MemLp (rows t ht R) 2 μ ∧ cost t U < η) ∨
       (∃ D : Bool → ℝ → ℝ,
          let total := fun s : ℝ => ∫ z in Ioc s (s+1), D false z + D true z
          Tendsto total atTop (𝓝 0) ∧
          ∀ s ≥ (1 : ℝ),
            ∃ t ∈ Ioc s (s+1), ∃ (ht : 1 < t) (U : Lp Triples 2 μ),
              MemLp (rows t ht R) 2 μ ∧ cost t U ≤ total s)) →
      (∀ t ≥ r, ∀ (ht : 1 < t) (U : Lp Triples 2 μ),
        ‖U‖^2 ≤ η → ∀ A₀ J g, Classified t ht U A₀ J g →
          J = R ∧ act g R.val = A₀.val ∧ Cost t ht U A₀) ∧
      (∀ s ≥ r, ∃ t ∈ Ioc s (s+1), ∃ (ht : 1 < t) (U : Lp Triples 2 μ),
        ‖U‖^2 ≤ η ∧
        ∃ (A₀ : FlatConnection K) (g : Gauge K),
          act g R.val = A₀.val ∧ Cost t ht U A₀ ∧
          ∃ a' : Lp Triples 2 μ,
            (∀ᵐ y ∂μ, a' y = rows t ht A₀ y) ∧ ‖a'‖ ≤ Real.sqrt E) := the_actual_classified_end_costs_force_the_reference_branch.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualClassifiedEndCostsForceTheReferenceBranch
