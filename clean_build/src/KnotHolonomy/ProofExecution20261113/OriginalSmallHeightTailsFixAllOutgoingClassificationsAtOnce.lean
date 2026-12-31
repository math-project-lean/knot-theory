import KnotHolonomy.ProofExecution20261113.OriginalTheActualClassifiedEndCostsForceTheReferenceBranch
import KnotHolonomy.ProofExecution20261113.OriginalSmallFullCurvatureTailsGiveEveryActualClassifiedTime


noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 159000
set_option maxHeartbeats 680000000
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
set_option linter.style.haveILetI false

open OriginalTheActualClassifiedEndCostsForceTheReferenceBranch
open OriginalSmallFullCurvatureTailsGiveEveryActualClassifiedTime

namespace KnotHolonomy.ProofExecution20261113.OriginalSmallHeightTailsFixAllOutgoingClassificationsAtOnce

universe u

private theorem square_of_rows {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {v : X → V} (hv : MemLp v 2 μ) :
    ‖hv.toLp v‖ ^ 2 = ∫ y, ‖v y‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv.coeFn_toLp] with y hy
  rw [hy, real_inner_self_eq_norm_sq]

/-- The outgoing rows are read at the shared time chosen by the two-end
selector, so the L² representative must be made at that very time. -/
private theorem read_selected_rows {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {E C η : ℝ} (hbudget : (2 * C)^2 * η ≤ E)
    {U : Lp Triples 2 μ} (hu : ‖U‖^2 ≤ η)
    (v : X → Triples) (hv : MemLp v 2 μ)
    (hcost : (∫ y, ‖v y‖^2 ∂μ) ≤ (2 * C)^2 * ‖U‖^2) :
    ∃ a' : Lp Triples 2 μ, (∀ᵐ y ∂μ, a' y = v y) ∧ ‖a'‖ ≤ Real.sqrt E := by
  refine ⟨hv.toLp v, hv.coeFn_toLp, ?_⟩
  have hs : ‖hv.toLp v‖^2 ≤ E := by
    calc
      _ = ∫ y, ‖v y‖^2 ∂μ := square_of_rows hv
      _ ≤ (2 * C)^2 * ‖U‖^2 := hcost
      _ ≤ (2 * C)^2 * η := mul_le_mul_of_nonneg_left hu (sq_nonneg _)
      _ ≤ E := hbudget
  exact (Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt hs)

/-- Only the outgoing reference occurs in the unweighted comparison.
The incoming reference remains arbitrary throughout the selection. -/
private theorem outgoing_reference
    {K : Representative} (ν : ℕ)
    (Aout : ∀ t : ℝ, 1 < t → SmoothConnection K)
    (B R : FlatConnection K) (hb : B = R) :
    (fun q : ℝ × KnotHolonomy.Family.KnotComplement.Complement K =>
      if ht : 1 < q.1 then formRows ν (Aout q.1 ht) q.2 - formRows ν B.val q.2
      else 0) =
    (fun q : ℝ × KnotHolonomy.Family.KnotComplement.Complement K =>
      if ht : 1 < q.1 then formRows ν (Aout q.1 ht) q.2 - formRows ν R.val q.2
      else 0) := by
  subst B
  rfl

/-- Choose the comparison threshold before the smooth connection and cut.
The arbitrary positive test in the far comparison is specialized only
after the two end readings have been identified. -/
theorem small_height_tails_fix_all_outgoing_classifications_at_once :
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
    ∀ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      (∀ e, ActualUncutEndRead S e (c e)) →
      ∃ E₀ : ℝ, 0 < E₀ ∧
      ∀ E : ℝ, 0 < E → E < E₀ →
      ∀ C : Bool → ℝ, 0 < C true →
      ∀ ε : Bool → ℝ, (∀ e, 0 < ε e) →
      ∃ η : ℝ, 0 < η ∧ η ≤ E ∧ (2 * C true)^2 * η ≤ E ∧
      ∃ ζ : ℝ, 0 < ζ ∧
      ∀ (a : ActualCore S) (A : ASDConfiguration.SmoothSU2Connection S.bundle)
        (F : ASDClosedGraph.TwoForm S.bundle),
        sameNativeSmoothPrototype S a A F →
      ∀ (R₁ : EndRestrictionOutput S (CobordismPerturbations.coreConnection S a)),
      ∀ r : ℝ, 2 ≤ r →
      let f := fun q => ‖readOriginalFullCurvature S F q‖^2 / (2 : ℝ)
      Integrable f S.measure →
      let H := {q : P | r ≤ actualCompletedHeight d q.val}
      let L := ∫ q in H, f q ∂S.measure
      L < ζ →
      let T := (fun x : NativeEndCylinder K true => (c true x).val) ''
        {x | r ≤ x.2.val}
      let ρ := fun e (x : ℝ × EndBase K e) => f (c e (endTimeCylinder K e x)).val
      let D := fun e (t : ℝ) => ∫ y, ρ e (t,y) ∂endBaseVolume K ν e
      let cost := fun s : ℝ => ∫ z in Ioc s (s+1), D false z + D true z
      let energy := ∫⁻ q in T, (ENNReal.ofReal ‖readOriginalFullCurvature S F q‖) ^ (2 : ℕ)
        ∂S.measure
      energy ≤ ENNReal.ofReal η ∧ energy ≤ ENNReal.ofReal E ∧
      (∀ s ≥ r, 0 ≤ cost s ∧ cost s ≤ 2 * L ∧ cost s < η) ∧
      ∀ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
        B true = R →
      let β := fun e (q : ℝ × EndBase K e) =>
        if ht : 1 < q.1 then
          formRows ν (R₁.connection e ⟨q.1,zero_lt_one.trans ht⟩ ht) q.2 -
            formRows ν (B e).val q.2
        else 0
      let μ := patchedConeMeasure K (ν : ℝ)
      let rows := fun (t : ℝ) (ht : 1 < t) (A₀ : FlatConnection K) =>
        fun y => formRows ν (R₁.connection true ⟨t,zero_lt_one.trans ht⟩ ht) y -
          formRows ν A₀.val y
      let Cost := fun (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 μ) (A₀ : FlatConnection K) =>
        MemLp (rows t ht A₀) 2 μ ∧
        (∫ y, ‖rows t ht A₀ y‖^2 ∂μ) ≤ (2 * C true)^2 * ‖U‖^2
      let Label := fun (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 μ)
          (A₀ J : FlatConnection K) (g : Gauge K) =>
        Cost t ht U A₀ ∧ (J = R ∨ J = F₀) ∧ act g J.val = A₀.val
      ∀ Good Classified : ∀ e : Bool, ∀ t : ℝ, 1 < t →
        Lp Triples 2 (endBaseVolume K ν e) → Prop,
      (∀ e t ht U, Good e t ht U → ‖U‖ < ε e → Classified e t ht U) →
      (∀ t ht U, Classified true t ht U → ∃ A₀ J g, Label t ht U A₀ J g) →
      (∀ w s : ℝ, 0 ≤ w → 1 ≤ s →
        let Dw := fun e (z : ℝ) =>
          ∫ y, ρ e (z,y) + w * ‖β e (z,y)‖^2 ∂endBaseVolume K ν e
        ∃ t ∈ Ioc s (s+1), ∃ ht : 1 < t, ∀ e, ∃ U, Good e t ht U ∧
          ‖U‖^2 + w * (∫ y, ‖β e (t,y)‖^2 ∂endBaseVolume K ν e) ≤
            ∫ z in Ioc s (s+1), Dw false z + Dw true z) →
      (∀ δ : ℝ, 0 < δ → ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ s ≥ r₀,
        ∃ t ∈ Ioc s (s+1), ∃ (ht : 1 < t) (U : Lp Triples 2 μ),
          MemLp (rows t ht R) 2 μ ∧
          ‖U‖^2 + (∫ y, ‖β true (t,y)‖^2 ∂μ) < δ) →
      (∀ t ≥ r, ∀ (ht : 1 < t) (U : Lp Triples 2 μ),
        ‖U‖^2 ≤ η → ∀ A₀ J g, Label t ht U A₀ J g →
          J = R ∧ act g R.val = A₀.val ∧ Cost t ht U A₀) ∧
      ∀ s ≥ r, ∃ t ∈ Ioc s (s+1), ∃ ht : 1 < t,
        ∃ U : ∀ e, Lp Triples 2 (endBaseVolume K ν e),
          (∀ e, Good e t ht (U e) ∧ ‖U e‖ < ε e ∧ Classified e t ht (U e) ∧
            ‖U e‖^2 ≤ cost s ∧ ‖U e‖^2 ≤ η) ∧
          ∃ (A₀ J : FlatConnection K) (g : Gauge K),
            Label t ht (U true) A₀ J g ∧ J = R ∧ act g R.val = A₀.val ∧
            Cost t ht (U true) A₀ ∧
            ∃ a' : Lp Triples 2 μ,
              (∀ᵐ y ∂μ, a' y = rows t ht A₀ y) ∧ ‖a'‖ ≤ Real.sqrt E := by
  classical
  intro m hm x hx ν ell hν hell K R F₀ hR hF d S hG P
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  refine fun c hc => ?_
  obtain ⟨unique, height⟩ :=
    small_full_curvature_tails_give_every_actual_classified_time S c hc
  obtain ⟨c', hc', E₀, hE₀, branch⟩ :=
    the_actual_classified_end_costs_force_the_reference_branch
      m hm x hx ν ell hν hell R F₀ hR hF S hG
  have heq : c' = c := unique c' hc'
  subst c'
  refine ⟨E₀, hE₀, ?_⟩
  intro E hE hlt C hC ε hε
  obtain ⟨η, hη, hηE, hbudget, classify⟩ := branch E (C true) hE hlt hC
  obtain ⟨ζ, hζ, readHeight⟩ := height η ε hη hε
  refine ⟨η, hη, hηE, hbudget, ζ, hζ, ?_⟩
  intro a A F hProto R₁ r hr f hf H L hL T ρ D cost energy
  obtain ⟨htail, hbands, selectBands⟩ := readHeight F hf r hr hL
  have htailE : energy ≤ ENNReal.ofReal E :=
    htail.trans (ENNReal.ofReal_le_ofReal hηE)
  refine ⟨htail, htailE, hbands, ?_⟩
  intro B hB β μ rows Cost Label Good Classified hclass project select late
  -- The first projection of the height theorem specializes the actual
  -- weighted selector at zero, before any classification is used.
  have chooseBands := selectBands Good Classified hclass
  have both := chooseBands.2 (chooseBands.1 β select)
  have outgoing :
      ∀ s ≥ r, ∃ t ∈ Ioc s (s+1), ∃ (ht : 1 < t) (U : Lp Triples 2 μ),
        ‖U‖^2 ≤ η ∧ ∃ A₀ J g, Label t ht U A₀ J g := by
    intro s hs
    obtain ⟨t, hst, ht, U, hU⟩ := both s hs
    obtain ⟨_, _, hlabel, _, hu⟩ := hU true
    exact ⟨t, hst, ht, U true, hu, project t ht (U true) hlabel⟩
  let βR := fun q : ℝ × KnotHolonomy.Family.KnotComplement.Complement K =>
    if ht : 1 < q.1 then rows q.1 ht R q.2 else 0
  have hβ : β true = βR :=
    outgoing_reference ν (fun t ht => R₁.connection true ⟨t,zero_lt_one.trans ht⟩ ht)
      (B true) R hB
  have comparison :
      ∃ r₀ : ℝ, ∀ s ≥ r₀,
        ∃ t ∈ Ioc s (s+1), ∃ (ht : 1 < t) (U : Lp Triples 2 μ),
          MemLp (rows t ht R) 2 μ ∧
          ‖U‖^2 + (∫ y, ‖βR (t,y)‖^2 ∂μ) < η := by
    obtain ⟨r₀, _, hl⟩ := late η hη
    refine ⟨r₀, ?_⟩
    intro s hs
    obtain ⟨t, hst, ht, U, hmR, hcR⟩ := hl s hs
    refine ⟨t, hst, ht, U, hmR, ?_⟩
    rw [← hβ]
    exact hcR
  have identify := (classify a A F hProto R₁ r hr htailE outgoing
    (Or.inl comparison)).1
  refine ⟨identify, ?_⟩
  -- Apply the universal conclusion to the original common time. The
  -- separate outgoing existential does not fix the incoming witness.
  intro s hs
  obtain ⟨t, hst, ht, U, hU⟩ := both s hs
  obtain ⟨_, _, htrue, _, hu⟩ := hU true
  obtain ⟨A₀, J, g, hlabel⟩ := project t ht (U true) htrue
  obtain ⟨hJ, hg, hcost⟩ :=
    identify t (hs.trans hst.1.le) ht (U true) hu A₀ J g hlabel
  refine ⟨t, hst, ht, U, hU, A₀, J, g, hlabel, hJ, hg, hcost, ?_⟩
  exact read_selected_rows hbudget hu (rows t ht A₀) hcost.1 hcost.2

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
    ∀ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      (∀ e, ActualUncutEndRead S e (c e)) →
      ∃ E₀ : ℝ, 0 < E₀ ∧
      ∀ E : ℝ, 0 < E → E < E₀ →
      ∀ C : Bool → ℝ, 0 < C true →
      ∀ ε : Bool → ℝ, (∀ e, 0 < ε e) →
      ∃ η : ℝ, 0 < η ∧ η ≤ E ∧ (2 * C true)^2 * η ≤ E ∧
      ∃ ζ : ℝ, 0 < ζ ∧
      ∀ (a : ActualCore S) (A : ASDConfiguration.SmoothSU2Connection S.bundle)
        (F : ASDClosedGraph.TwoForm S.bundle),
        sameNativeSmoothPrototype S a A F →
      ∀ (R₁ : EndRestrictionOutput S (CobordismPerturbations.coreConnection S a)),
      ∀ r : ℝ, 2 ≤ r →
      let f := fun q => ‖readOriginalFullCurvature S F q‖^2 / (2 : ℝ)
      Integrable f S.measure →
      let H := {q : P | r ≤ actualCompletedHeight d q.val}
      let L := ∫ q in H, f q ∂S.measure
      L < ζ →
      let T := (fun x : NativeEndCylinder K true => (c true x).val) ''
        {x | r ≤ x.2.val}
      let ρ := fun e (x : ℝ × EndBase K e) => f (c e (endTimeCylinder K e x)).val
      let D := fun e (t : ℝ) => ∫ y, ρ e (t,y) ∂endBaseVolume K ν e
      let cost := fun s : ℝ => ∫ z in Ioc s (s+1), D false z + D true z
      let energy := ∫⁻ q in T, (ENNReal.ofReal ‖readOriginalFullCurvature S F q‖) ^ (2 : ℕ)
        ∂S.measure
      energy ≤ ENNReal.ofReal η ∧ energy ≤ ENNReal.ofReal E ∧
      (∀ s ≥ r, 0 ≤ cost s ∧ cost s ≤ 2 * L ∧ cost s < η) ∧
      ∀ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
        B true = R →
      let β := fun e (q : ℝ × EndBase K e) =>
        if ht : 1 < q.1 then
          formRows ν (R₁.connection e ⟨q.1,zero_lt_one.trans ht⟩ ht) q.2 -
            formRows ν (B e).val q.2
        else 0
      let μ := patchedConeMeasure K (ν : ℝ)
      let rows := fun (t : ℝ) (ht : 1 < t) (A₀ : FlatConnection K) =>
        fun y => formRows ν (R₁.connection true ⟨t,zero_lt_one.trans ht⟩ ht) y -
          formRows ν A₀.val y
      let Cost := fun (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 μ) (A₀ : FlatConnection K) =>
        MemLp (rows t ht A₀) 2 μ ∧
        (∫ y, ‖rows t ht A₀ y‖^2 ∂μ) ≤ (2 * C true)^2 * ‖U‖^2
      let Label := fun (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 μ)
          (A₀ J : FlatConnection K) (g : Gauge K) =>
        Cost t ht U A₀ ∧ (J = R ∨ J = F₀) ∧ act g J.val = A₀.val
      ∀ Good Classified : ∀ e : Bool, ∀ t : ℝ, 1 < t →
        Lp Triples 2 (endBaseVolume K ν e) → Prop,
      (∀ e t ht U, Good e t ht U → ‖U‖ < ε e → Classified e t ht U) →
      (∀ t ht U, Classified true t ht U → ∃ A₀ J g, Label t ht U A₀ J g) →
      (∀ w s : ℝ, 0 ≤ w → 1 ≤ s →
        let Dw := fun e (z : ℝ) =>
          ∫ y, ρ e (z,y) + w * ‖β e (z,y)‖^2 ∂endBaseVolume K ν e
        ∃ t ∈ Ioc s (s+1), ∃ ht : 1 < t, ∀ e, ∃ U, Good e t ht U ∧
          ‖U‖^2 + w * (∫ y, ‖β e (t,y)‖^2 ∂endBaseVolume K ν e) ≤
            ∫ z in Ioc s (s+1), Dw false z + Dw true z) →
      (∀ δ : ℝ, 0 < δ → ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ s ≥ r₀,
        ∃ t ∈ Ioc s (s+1), ∃ (ht : 1 < t) (U : Lp Triples 2 μ),
          MemLp (rows t ht R) 2 μ ∧
          ‖U‖^2 + (∫ y, ‖β true (t,y)‖^2 ∂μ) < δ) →
      (∀ t ≥ r, ∀ (ht : 1 < t) (U : Lp Triples 2 μ),
        ‖U‖^2 ≤ η → ∀ A₀ J g, Label t ht U A₀ J g →
          J = R ∧ act g R.val = A₀.val ∧ Cost t ht U A₀) ∧
      ∀ s ≥ r, ∃ t ∈ Ioc s (s+1), ∃ ht : 1 < t,
        ∃ U : ∀ e, Lp Triples 2 (endBaseVolume K ν e),
          (∀ e, Good e t ht (U e) ∧ ‖U e‖ < ε e ∧ Classified e t ht (U e) ∧
            ‖U e‖^2 ≤ cost s ∧ ‖U e‖^2 ≤ η) ∧
          ∃ (A₀ J : FlatConnection K) (g : Gauge K),
            Label t ht (U true) A₀ J g ∧ J = R ∧ act g R.val = A₀.val ∧
            Cost t ht (U true) A₀ ∧
            ∃ a' : Lp Triples 2 μ,
              (∀ᵐ y ∂μ, a' y = rows t ht A₀ y) ∧ ‖a'‖ ≤ Real.sqrt E := small_height_tails_fix_all_outgoing_classifications_at_once.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSmallHeightTailsFixAllOutgoingClassificationsAtOnce
