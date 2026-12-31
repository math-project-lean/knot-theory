import KnotHolonomy.ProofExecution20261113.OriginalClassifiedChargedEscapeHasSmallCommonTimesInEveryFarBand

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 197000
set_option synthInstance.maxHeartbeats 8200000
set_option synthInstance.maxSize 8800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1660000000
open Set Filter Function MeasureTheory Manifold Bundle TopologicalSpace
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
open KnotHolonomy.ProofExecution20261113.OriginalFullZeroTraceIsSaturatedInItsOrdinaryGaugeCharts
open OriginalOrdinaryCoulombSlicesSupplyTheirFullGaugeRealCharts
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open KnotHolonomy.ProofExecution20261113.OriginalNestedPhysicalRegionsNeedOnlyOneSmallDropPeriod
open KnotHolonomy.ProofExecution20261113.OriginalEscapeNeedsNoExtraSectorOrChargeInput
open KnotHolonomy.ProofExecution20261113.OriginalCompatibleBirthCoversCanStayBelowOnePhysicalBubble
open Set KnotHolonomy
open KnotHolonomy.Dots.Interface
open KnotHolonomy.ProofExecution20261021.SourceAlignedFloerReceivers
open KnotHolonomy KnotHolonomy.Handoff20261011 KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Analysis.TwistedCircleGap
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113.OriginalCompletedCurvaturesExcludeConcentrationOnEveryCompactBody
open KnotHolonomy.ProofExecution20261113.OriginalSharpTraceHasItsUniformActualSelfDualBound
open KnotHolonomy.ProofExecution20261113.OriginalDominatingDivisorsControlBothActualUncutEnds
open KnotHolonomy.ProofExecution20261113.OriginalWorkingDiskEscapeHasOneCommonConeAndPhysicalCutThreshold
open OriginalWorkingDiskEscapeAvoidsConcentrationOnEveryActualCompactBody
open OriginalActualEscapeAtOneAdmissibleOrderAvoidsAllIntegerCoverShifts
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open OriginalWorkingDiskEscapeHasATrueSeparatedPairOrUniformlyTightEnds
open OriginalFinitePhysicalFlatDifferencePreservesEveryMeridionalCondition
open OriginalActualEndCorrectionIsTheTrueFlatCubicOnEachPhysicalSlice
open OriginalSmallSliceComparisonDeterminesItsTrueFlatConnectionAndFullHolonomy
local instance (K : Representative) : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K
open scoped ENat
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Geometry.IntrinsicImmersedDisk
open KnotHolonomy.Geometry.SurfaceGenus
open KnotHolonomy.Family
open KnotHolonomy.ContractRevision20261024.SourceClassicalInvariants
open KnotHolonomy.ProofContracts20261013.GeometryOriginalInvariants
open OriginalWorkingDiskEscapeIsTightOrHasSeparatedTrueMeridionalFlatCubics
open OriginalFullConclusionIsExactlyOneMinimizingSourceDiskBound
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison
open KnotHolonomy.Dots.Development.ReferenceConnection
open OriginalConclusionsOrASeparatedEscapeOnTheLiteralMinimizingSourceDisk
open OriginalGenericBoundaryReferenceExistsOnEveryKnot
open OriginalSourceFlatClassificationUsesTheTwoLiteralNormalForms
open OriginalFiniteFlatDifferencesAreMeridionalAndTheIncomingLimitIsPureGauge
open OriginalTwoEndNoncompactFlatChargeIsNeverSeparatedFromTheActualLattice
open KnotHolonomy.ProofExecution20261021
open KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
open OriginalSixConclusionsOrANoncompactEscapeWithUniformlyTightActualCurvature OriginalEveryEscapingTupleWithTheFullEnergyMarginKeepsTheActualPhysicalAlignment
open OriginalSmallMetricAlignmentAndCoulombRatiosUseTheSamePhysicalSubsequence OriginalSixConclusionsOrAnEscapeWithAllPhysicalLimitsOnEveryCompactCore
open OriginalDominatedBoundaryGradientsHaveAnActualPhysicalPointwiseBound
open OriginalBoundaryHolonomyGradientKeepsItsActualDominatingDivisors
open OriginalSixConclusionsOrTheSameActualEscapeWithSmallCoresAndClassicalCoulombRatios OriginalOneCommonRefinementOfTheActualPhysicalGaugesHasStrongFirstDerivativesOnEveryInnerWindow
open OriginalTheSixConclusionsOrTheActualEscapeWithStrongCoulombDerivativesAcrossTheCommonCover OriginalBothActualPriorChoicesGiveStrongThirdOrderJetsOnTheSamePhysicalCoverOfEveryZeroTrace
open scoped Classical
open OriginalTheSameStrongPhysicalCoverHasActualContinuousGaugesOnEachCompactCore
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open KnotHolonomy.ProofExecution20261021.SourceActualGeometryBindings
open KnotHolonomy.ProofExecution20261021.SourceCanonicalHolonomyReadback
open KnotHolonomy.FullContracts20261013.BoundaryModelRetained
open OriginalASDSelectedSourceUsesItsActualFrames (ActualSourceFrameReads)
open OriginalASDMeasuredAdmissionFromCompactWeakJets (EndFrameMeasurable)
open OriginalIncomingReferenceHasItsActualZeroRealPreferredPeriod
open OriginalPerturbationUncutGradientMeasure
open KnotHolonomy.ProofExecution20261113.OriginalSmoothCoreHasItsActualUncutSpatialDifference
open KnotHolonomy.ProofExecution20261113.OriginalSmallSpatialRowsControlTheirActualFlatRelativeChernIntegral
open OriginalSmoothCoreHasVanishingTwoEndBandIntegrals

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePriorSelectionGivesThePhysicalCoreForEveryActualTraceSequence

universe u

private theorem three_adjoint_colors :
    Module.finrank ℝ ASDAdjoint.AdjointModel = 3 := by
    rw [AdjointModelIdentification.modelIdentification.val.toLinearEquiv.finrank_eq]
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℂ)).finrank_eq]
    simp [Module.finrank_prod, Complex.finrank_real_complex]

/-- The choice of both tables precedes every sequence and every choice of the body weights. -/
theorem one_prior_selection_gives_the_physical_core_for_every_actual_trace_sequence :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    ActualSourceFrameReads S →
    ∃ b₀ : OrthonormalBasis (Fin 3) ℝ ASDAdjoint.AdjointModel,
    ∀ (P₀ : CobordismPerturbations.Data K)
      (VP : ∀ e, SmoothGradientOutput ν (P₀.family e)), P₀.CutoffConditions →
      (∀ e i, ∃ R₀ : ℝ, 0 < R₀ ∧ R₀ < 1 ∧ ∀ z : ℂ, R₀ ≤ ‖z‖ →
        ((P₀.family e).generator i).disk_density.density z = 0) →
    ∀ (initial : ℕ → ℕ → ℝ≥0),
    ∃ (Q : FamilyAt K) (T₀ : Bool → Perturbation →L[ℝ] Perturbation)
      (VQ : ∀ e, SmoothGradientOutput ν (Q e)),
      (∀ e : Bool, let P := P₀.family e
        let R := Q e
        let T := T₀ e
        R.generator = P.generator ∧
        (∀ i, P.weight i ≤ R.weight i) ∧
        ‖T‖ ≤ 1 ∧
        (∀ p i, coefficient P (T p) i = coefficient R p i) ∧
        (∀ p A, seriesValue P (T p) A = seriesValue R p A) ∧
        (∀ p A, (VQ e).gradient p A = (VP e).gradient (T p) A) ∧
        (∀ (i : ℕ) (A : SmoothConnection (ASDGeometry.endKnot (K := K) e)),
          (VQ e).gradient (lp.single 1 i (R.weight i)) A =
            (VP e).gradient (lp.single 1 i (P.weight i)) A) ∧
        (∀ j, ∃ b : ℕ, ∀ i, b ≤ i → (initial i j : ℝ) ≤ R.weight i) ∧
        ∀ (p : Perturbation) (A : SmoothConnection (ASDGeometry.endKnot (K := K) e)),
          ∀ᵐ y ∂patchedConeMeasure (ASDGeometry.endKnot (K := K) e) (ν : ℝ),
            ‖formRows ν ((VQ e).gradient p A) y‖ ≤ 2 * ‖p‖) ∧
    ∀ (Z : ℕ → Atom S) (old : ℕ → ℕ → ℝ≥0),
    ∃ further : ℕ → ℕ → ℝ≥0,
      (∀ a, ∃ b, ∀ i, further i b = old i a) ∧
    ∀ (value D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
      sharpBodyTable S Z value further D Ω →
    ∀ C₄ : Set (Completion.Ambient d), IsCompact C₄ →
      (∀ i, ∀ a ∈ originalWholeLoopImage S (Z i), a.val ∈ C₄) →
    ∀ (fixed transition : Bool → Perturbation)
      (γ : ℝ) (ε C M L B : Bool → ℝ) (b : Coefficients),
    let P : CobordismPerturbations.Data K :=
      ⟨Q, fixed, transition, P₀.cutoff, P₀.bump⟩
    let path := fun e t => P.cutoff e t • P.fixed e + P.bump e t • P.transition e
    smallSelection γ path ε C M L B →
    ∀ (x : ℕ → S.Configuration) (a : ℕ → ℕ → ActualCore S)
      (z : ℕ → ℕ → EquationSpace S) (F W : ℕ → ℕ → ASDClosedGraph.TwoForm S.bundle)
      (H : ℕ → ASDClosedGraph.TwoForm S.bundle) (f : ℕ → PhysicalBodyRead S),
      (∀ j, actualFullZeroTrace S Q VQ path γ ε C M L B Ω b (x j) (a j) (z j) (F j) (W j)) →
      (∀ j, sameNativeWeakCurvature S (x j) (H j)) →
      (∀ j, (fun q => f j q) =ᵐ[S.measure] readOriginalFullCurvature S (H j)) →
      (∀ j, (ν : ℝ) * (‖f j‖ ^ 2 / 2) ≤ (15/16 : ℝ) * (4 * Real.pi^2)) →
      (∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ (n : ℕ) (H' : ASDClosedGraph.TwoForm S.bundle),
        sameNativeWeakCurvature S (x n) H' →
        ∀ᵐ q ∂S.measure, ‖readOriginalFullCurvature S
          (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric H') q‖ ≤ M₀) ∧
      SamePhysicalStrongCoreExtraction S x H b₀ := by
  intro K d ν omega S
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  intro hν hG hNormal hFlat hFrames
  have hνreal : 0 < (ν : ℝ) := by exact_mod_cast hν
  obtain ⟨oldBudget, _, _, hends⟩ :=
    the_same_original_boundary_divisors_control_both_actual_uncut_ends_before_all_traces S hν hG
  obtain ⟨jetsBudget, _, firstOnRefinement⟩ :=
    the_actual_weak_zero_rows_on_the_aligned_cover_have_a_single_refinement_with_strong_first_jets.{u}
      K ν hνreal
  choose bounds hb using fun e : Bool =>
    the_same_weighted_boundary_family_has_its_actual_physical_pointwise_gradient_estimate
      (ASDGeometry.endKnot (K := K) e) ν hνreal
  let budget := fun (e : Bool) (g : IntrinsicGenerator (ASDGeometry.endKnot (K := K) e)) =>
     max (bounds e g) (max (oldBudget e g) (jetsBudget e g))
  let b₀ : OrthonormalBasis (Fin 3) ℝ ASDAdjoint.AdjointModel :=
    (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).reindex (finCongr three_adjoint_colors)
  refine ⟨b₀, ?_⟩
  intro P₀ VP hcut hdisk initial
  obtain ⟨Q, T₀, VQ, second, prior⟩ :=
    one_choice_before_the_zeros_gives_strong_third_order_convergence_on_the_same_actual_physical_cover
      S hG hν hNormal hFlat hFrames P₀.family P₀.cutoff P₀.bump hdisk (by
        intro e
        refine ⟨hcut.cutoff_smooth e, hcut.bump_smooth e, ?_⟩
        intro t ht
        exact ⟨hcut.cutoff_zero e t ht, image_eq_zero_of_notMem_tsupport
          (fun h => (not_lt_of_ge ht) (hcut.bump_support e h).1)⟩)
      budget VP initial
  have dom (e : Bool) (i : ℕ) : budget e ((Q e).generator i) ≤ (Q e).weight i :=
    ((second e).2.1 i).2
  refine ⟨Q, T₀, VQ, ?_, ?_⟩
  · intro e P R T
    obtain ⟨gen, weights, hT, coeff, series, grad, atom, columns⟩ := second e
    refine ⟨gen, fun i => (weights i).1, hT, coeff, series, grad, atom, columns, ?_⟩
    intro p A
    have hdom : ∀ i, bounds e ((Q e).generator i) ≤ (Q e).weight i :=
      fun i => (le_max_left _ _).trans (dom e i)
    exact ((hb e).2.1 (Q e) hdom (VQ e) p A).2
  intro Z old
  obtain ⟨R₀, localBody⟩ :=
    the_same_sharp_body_trace_keeps_its_actual_self_dual_bound_for_all_weak_curvatures
      S hν hG hNormal hFlat hFrames Z
  obtain ⟨R₁, firstInner⟩ := firstOnRefinement S hG hNormal hFlat hFrames b₀ Z
  let reserved : ℕ → ℕ → ℝ≥0 := fun i j => Nat.casesOn j (max (R₀ i) (R₁ i)) (old i)
  obtain ⟨further, keep, third⟩ := prior (Z 0).frameChart Z reserved
  refine ⟨further, fun a => keep (a+1), ?_⟩
  intro value D Ω htable C₄ hC₄ himage fixed transition γ ε C M L B b P path hsel
    x a z F W H f htrace hweak hf hmass
  obtain ⟨j, hcol⟩ := keep 0
  have hslot (i) : max (R₀ i) (R₁ i) ≤ further i j := (hcol i).ge
  have hslot₀ : ∃ l, ∀ i, R₀ i ≤ further i l :=
    ⟨j, fun i => (le_max_left _ _).trans (hslot i)⟩
  have hslot₁ : ∃ l, ∀ i, R₁ i ≤ further i l :=
    ⟨j, fun i => (le_max_right _ _).trans (hslot i)⟩
  have hcut' : P.CutoffConditions :=
    ⟨hcut.cutoff_smooth, hcut.bump_smooth, hcut.cutoff_zero, hcut.cutoff_one,
      hcut.cutoff_bounds, hcut.bump_support, hcut.bump_nonzero⟩
  have hw₀ : ∀ e i, oldBudget e ((Q e).generator i) ≤ (Q e).weight i :=
    fun e i => (le_max_left _ _).trans ((le_max_right _ _).trans (dom e i))
  have hw₁ : ∀ e i, jetsBudget e ((Q e).generator i) ≤ (Q e).weight i :=
    fun e i => (le_max_right _ _).trans ((le_max_right _ _).trans (dom e i))
  obtain ⟨C₀, hC₀, hproj⟩ := localBody value further D Ω htable hslot₀
  obtain ⟨E, hE, hgrad, _⟩ := hends P hcut' hw₀ VQ
  let M' := C₀ * ‖b‖ + 2 * Real.pi^2 * E
  have hM' : 0 ≤ M' := add_nonneg (mul_nonneg hC₀ (norm_nonneg _))
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hE)
  have hall (n : ℕ) (H' : ASDClosedGraph.TwoForm S.bundle)
      (hH : sameNativeWeakCurvature S (x n) H') :
      ∀ᵐ q ∂S.measure, ‖readOriginalFullCurvature S
        (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric H') q‖ ≤ M' :=
    hproj P.family VQ path γ ε C M L B hsel E hE hgrad b (x n)
      (a n) (z n) (F n) (W n) (htrace n) H' hH
  refine ⟨⟨M', hM', hall⟩, ?_⟩
  have ratios :=
    the_actual_weak_curvature_escape_has_small_inverse_cores_and_their_classically_converging_coulomb_ratios
      S x H hνreal f hweak hf hmass ⟨M', hM', hall⟩
  have jets := firstInner value further D Ω htable hslot₁
    Q VQ path γ ε C M L B b x a z F W H htrace hweak
    ⟨M', hM', fun n => hall n (H n) (hweak n)⟩ hw₁ ratios
  exact one_original_extraction_controls_the_true_acted_connection_through_third_order_at_every_compact_core
    S x H b₀ (third value D Ω htable C₄ hC₄ himage fixed transition γ ε C M L B b
      x H a z F W b₀ htrace hweak jets)

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    ActualSourceFrameReads S →
    ∃ b₀ : OrthonormalBasis (Fin 3) ℝ ASDAdjoint.AdjointModel,
    ∀ (P₀ : CobordismPerturbations.Data K)
      (VP : ∀ e, SmoothGradientOutput ν (P₀.family e)), P₀.CutoffConditions →
      (∀ e i, ∃ R₀ : ℝ, 0 < R₀ ∧ R₀ < 1 ∧ ∀ z : ℂ, R₀ ≤ ‖z‖ →
        ((P₀.family e).generator i).disk_density.density z = 0) →
    ∀ (initial : ℕ → ℕ → ℝ≥0),
    ∃ (Q : FamilyAt K) (T₀ : Bool → Perturbation →L[ℝ] Perturbation)
      (VQ : ∀ e, SmoothGradientOutput ν (Q e)),
      (∀ e : Bool, let P := P₀.family e
        let R := Q e
        let T := T₀ e
        R.generator = P.generator ∧
        (∀ i, P.weight i ≤ R.weight i) ∧
        ‖T‖ ≤ 1 ∧
        (∀ p i, coefficient P (T p) i = coefficient R p i) ∧
        (∀ p A, seriesValue P (T p) A = seriesValue R p A) ∧
        (∀ p A, (VQ e).gradient p A = (VP e).gradient (T p) A) ∧
        (∀ (i : ℕ) (A : SmoothConnection (ASDGeometry.endKnot (K := K) e)),
          (VQ e).gradient (lp.single 1 i (R.weight i)) A =
            (VP e).gradient (lp.single 1 i (P.weight i)) A) ∧
        (∀ j, ∃ b : ℕ, ∀ i, b ≤ i → (initial i j : ℝ) ≤ R.weight i) ∧
        ∀ (p : Perturbation) (A : SmoothConnection (ASDGeometry.endKnot (K := K) e)),
          ∀ᵐ y ∂patchedConeMeasure (ASDGeometry.endKnot (K := K) e) (ν : ℝ),
            ‖formRows ν ((VQ e).gradient p A) y‖ ≤ 2 * ‖p‖) ∧
    ∀ (Z : ℕ → Atom S) (old : ℕ → ℕ → ℝ≥0),
    ∃ further : ℕ → ℕ → ℝ≥0,
      (∀ a, ∃ b, ∀ i, further i b = old i a) ∧
    ∀ (value D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
      sharpBodyTable S Z value further D Ω →
    ∀ C₄ : Set (Completion.Ambient d), IsCompact C₄ →
      (∀ i, ∀ a ∈ originalWholeLoopImage S (Z i), a.val ∈ C₄) →
    ∀ (fixed transition : Bool → Perturbation)
      (γ : ℝ) (ε C M L B : Bool → ℝ) (b : Coefficients),
    let P : CobordismPerturbations.Data K :=
      ⟨Q, fixed, transition, P₀.cutoff, P₀.bump⟩
    let path := fun e t => P.cutoff e t • P.fixed e + P.bump e t • P.transition e
    smallSelection γ path ε C M L B →
    ∀ (x : ℕ → S.Configuration) (a : ℕ → ℕ → ActualCore S)
      (z : ℕ → ℕ → EquationSpace S) (F W : ℕ → ℕ → ASDClosedGraph.TwoForm S.bundle)
      (H : ℕ → ASDClosedGraph.TwoForm S.bundle) (f : ℕ → PhysicalBodyRead S),
      (∀ j, actualFullZeroTrace S Q VQ path γ ε C M L B Ω b (x j) (a j) (z j) (F j) (W j)) →
      (∀ j, sameNativeWeakCurvature S (x j) (H j)) →
      (∀ j, (fun q => f j q) =ᵐ[S.measure] readOriginalFullCurvature S (H j)) →
      (∀ j, (ν : ℝ) * (‖f j‖ ^ 2 / 2) ≤ (15/16 : ℝ) * (4 * Real.pi^2)) →
      (∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ (n : ℕ) (H' : ASDClosedGraph.TwoForm S.bundle),
        sameNativeWeakCurvature S (x n) H' →
        ∀ᵐ q ∂S.measure, ‖readOriginalFullCurvature S
          (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric H') q‖ ≤ M₀) ∧
      SamePhysicalStrongCoreExtraction S x H b₀ := one_prior_selection_gives_the_physical_core_for_every_actual_trace_sequence.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOnePriorSelectionGivesThePhysicalCoreForEveryActualTraceSequence
