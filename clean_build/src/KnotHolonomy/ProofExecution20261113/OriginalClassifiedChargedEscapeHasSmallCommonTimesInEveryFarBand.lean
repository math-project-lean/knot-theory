import KnotHolonomy.ProofExecution20261113.OriginalContinuousCoreLiftsKeepTheSameClassifiedChargedAdmissibleSetup
import KnotHolonomy.ProofExecution20261113.OriginalSmoothCoreHasItsActualUncutSpatialDifference
import KnotHolonomy.ProofExecution20261113.OriginalSmallSpatialRowsControlTheirActualFlatRelativeChernIntegral
import KnotHolonomy.ProofExecution20261113.OriginalSmallSliceComparisonDeterminesItsTrueFlatConnectionAndFullHolonomy
import KnotHolonomy.ProofExecution20261113.OriginalPerturbationGradientsConvergeOnTheirActualTwoEnds
import Mathlib.MeasureTheory.Integral.Average
import KnotHolonomy.ProofExecution20261113.OriginalSmoothCoreHasVanishingTwoEndBandIntegrals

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

namespace KnotHolonomy.ProofExecution20261113.OriginalClassifiedChargedEscapeHasSmallCommonTimesInEveryFarBand

universe u

/-- One time works for both ends and any further a.e. constraints. There is
no loss of a multiplicative constant even on bands of exactly zero energy. -/
private theorem both_ends_share_unit_band_time
    (r : ℝ) (hr : 1 ≤ r) (D : Bool → ℝ → ℝ) (P : Bool → ℝ → Prop)
    (hi : ∀ e, IntegrableOn (D e) (Ioi 1) volume)
    (hp : ∀ e, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi 1)), P e t) :
    ∃ t ∈ Ioc r (r+1), (∀ e, P e t) ∧
      D false t + D true t ≤ ∫ s in Ioc r (r+1), D false s + D true s := by
  let μ := (volume : Measure ℝ).restrict (Ioc r (r+1))
  have sub : Ioc r (r+1) ⊆ Ioi (1 : ℝ) := fun _ ht => hr.trans_lt ht.1
  let _ : IsProbabilityMeasure μ := by
    constructor
    simp [μ, Real.volume_Ioc]
  have ha : ∀ᵐ t ∂μ, t ∈ Ioc r (r+1) ∧ ∀ e, P e t := by
    refine (ae_restrict_mem measurableSet_Ioc).and ?_
    exact ae_all_iff.mpr fun e => ae_restrict_of_ae_restrict_of_subset sub (hp e)
  have hD : Integrable (fun t => D false t + D true t) μ :=
    ((hi false).mono_set sub).add ((hi true).mono_set sub)
  obtain ⟨t, ht, hd⟩ := exists_notMem_null_le_integral hD (ae_iff.mp ha)
  exact ⟨t, (not_not.mp ht).1, (not_not.mp ht).2, hd⟩

/-- For ordinary bands take w = 0, and for the far anchor w = 1.
R retains all slice witnesses and the classification implication for this U. -/
private theorem common_band_time_with_baseline
    {Y : Bool → Type*} [∀ e, MeasurableSpace (Y e)] (μ : ∀ e, Measure (Y e))
    [∀ e, SFinite (μ e)] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : ∀ e, ℝ × Y e → ℝ) (β : ∀ e, ℝ × Y e → E)
    (R : ∀ e, ℝ → Lp E 2 (μ e) → Prop) (w : ℝ) (hw : 0 ≤ w)
    (r : ℝ) (hr : 1 ≤ r)
    (hf : ∀ e, Integrable (f e) (((volume : Measure ℝ).restrict (Ioi 1)).prod (μ e)))
    (hb : ∀ e, MemLp (β e) 2 (((volume : Measure ℝ).restrict (Ioi 1)).prod (μ e)))
    (hp : ∀ e, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi 1)), 1 < t →
      ∃ U : Lp E 2 (μ e), R e t U ∧ ∀ᵐ y ∂μ e, ‖U y‖^2 ≤ f e (t,y)) :
    let D := fun e (s : ℝ) => ∫ y, f e (s,y) + w * ‖β e (s,y)‖^2 ∂μ e
    ∃ t ∈ Ioc r (r+1), ∀ e, ∃ U : Lp E 2 (μ e), R e t U ∧
      ‖U‖^2 + w * (∫ y, ‖β e (t,y)‖^2 ∂μ e) ≤
        ∫ s in Ioc r (r+1), D false s + D true s := by
  intro D
  let τ := (volume : Measure ℝ).restrict (Ioi 1)
  have hi (e : Bool) : Integrable (fun z => ‖β e z‖^2) (τ.prod (μ e)) :=
    (memLp_two_iff_integrable_sq_norm (hb e).aestronglyMeasurable).mp (hb e)
  have hd (e : Bool) : IntegrableOn (D e) (Ioi 1) volume :=
    ((hf e).add ((hi e).const_mul w)).integral_prod_left
  let P := fun e t => ∃ U : Lp E 2 (μ e), R e t U ∧
    ‖U‖^2 + w * (∫ y, ‖β e (t,y)‖^2 ∂μ e) ≤ D e t
  have hP (e : Bool) : ∀ᵐ t ∂τ, P e t := by
    filter_upwards [hp e, ae_restrict_mem measurableSet_Ioi, (hf e).prod_right_ae,
      (hi e).prod_right_ae] with t ht ht' hft hbt
    obtain ⟨U,hu,hbound⟩ := ht ht'
    refine ⟨U,hu,?_⟩
    unfold D
    rw [integral_add hft (hbt.const_mul w),integral_const_mul]
    apply add_le_add_left
    have hU : (∫ y, ‖U y‖^2 ∂μ e) = ‖U‖^2 := by
      rw [← real_inner_self_eq_norm_sq U,L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun y => (real_inner_self_eq_norm_sq _).symm)
    rw [← hU]
    exact integral_mono_ae ((memLp_two_iff_integrable_sq_norm
      (Lp.memLp U).aestronglyMeasurable).mp (Lp.memLp U)) hft hbound
  obtain ⟨t,ht,hpt,hle⟩ := both_ends_share_unit_band_time r hr D P hd hP
  have hnon (e : Bool) : 0 ≤ D e t := by
    obtain ⟨U,_,hU⟩ := hpt e
    exact (add_nonneg (sq_nonneg _) (mul_nonneg hw
      (integral_nonneg fun _ => sq_nonneg _))).trans hU
  refine ⟨t,ht,fun e => ?_⟩
  obtain ⟨U,hu,hU⟩ := hpt e
  refine ⟨U,hu,hU.trans (le_trans ?_ hle)⟩
  cases e
  · exact le_add_of_nonneg_right (hnon true)
  · exact le_add_of_nonneg_left (hnon false)

theorem sixConclusionsOrClassifiedSmallBandTimesWithChargedAdmission :
  ∀ (m : ℕ) (hm : 2 ≤ m),
    (classicalSeifertGenus.{u} (OrientedDoubleTwistEmbedding.actualKnot m) = (1 : ℕ∞) ∧
    classicalSliceGenus.{u} (OrientedDoubleTwistEmbedding.actualKnot m) = (1 : ℕ∞) ∧
    Nat.ceil ((m : ℝ) / 87) ≤ properPositiveClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ∧
    properPositiveClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ≤ properClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ∧
    properClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ≤ geometricUnknottingNumber (OrientedDoubleTwistEmbedding.actualKnot m) ∧
    geometricUnknottingNumber (OrientedDoubleTwistEmbedding.actualKnot m) ≤ m) ∨
    ∃ D : ImmersedDisk (OrientedDoubleTwistEmbedding.actualRepresentative m),
      positiveDoublePointCount D = properPositiveClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ∧
      (positiveDoublePointCount D : ℝ) < (m : ℝ) / 87 ∧
    ∃ a : ParameterInterval m, ∃ ha : a ∈ spectralParameters m,
      let x : SourceSpectralPoint := ⟨m, hm, a, ha⟩
      let freq : ℝ := a
      freq = 2 / (21 * (m : ℝ)) ∧ 0 < freq ∧
      8 * ((m : ℝ) / 87) * freq^2 < x.phaseAction ∧ x.phaseAction < 3 * freq / 4 ∧
      ∃ (d₀ : ℕ) (ρ : ℝ), (d₀ = 4 ∨ d₀ = 5) ∧ 0 < ρ ∧ ρ < 1 ∧
      let ν := 21 * m * d₀
      0 < (ν : ℝ) ∧ (ν : ℝ) * freq = ((2 * d₀ : ℕ) : ℝ) ∧
      max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
        (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (ν : ℝ) ∧
      let disk : x.WorkingDisk := ⟨OrientedDoubleTwistEmbedding.actualRepresentative m, rfl, D⟩
      let p := SourceSpectralPoint.workingPositiveCount disk
      let K := OrientedDoubleTwistEmbedding.actualRepresentative m
      ∃ (B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e)) (F₀ : FlatConnection K),
      let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
      (((B true).val.val = (referenceB m hm freq).form ∧
      ASDReference.BoundaryNormalForm ν (2*d₀) bd ∧
      (∀ (e : Bool) (y : Complement (ASDGeometry.endKnot (K := K) e))
          (v : TangentSpace (𝓡 3) y), ∃ c : ℝ, (bd e).val y v = c • BoundaryModel.generator) ∧
      (∀ a : ℝ, incomingPreferredRadius a < collarExtensionInnerRadius unknotRepresentative →
        incomingPreferredRealPeriod (bd false).val a = 0) ∧
      (∀ e : Bool, ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (r : ℝ),
        ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧
        0 < r ∧ r ≤ innerRadius (ASDGeometry.endKnot (K := K) e) ∧
        NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (bd e).val freq β r) ∧
      (let βR : CircleForm := sourceBeta m hm freq (targetReferenceBeta m hm freq)
       let rR := min (SourceOriginalCollarGaugeNormalization.r0 m hm) (innerRadius K)
       BetaSmooth βR ∧ 0 < rR ∧ rR ≤ innerRadius K ∧
       NativeCollarNormalForm K (bd true).val freq βR rR) ∧
      (F₀.val.val = (residueB m hm (oldResidue m a)).form ∧
        BoundaryModel.NormalForm K ν (2*d₀) F₀.val ∧
        (∃ (β : CircleForm) (r : ℝ), BetaSmooth β ∧ 0 < r ∧ r ≤ innerRadius K ∧
          NativeCollarNormalForm K F₀.val.val freq β r) ∧
        (∀ A : FlatConnection unknotRepresentative,
          MemLp (fun p => formRows ν A.val p - formRows ν (B false).val p) 2 (patchedConeMeasure unknotRepresentative (ν : ℝ)) →
          ∃ g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge unknotRepresentative, KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g (B false).val = A.val) ∧
        (∀ A : FlatConnection K,
          MemLp (fun p => formRows ν A.val p - formRows ν (B true).val p) 2 (patchedConeMeasure K (ν : ℝ)) →
          ∃ (J : FlatConnection K) (g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge K),
            (J = B true ∨ J = F₀) ∧ KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g J.val = A.val)
      )) ∧
      (∀ (C : ∀ e : Bool, SmoothConnection (ASDGeometry.endKnot (K := K) e)) (Γ : Bool → ℝ),
        (∀ e : Bool,
          let k := ASDGeometry.endKnot (K := K) e
          let μ := endBaseVolume K ν e
          let β := fun y => formRows ν (C e) y - formRows ν (bd e) y
          let Q := quadraticRows ν (C e) (bd e)
          MemLp β 2 μ ∧ MemLp Q 2 μ ∧
          Γ e = -(1/3 : ℝ) * (∫ y, inner ℝ (β y) (Q y) ∂μ) ∧
          ∃ A : FlatConnection k, A.val = C e) →
          ∃ σ z : ℤ, |σ| ≤ 1 ∧ Γ true - Γ false = 2 * Real.pi ^ 2 *
              ((σ : ℝ) * (KnotHolonomy.concretePhaseModel m hm).action freq +
                2 * (z : ℝ) / (ν : ℝ)))) ∧
      (∀ S : ASDSetup.Raw.{u} disk.disk ν freq, S.boundary = bd → S.BoundaryIsFlat) ∧
      (∃ R : ASDSetup.Raw.{u} disk.disk ν freq,
       ∃ (β : Bool → ((s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)) (r : Bool → ℝ),
        R.GeometryConditions ∧
        ASDNormalConventions.PositiveNormalConvention R ∧
        ActualFlatNormalConvention R ∧
        ASDCharacteristicNumbers.ReductionEndCondition R.bundle R.normalReduction ∧
        EndpointIndexContracts.AbelianBoundary R ∧ R.BoundaryIsFlat ∧
        ActualSourceFrameReads R ∧ EndFrameMeasurable R ∧ Measured R ∧
        ActualFlatReferenceInputs R ∧
        R.OriginalAdmissionOutput ∧ R.GaugeComparisonOutput ∧
        IsOpenMap (fun a : R.Solution => (Quot.mk _ a : R.ModuliCoequalizer)) ∧
        ASDClosedGraph.WellPosedExtensionGoal R.bundle R.adjoint R.atlas R.metricData.metric
          R.measure R.reference R.nativeAdjoint R.order (fun _ => 1) ∧
        ASDClosedGraph.OriginalPDEAgreementGoal R.bundle R.adjoint R.atlas R.metricData.metric
          R.measure R.reference R.nativeAdjoint R.order (fun _ => 1) ∧
        R.boundary = bd ∧
        ASDReference.BoundaryNormalForm ν (2*d₀) R.boundary ∧
        (∀ e, NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e)
          (R.boundary e).val freq (β e) (r e)) ∧
        ASDReference.ReferenceExistenceGoal R.bundle R.metricData freq R.boundary ∧
        ASDReference.JointReferenceExistenceGoal R.bundle ν freq R.boundary ∧
        ASDConfiguration.KappaIntegrable R.bundle R.metricData.metric R.measure R.reference ∧
        ASDConfiguration.kappa R.bundle R.metricData.metric R.measure R.reference =
          4 * (p : ℝ) * freq ^ 2 ∧
        (ν : ℝ) ^ 2 * ASDConfiguration.kappa R.bundle R.metricData.metric R.measure R.reference =
          4 * (p : ℝ) * ((2 * d₀ : ℕ) : ℝ) ^ 2 ∧
        R.order = 4 ∧ R.weight = (fun _ => 1) ∧ R.delta = (fun _ => 0) ∧
        (∃ F : ASDClosedGraph.TwoForm R.bundle,
          ASDClosedGraph.CurvatureRepresents R.bundle R.reference.val.val F ∧
          let P := ASDGeometry.Complement R.completion
          letI : MeasurableSpace P := borel P
          let c : P → ℝ := ASDClosedGraph.curvatureKappaDensity R.bundle R.metricData.metric F
          (∫ q, c q ∂R.measure) = 4 * (p : ℝ) * freq ^ 2 ∧
          (ν : ℝ) ^ 2 * (∫ q, c q ∂R.measure) =
            4 * (p : ℝ) * ((2 * d₀ : ℕ) : ℝ) ^ 2) ∧
        ∀ order : ℕ, 4 ≤ order →
        ∀ (weight : ASDGeometry.Complement R.completion → ℝ) (delta : Bool → ℝ),
        let U : ASDSetup.Raw.{u} disk.disk ν freq := { R with order := order }
        let T := EndpointIndexContracts.withWeight U delta weight
        U.GeometryConditions ∧
        ASDNormalConventions.PositiveNormalConvention U ∧
        ActualFlatNormalConvention U ∧
        ASDCharacteristicNumbers.ReductionEndCondition U.bundle U.normalReduction ∧
        EndpointIndexContracts.AbelianBoundary U ∧ U.BoundaryIsFlat ∧
        ActualSourceFrameReads U ∧ EndFrameMeasurable U ∧ Measured U ∧
        ActualFlatReferenceInputs U ∧
        U.OriginalAdmissionOutput ∧ U.GaugeComparisonOutput ∧
        IsOpenMap (fun a : U.Solution => (Quot.mk _ a : U.ModuliCoequalizer)) ∧
        T.GeometryConditions ∧
        ASDNormalConventions.PositiveNormalConvention T ∧
        ActualFlatNormalConvention T ∧
        ASDCharacteristicNumbers.ReductionEndCondition T.bundle T.normalReduction ∧
        EndpointIndexContracts.AbelianBoundary T ∧ T.BoundaryIsFlat ∧
        ActualSourceFrameReads T ∧ EndFrameMeasurable T ∧ Measured T ∧
        ActualFlatReferenceInputs T ∧
        T.OriginalAdmissionOutput ∧ T.GaugeComparisonOutput ∧
        IsOpenMap (fun a : T.Solution => (Quot.mk _ a : T.ModuliCoequalizer)) ∧
        ASDClosedGraph.WellPosedExtensionGoal T.bundle T.adjoint T.atlas T.metricData.metric
          T.measure T.reference T.nativeAdjoint T.order (fun _ => 1) ∧
        ASDClosedGraph.OriginalPDEAgreementGoal T.bundle T.adjoint T.atlas T.metricData.metric
          T.measure T.reference T.nativeAdjoint T.order (fun _ => 1) ∧
        T.SobolevAdmissionOutput 1 (order - 1) (fun _ => 1) ∧
        T.SobolevAdmissionOutput 2 (order - 2) (fun _ => 1) ∧
        T.SobolevAdmissionOutput 1 order weight ∧
        T.SobolevAdmissionOutput 0 (order - 1) weight ∧
        T.SobolevAdmissionOutput 2 (order - 1) weight ∧
        ASDWeightedGauge.OriginalWeakDomainAgreementGoal T.bundle T.endGeometry
          T.atlas T.metricData.metric T.measure T.reference.val.val T.nativeEnd order ∧
        ASDWeightedGauge.GaugeJetFaithfulGoal T.bundle T.endGeometry
          T.atlas T.metricData.metric T.measure T.reference.val.val T.nativeEnd order ∧
        ASDWeightedGauge.GroupAdmissionGoal T.bundle T.endGeometry
          T.atlas T.metricData.metric T.measure T.reference.val.val T.nativeEnd order ∧
        ASDWeightedGauge.OriginalActionGoal T.bundle T.endGeometry T.atlas
          T.metricData.metric T.measure order T.adjoint T.reference T.nativeAdjoint T.nativeEnd ∧
        ASDWeightedGauge.OrbitEquivalenceGoal T.bundle T.endGeometry T.atlas
          T.metricData.metric T.measure order T.adjoint T.reference T.nativeAdjoint T.nativeEnd
            (fun _ => 1) ∧
        ASDWeightedGauge.ASDInvariantGoal T.bundle T.endGeometry T.atlas
          T.metricData.metric T.measure order T.adjoint T.reference T.nativeAdjoint T.nativeEnd
            (fun _ => 1) ∧
        T.order = order ∧ T.weight = weight ∧ T.delta = delta ∧
        T.boundary = bd ∧ T.measure = R.measure ∧
        ASDReference.BoundaryNormalForm ν (2*d₀) T.boundary ∧
        (∀ e, NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e)
          (T.boundary e).val freq (β e) (r e)) ∧
        ASDReference.ReferenceExistenceGoal T.bundle T.metricData freq T.boundary ∧
        ASDReference.JointReferenceExistenceGoal T.bundle ν freq T.boundary ∧
        ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric T.measure T.reference ∧
        ASDConfiguration.kappa T.bundle T.metricData.metric T.measure T.reference =
          4 * (p : ℝ) * freq ^ 2 ∧
        (ν : ℝ) ^ 2 * ASDConfiguration.kappa T.bundle T.metricData.metric T.measure T.reference =
          4 * (p : ℝ) * ((2 * d₀ : ℕ) : ℝ) ^ 2 ∧
        T.Configuration = U.Configuration ∧ T.Solution = U.Solution ∧
        (∀ a b : U.Configuration, T.Equivalent a b ↔ U.Equivalent a b) ∧
        (∀ a : U.Configuration, T.Reducible a ↔ U.Reducible a) ∧
        (∀ m : ℕ,
          ASDLinearization.SourceSet T.bundle T.adjoint T.atlas T.metricData.metric
            T.measure T.reference T.nativeAdjoint m =
            ASDLinearization.SourceSet U.bundle U.adjoint U.atlas U.metricData.metric
              U.measure U.reference U.nativeAdjoint m ∧
          ASDLinearization.TargetSet T.bundle T.adjoint T.atlas T.metricData.metric
            T.measure T.reference T.nativeAdjoint m =
            ASDLinearization.TargetSet U.bundle U.adjoint U.atlas U.metricData.metric
              U.measure U.reference U.nativeAdjoint m) ∧
        (∀ Z : EndpointIndexContracts.TopologyData disk.disk,
          (∀ (a : U.Configuration) (k l : ℝ),
            Z.PhysicalNumbersRelation T a k l ↔ Z.PhysicalNumbersRelation U a k l) ∧
          (∀ k l : ℝ, Z.bulk T k l = Z.bulk U k l) ∧
          ((∀ a : T.Solution, ∃ k l : ℝ, Z.PhysicalNumbersRelation T a.val k l) ↔
            (∀ a : U.Solution, ∃ k l : ℝ, Z.PhysicalNumbersRelation U a.val k l)) ∧
          ((∀ (a : T.Configuration) (k₁ l₁ k₂ l₂ : ℝ),
              Z.PhysicalNumbersRelation T a k₁ l₁ → Z.PhysicalNumbersRelation T a k₂ l₂ →
              k₁ = k₂ ∧ l₁ = l₂) ↔
            (∀ (a : U.Configuration) (k₁ l₁ k₂ l₂ : ℝ),
              Z.PhysicalNumbersRelation U a k₁ l₁ → Z.PhysicalNumbersRelation U a k₂ l₂ →
              k₁ = k₂ ∧ l₁ = l₂)) ∧
          (∀ (a : U.Configuration) (j : ℤ),
            (∀ i : ℤ, U.IndexRelation a i ↔ T.IndexRelation a (i + j)) →
            ∀ r : ℝ, Z.DefectRelation U a r ↔ Z.DefectRelation T a (r + (j : ℝ))) ∧
          ∀ (a : U.Configuration) (r : ℝ),
            Z.DefectRelation T a r ↔
              ∃ (i : ℤ) (k l : ℝ), T.IndexRelation a i ∧
                Z.PhysicalNumbersRelation U a k l ∧ r = (i : ℝ) - Z.bulk U k l) ∧
        ∀ μ : ASDGeometry.VolumeMeasure T.completion,
        ASDGeometry.MetricVolumeCondition T.completion T.metricData.metric μ →
        μ = T.measure ∧
        ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric μ T.reference ∧
        ASDConfiguration.kappa T.bundle T.metricData.metric μ T.reference =
          4 * (p : ℝ) * freq ^ 2 ∧
        (ν : ℝ) ^ 2 * ASDConfiguration.kappa T.bundle T.metricData.metric μ T.reference =
          4 * (p : ℝ) * ((2 * d₀ : ℕ) : ℝ) ^ 2 ∧
        let P := ASDGeometry.Complement T.completion
        letI : MeasurableSpace P := borel P
        let f : P → ℝ := ASDConfiguration.kappaDensity T.bundle T.metricData.metric T.reference
        Integrable f μ ∧
        (∫ q, f q ∂μ) = 4 * (p : ℝ) * freq ^ 2 ∧
        (ν : ℝ) ^ 2 * (∫ q, f q ∂μ) = 4 * (p : ℝ) * ((2 * d₀ : ℕ) : ℝ) ^ 2 ∧
        ∀ s : Set P, MeasurableSet s →
          ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric (μ.restrict s) T.reference ∧
          ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric (μ.restrict sᶜ) T.reference ∧
          ASDConfiguration.kappa T.bundle T.metricData.metric (μ.restrict s) T.reference +
            ASDConfiguration.kappa T.bundle T.metricData.metric (μ.restrict sᶜ) T.reference =
              4 * (p : ℝ) * freq ^ 2 ∧
          (ν : ℝ) ^ 2 * ((∫ q in s, f q ∂μ) + ∫ q in sᶜ, f q ∂μ) =
            4 * (p : ℝ) * ((2 * d₀ : ℕ) : ℝ) ^ 2) ∧
      ∀ S : ASDSetup.Raw.{u} disk.disk ν freq,
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    S.boundary = bd → S.GeometryConditions → Measured S → ActualFlatNormalConvention S →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference = 4 * (p : ℝ) * freq^2 →
    ∃ b₀ : OrthonormalBasis (Fin 3) ℝ ASDAdjoint.AdjointModel,
    ∀ (P₀ : CobordismPerturbations.Data disk.representative)
      (VP : ∀ e, SmoothGradientOutput ν (P₀.family e)), P₀.CutoffConditions →
      (∀ e i, ∃ R₀ : ℝ, 0 < R₀ ∧ R₀ < 1 ∧ ∀ z : ℂ, R₀ ≤ ‖z‖ →
        ((P₀.family e).generator i).disk_density.density z = 0) →
    ∀ (initial : ℕ → ℕ → ℝ≥0),
    ∃ (Q : FamilyAt disk.representative) (T₀ : Bool → Perturbation →L[ℝ] Perturbation)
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
        (∀ (i : ℕ) (A : SmoothConnection (ASDGeometry.endKnot (K := disk.representative) e)),
          (VQ e).gradient (lp.single 1 i (R.weight i)) A =
            (VP e).gradient (lp.single 1 i (P.weight i)) A) ∧
        (∀ j, ∃ b : ℕ, ∀ i, b ≤ i → (initial i j : ℝ) ≤ R.weight i) ∧
        ∀ (p : Perturbation) (A : SmoothConnection (ASDGeometry.endKnot (K := disk.representative) e)),
          ∀ᵐ y ∂patchedConeMeasure (ASDGeometry.endKnot (K := disk.representative) e) (ν : ℝ),
            ‖formRows ν ((VQ e).gradient p A) y‖ ≤ 2 * ‖p‖) ∧
    ∀ (Z : ℕ → Atom S) (old : ℕ → ℕ → ℝ≥0),
    ∃ further : ℕ → ℕ → ℝ≥0,
      (∀ a, ∃ b, ∀ i, further i b = old i a) ∧
    ∀ (value : ℕ → ℝ≥0) (C₄ : Set (Completion.Ambient disk.disk)), IsCompact C₄ →
      (∀ i, ∀ a ∈ originalWholeLoopImage S (Z i), a.val ∈ C₄) →
      (∀ i q, q ∈ tsupport (Z i).ζ → ¬ ActiveEnd S q) →
      ∃ (D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
        sharpBodyTable S Z value further D Ω ∧
        ∀ (fixed transition : Bool → Perturbation)
          (γ : ℝ) (ε C M L B₁ : Bool → ℝ) (b : Coefficients),
        let P : CobordismPerturbations.Data disk.representative :=
          ⟨Q, fixed, transition, P₀.cutoff, P₀.bump⟩
        let V := VQ
        let path := fun e t => P.cutoff e t • P.fixed e + P.bump e t • P.transition e
        let X : Set S.Configuration := {x | ∃ (a : ℕ → ActualCore S) (z : ℕ → EquationSpace S)
          (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
          actualFullZeroTrace S P.family V path γ ε C M L B₁ Ω b x a z F W}
        let R := fun a c : ↥X => S.Equivalent a.val c.val
        let q : ↥X → Quot R := Quot.mk R
        0 ≤ γ → |γ| ≤ ρ → ‖b‖ ≤ ρ → |γ| ≤ 1/8 → (ν : ℝ) * ‖b‖^2 ≤ 1 → smallSelection γ path ε C M L B₁ →
        ∀ (base : ↥X),
        (∀ m : {m : Quot R // m ≠ q base},
          ∃ w : ↥X, q w = m.val ∧ OriginalRegularInput S X w) →
        ∀ r : OpenPartialHomeomorph (Quot R) NNReal,
        q base ∈ r.source → r (q base) = 0 →
        let κ₀ := ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference
        ∃ (y : ℕ → ↥X) (f : ℕ → PhysicalBodyRead S),
          ∃ (a : ℕ → ℕ → ActualCore S) (z : ℕ → ℕ → EquationSpace S)
            (F W : ℕ → ℕ → ASDClosedGraph.TwoForm S.bundle)
            (H : ℕ → ASDClosedGraph.TwoForm S.bundle),
          (∀ j, actualFullZeroTrace S P.family V path γ ε C M L B₁ Ω b (y j).val (a j) (z j) (F j) (W j)) ∧
          (∃ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
            (∀ e, ActualUncutEndRead S e (c e)) ∧
            ∀ j n, ∃ R₁ : EndRestrictionOutput S (CobordismPerturbations.coreConnection S (a j n)),
              actualTimedLift S P.family V path (CobordismPerturbations.coreConnection S (a j n)) R₁ (W j n) ∧
              let β := fun e (q : ℝ × EndBase K e) =>
                if ht : 1 < q.1 then
                  formRows ν (R₁.connection e ⟨q.1,zero_lt_one.trans ht⟩ ht) q.2 -
                    formRows ν (B e).val q.2
                else 0
              let density := fun e (q : ℝ × EndBase K e) =>
                ‖readOriginalFullCurvature S (F j n) (c e (endTimeCylinder K e q)).val‖^2 / (2 : ℝ)
              let Classified := fun e (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 (endBaseVolume K ν e)) =>
                  let A := R₁.connection e ⟨t,zero_lt_one.trans ht⟩ ht
                  let μ := endBaseVolume K ν e
                  ∃ A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e),
                        (∀ y₀, ((V e).gradient (path e t) A₀.val).val y₀ = 0) ∧
                        MemLp (fun y₀ => formRows ν A y₀ - formRows ν A₀.val y₀) 2 μ ∧
                        MemLp (fun y₀ => formRows ν A₀.val y₀ - formRows ν (B e).val y₀) 2 μ ∧
                        (∫ y₀, ‖formRows ν A y₀ - formRows ν A₀.val y₀‖^2 ∂μ) ≤
                          (2 * C e)^2 * ‖U‖^2 ∧
                        (Bool.rec (motive := fun side => FlatConnection (ASDGeometry.endKnot (K := K) side) → Prop)
                          (fun A₁ =>
                          ∃ g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge unknotRepresentative,
                            KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g (B false).val = A₁.val)
                          (fun A₁ =>
                          ∃ (J : FlatConnection K)
                            (g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge K),
                            (J = B true ∨ J = F₀) ∧
                              KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g J.val = A₁.val) e A₀)
              let Good := fun e (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 (endBaseVolume K ν e)) =>
                  let A := R₁.connection e ⟨t,zero_lt_one.trans ht⟩ ht
                  let μ := endBaseVolume K ν e
                  ∃ (G : Lp Triples 2 μ),
                    sliceAnalyticInputs (V e) (path e t) A (ε e) (C e) (M e) (L e) (B₁ e) U G ∧
                    (∀ᵐ y₀ ∂μ,
                      let q := (c e (endTimeCylinder K e (t,y₀))).val
                      ‖readOriginalFullCurvature S
                        (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric (W j n)) q‖^2 =
                          (2 * Real.pi^2)^2 * ‖G y₀‖^2 ∧
                      ∃ T : Triples, ‖readOriginalFullCurvature S (F j n) q‖^2 / 2 =
                        ‖U y₀‖^2 + ‖T‖^2) ∧
                    MemLp (fun y₀ => formRows ν A y₀ - formRows ν (B e).val y₀) 2 μ ∧
                    (‖U‖ < ε e → Classified e t ht U)
              (∀ e : Bool, MemLp (β e) 2 (uncutRealTimeProduct K ν e) ∧
                ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi (1 : ℝ))), ∀ ht : 1 < t,
                  ∃ U, Good e t ht U) ∧
              (∀ w r : ℝ, 0 ≤ w → 1 ≤ r →
                let D := fun e (s : ℝ) =>
                  ∫ y₀, density e (s,y₀) + w * ‖β e (s,y₀)‖^2 ∂endBaseVolume K ν e
                ∃ t ∈ Ioc r (r+1), ∃ ht : 1 < t, ∀ e, ∃ U, Good e t ht U ∧
                  ‖U‖^2 + w * (∫ y₀, ‖β e (t,y₀)‖^2 ∂endBaseVolume K ν e) ≤
                    ∫ s in Ioc r (r+1), D false s + D true s) ∧
              let D := fun e (s : ℝ) =>
                ∫ y₀, density e (s,y₀) + ‖β e (s,y₀)‖^2 ∂endBaseVolume K ν e
              let cost := fun e (t : ℝ) (U : Lp Triples 2 (endBaseVolume K ν e)) =>
                ‖U‖^2 + (∫ y₀, ‖β e (t,y₀)‖^2 ∂endBaseVolume K ν e)
              (∀ e, Integrable (density e) (uncutRealTimeProduct K ν e) ∧
                IntegrableOn (D e) (Ioi 1) volume ∧
                Tendsto (fun r : ℝ => ∫ s in Ioc r (r+1), D e s) atTop (𝓝 0)) ∧
              Tendsto (fun r : ℝ => ∫ s in Ioc r (r+1), D false s + D true s) atTop (𝓝 0) ∧
              ∀ η : ℝ, 0 < η → ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ r ≥ r₀,
                ∃ t ∈ Ioc r (r+1), ∃ ht : 1 < t,
                  ∃ U : ∀ e, Lp Triples 2 (endBaseVolume K ν e),
                    (∀ e, Good e t ht (U e) ∧ ‖U e‖ < ε e ∧ Classified e t ht (U e) ∧
                      cost e t (U e) ≤ (∫ s in Ioc r (r+1), D false s + D true s) ∧
                      cost e t (U e) < η) ∧
                    cost false t (U false) + cost true t (U true) < η) ∧
          (∀ j, sameNativeWeakCurvature S (y j).val (H j) ∧
            ((fun q => f j q) =ᵐ[S.measure] readOriginalFullCurvature S (H j)) ∧
            (1 - γ^2) * (‖f j‖^2 / 2) ≤ 4 * Real.pi^2 * κ₀ + 2 * (1/2 : ℝ)^2 * ‖b‖^2 ∧
            (ν : ℝ) * (‖f j‖^2 / 2) ≤ (15/16 : ℝ) * (4 * Real.pi^2)) ∧
          (
        (∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (n : ℕ) (H : ASDClosedGraph.TwoForm S.bundle),
          sameNativeWeakCurvature S (y n).val H →
          ∀ᵐ q ∂S.measure, ‖readOriginalFullCurvature S
            (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric H) q‖ ≤ C₀) ∧
        SameEscapingPhysicalExtraction S (fun n => (y n).val) H ∧
        SameSmallPhysicalRatioExtraction S (fun n => (y n).val) H ∧
        SameActualStrongFirstExtraction S (fun n => (y n).val) H b₀ ∧
        SameActualStrongThirdExtraction S (fun n => (y n).val) H b₀ ∧
        SamePhysicalStrongCoreExtraction S (fun n => (y n).val) H b₀ ∧
        (∀ (a : Completion.Ambient disk.disk) (δ : ℝ), 0 < δ →
          ∃ O : Set (Completion.Ambient disk.disk), IsOpen O ∧ a ∈ O ∧
            ∀ n, (∫ q in (Subtype.val ⁻¹' O : Set (NativeP S)),
              ‖f n q‖ ^ 2 / 2 ∂S.measure) < δ) ∧
        (∀ (K : Set (Completion.Ambient disk.disk)), IsCompact K → ∀ δ : ℝ, 0 < δ →
          ∃ 𝒰 : Finset (Set (Completion.Ambient disk.disk)), K ⊆ ⋃₀ (𝒰 : Set _) ∧
            ∀ O ∈ 𝒰, IsOpen O ∧
              ∀ n, (∫ q in (Subtype.val ⁻¹' O : Set (NativeP S)),
                ‖f n q‖ ^ 2 / 2 ∂S.measure) < δ) ∧
        ∀ (a : Completion.Ambient disk.disk) (U : ℕ → Set (NativeP S)),
          (∀ O : Set (Completion.Ambient disk.disk), IsOpen O → a ∈ O →
            ∀ᶠ j in atTop, U j ⊆ Subtype.val ⁻¹' O) →
          ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∀ n,
            (∫ q in U j, ‖f n q‖ ^ 2 / 2 ∂S.measure) < δ) ∧
          (∀ g : ℕ → ℕ, StrictMono g →
            ∀ z : ℕ → S.Configuration, (∀ n, S.Equivalent (y (g n)).val (z n)) →
            ¬ CauchySeq z) ∧
          (∀ K₀ : Set S.Configuration, IsCompact K₀ →
            ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ z : S.Configuration,
              S.Equivalent (y n).val z → ∀ x ∈ K₀, δ ≤ dist z x) ∧
      let h := fun p : NativeP S => actualCompletedHeight disk.disk p.val
      let d := fun (U : ASDClosedGraph.TwoForm S.bundle) q => ‖readOriginalFullCurvature S U q‖^2 / (2 : ℝ)
      let T := fun (j : ℕ) (t : ℝ) => ∫ q in {q | t ≤ h q}, d (H j) q ∂S.measure
      (∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t → T j t < η) := by
  intro m hm
  rcases KnotHolonomy.ProofExecution20261113.OriginalContinuousCoreLiftsKeepTheSameClassifiedChargedAdmissibleSetup.sixConclusionsOrContinuousCoreLiftsWithClassifiedChargedAdmission.{u}
      m hm with hsix | ⟨D, hD, hlt, a, ha, hfreq, hpos, hlo, hhi, d₀, ρ, hd₀, hρ,
        hρlt, hν, hcompat, hgap, B, hpacket, hflat, hcharged, hsetups⟩
  · exact Or.inl hsix
  obtain ⟨⟨hRef, hNF, hAbel, hPeriod, hCollar, hCollarRef, F₀,
    hRes, hResNormal, hResCollar, hin, hout⟩, hCubic⟩ := hpacket
  refine Or.inr ⟨D, hD, hlt, a, ha, ?_⟩
  intro x freq
  refine ⟨hfreq, hpos, hlo, hhi, d₀, ρ, hd₀, hρ, hρlt, ?_⟩
  intro ν
  refine ⟨hν, hcompat, hgap, ?_⟩
  intro disk p K
  refine ⟨B, F₀, ?_⟩
  intro bd
  refine ⟨⟨⟨hRef,hNF,hAbel,hPeriod,hCollar,hCollarRef,
    hRes,hResNormal,hResCollar,hin,hout⟩,hCubic⟩,hflat,hcharged,?_⟩
  intro S
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  intro hbd hG hMeasured hNormal hFrames href
  have hbE (e : Bool) : S.boundary e = (B e).val := congrFun hbd e
  have hDeg : 0 < ν := hG.metric.1
  obtain ⟨c, _, hc, _⟩ := actual_uncut_gradient_coordinates_preserve_the_same_native_measure S hG
  obtain ⟨b₀, priors⟩ := hsetups S hbd hG hMeasured hNormal hFrames href
  refine ⟨b₀, ?_⟩
  intro P₀ VP hcut hdisk initial
  obtain ⟨Q, T₀, VQ, fixedFamily, atoms⟩ := priors P₀ VP hcut hdisk initial
  refine ⟨Q, T₀, VQ, fixedFamily, ?_⟩
  intro Z old
  obtain ⟨further, keep, tables⟩ := atoms Z old
  refine ⟨further, keep, ?_⟩
  intro value C₄ hC₄ himage hZ
  obtain ⟨D₁, Ω, htable, escape⟩ := tables value C₄ hC₄ himage hZ
  refine ⟨D₁, Ω, htable, ?_⟩
  intro fixed transition γ ε C M L B₁ b P V path X R q hg0 hg hb hg8 hb1 hsel
    base hreg chart hsource hzero κ₀
  obtain ⟨y, f, a₁, z, F, W, H, htrace, henergy, hcontrol, htail⟩ :=
    escape fixed transition γ ε C M L B₁ b hg0 hg hb hg8 hb1 hsel
      base hreg chart hsource hzero
  refine ⟨y,f,a₁,z,F,W,H,htrace,?_,henergy,hcontrol,htail⟩
  refine ⟨c,hc,?_⟩
  intro j n
  obtain ⟨Acore, R₁, _, _, hProto, hLift, hSlices, _, _, _, _⟩ := (htrace j).2 n
  refine ⟨R₁,hLift,?_⟩
  intro β density Classified Good
  have allSlices : ∀ e : Bool, MemLp (β e) 2 (uncutRealTimeProduct K ν e) ∧
      ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi (1 : ℝ))), ∀ ht : 1 < t,
        ∃ U, Good e t ht U := by
    intro e
    obtain ⟨hProd,hTime⟩ := the_same_actual_smooth_core_has_its_uncut_spatial_L2_difference
      S hG (a₁ j n) R₁ e (c e) (hc e)
    refine ⟨?_,?_⟩
    · simpa only [β,hbE] using hProd
    filter_upwards [hTime, hSlices e (c e) (hc e)] with t htBase htAll
    intro ht
    let A := R₁.connection e ⟨t,zero_lt_one.trans ht⟩ ht
    let μ := endBaseVolume K ν e
    have hBase : MemLp (fun y₀ => formRows ν A y₀ - formRows ν (B e).val y₀) 2 μ := by
      simpa only [A,μ,hbE] using htBase ht
    obtain ⟨U,G,hUG,hReading⟩ := htAll ht
    refine ⟨U,G,hUG,hReading,hBase,?_⟩
    intro hSmall
    obtain ⟨A₀,hSpatial,hGrad,hDelta,_,hSquare,_,_,_⟩ :=
      the_same_actual_small_spatial_rows_control_the_flat_relative_cubic_integral
        (V e) (path e t) A (ε e) (C e) (M e) (L e) (B₁ e) U G
        (hsel e).2.1 (hsel e).2.2.1 hUG hSmall
    obtain ⟨Aflat,⟨hVal,hGradZero,_⟩,_⟩ :=
      the_original_zero_rows_give_the_exact_flat_carrier_zero_gradient_and_unique_prescribed_gauge_test
        hDeg (V e) (path e t) A₀ hSpatial hGrad
    have hDelta' : MemLp (fun y₀ => formRows ν A y₀ - formRows ν Aflat.val y₀) 2 μ := by
      simpa only [hVal, μ, endBaseVolume] using hDelta
    have hFlatB : MemLp (fun y₀ => formRows ν Aflat.val y₀ - formRows ν (B e).val y₀) 2 μ := by
      rw [show (fun y₀ => formRows ν Aflat.val y₀ - formRows ν (B e).val y₀) =
          (fun y₀ => formRows ν A y₀ - formRows ν (B e).val y₀) -
            (fun y₀ => formRows ν A y₀ - formRows ν Aflat.val y₀) from by
        funext y₀
        change _ = (formRows ν A y₀ - formRows ν (B e).val y₀) -
          (formRows ν A y₀ - formRows ν Aflat.val y₀)
        exact (sub_sub_sub_cancel_left _ _ _).symm]
      exact hBase.sub hDelta'
    refine ⟨Aflat,hGradZero,hDelta',hFlatB,?_,?_⟩
    · simpa only [hVal, A, endBaseVolume] using hSquare
    · cases e
      · exact hin Aflat hFlatB
      · exact hout Aflat hFlatB
  obtain ⟨hD₂,hjoint⟩ := the_actual_smooth_core_has_vanishing_joint_curvature_and_baseline_unit_bands
    S hG hNormal (hflat S hbd) hFrames bd hbd (a₁ j n) R₁ Acore (F j n) hProto c hc
  have hBands : ∀ w r : ℝ, 0 ≤ w → 1 ≤ r →
                let D := fun e (s : ℝ) =>
                  ∫ y₀, density e (s,y₀) + w * ‖β e (s,y₀)‖^2 ∂endBaseVolume K ν e
                ∃ t ∈ Ioc r (r+1), ∃ ht : 1 < t, ∀ e, ∃ U, Good e t ht U ∧
                  ‖U‖^2 + w * (∫ y₀, ‖β e (t,y₀)‖^2 ∂endBaseVolume K ν e) ≤
                    ∫ s in Ioc r (r+1), D false s + D true s := by
    intro w r hw hr D
    let _ : ∀ e, SFinite (endBaseVolume K ν e) := by
      intro e
      dsimp [endBaseVolume]
      infer_instance
    have hi (e : Bool) : Integrable (density e) (uncutRealTimeProduct K ν e) := (hD₂ e).1
    let retain := fun e t U => ∃ ht : 1 < t, Good e t ht U
    have hp (e : Bool) : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi 1)), 1 < t →
        ∃ U : Lp Triples 2 (endBaseVolume K ν e), retain e t U ∧
          ∀ᵐ y₀ ∂endBaseVolume K ν e, ‖U y₀‖^2 ≤ density e (t,y₀) := by
      filter_upwards [(allSlices e).2] with t hall
      intro ht
      obtain ⟨U,hU⟩ := hall ht
      refine ⟨U,⟨ht,hU⟩,?_⟩
      obtain ⟨_,_,hrow,_,_⟩ := hU
      filter_upwards [hrow] with y₀ hy
      obtain ⟨T,hT⟩ := hy.2
      exact (le_add_of_nonneg_right (sq_nonneg ‖T‖)).trans_eq hT.symm
    obtain ⟨t,ht,hs⟩ := common_band_time_with_baseline
      (Y := EndBase K) (endBaseVolume K ν) density β retain w hw r hr hi
      (fun e => (allSlices e).1) hp
    refine ⟨t,ht,hr.trans_lt ht.1,?_⟩
    intro e
    obtain ⟨U,⟨_,hU⟩,hbound⟩ := hs e
    exact ⟨U,hU,hbound⟩
  refine ⟨allSlices,hBands,?_⟩
  intro D₂ cost
  refine ⟨fun e => ⟨(hD₂ e).1,(hD₂ e).2.2⟩,hjoint,?_⟩
  intro η hη
  let δ := min (η/2) (min ((ε false)^2) ((ε true)^2))
  have hδ : 0 < δ := lt_min (half_pos hη)
    (lt_min (pow_pos (hsel false).1 2) (pow_pos (hsel true).1 2))
  have hhalf : δ ≤ η/2 := min_le_left _ _
  have hδcut (e : Bool) : δ ≤ (ε e)^2 := by
    cases e
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hlim : Tendsto (fun r : ℝ => ∫ s in Ioc r (r+1), D₂ false s + D₂ true s) atTop (𝓝 0) :=
    hjoint
  obtain ⟨r₀,h₀⟩ := eventually_atTop.1
    ((eventually_ge_atTop (1 : ℝ)).and (hlim.eventually_lt_const hδ))
  refine ⟨r₀,(h₀ r₀ le_rfl).1,?_⟩
  intro r hr
  obtain ⟨hr₁,hsmall⟩ := h₀ r hr
  have hunit := hBands 1 r zero_le_one hr₁
  simp only [one_mul] at hunit
  obtain ⟨t,ht,ht₁,hu⟩ := hunit
  let U := fun e => (hu e).choose
  have hgood (e : Bool) : Good e t ht₁ (U e) := (hu e).choose_spec.1
  have hbound (e : Bool) :
      cost e t (U e) ≤ ∫ s in Ioc r (r+1), D₂ false s + D₂ true s :=
    (hu e).choose_spec.2
  have hcost (e : Bool) : cost e t (U e) < δ := (hbound e).trans_lt hsmall
  refine ⟨t,ht,ht₁,U,?_,?_⟩
  · intro e
    have hnorm : ‖U e‖^2 ≤ cost e t (U e) :=
      le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
    have hε : ‖U e‖ < ε e := lt_of_pow_lt_pow_left₀ 2 (hsel e).1.le
      ((hnorm.trans_lt (hcost e)).trans_le (hδcut e))
    refine ⟨hgood e,hε,?_,hbound e,(hcost e).trans_le (hhalf.trans (half_le_self hη.le))⟩
    obtain ⟨_,_,_,_,hclass⟩ := hgood e
    exact hclass hε
  · exact (add_lt_add ((hcost false).trans_le hhalf)
      ((hcost true).trans_le hhalf)).trans_eq (add_halves η)

private theorem checkedExpected :
  ∀ (m : ℕ) (hm : 2 ≤ m),
    (classicalSeifertGenus.{u} (OrientedDoubleTwistEmbedding.actualKnot m) = (1 : ℕ∞) ∧
    classicalSliceGenus.{u} (OrientedDoubleTwistEmbedding.actualKnot m) = (1 : ℕ∞) ∧
    Nat.ceil ((m : ℝ) / 87) ≤ properPositiveClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ∧
    properPositiveClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ≤ properClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ∧
    properClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ≤ geometricUnknottingNumber (OrientedDoubleTwistEmbedding.actualKnot m) ∧
    geometricUnknottingNumber (OrientedDoubleTwistEmbedding.actualKnot m) ≤ m) ∨
    ∃ D : ImmersedDisk (OrientedDoubleTwistEmbedding.actualRepresentative m),
      positiveDoublePointCount D = properPositiveClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ∧
      (positiveDoublePointCount D : ℝ) < (m : ℝ) / 87 ∧
    ∃ a : ParameterInterval m, ∃ ha : a ∈ spectralParameters m,
      let x : SourceSpectralPoint := ⟨m, hm, a, ha⟩
      let freq : ℝ := a
      freq = 2 / (21 * (m : ℝ)) ∧ 0 < freq ∧
      8 * ((m : ℝ) / 87) * freq^2 < x.phaseAction ∧ x.phaseAction < 3 * freq / 4 ∧
      ∃ (d₀ : ℕ) (ρ : ℝ), (d₀ = 4 ∨ d₀ = 5) ∧ 0 < ρ ∧ ρ < 1 ∧
      let ν := 21 * m * d₀
      0 < (ν : ℝ) ∧ (ν : ℝ) * freq = ((2 * d₀ : ℕ) : ℝ) ∧
      max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
        (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (ν : ℝ) ∧
      let disk : x.WorkingDisk := ⟨OrientedDoubleTwistEmbedding.actualRepresentative m, rfl, D⟩
      let p := SourceSpectralPoint.workingPositiveCount disk
      let K := OrientedDoubleTwistEmbedding.actualRepresentative m
      ∃ (B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e)) (F₀ : FlatConnection K),
      let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
      (((B true).val.val = (referenceB m hm freq).form ∧
      ASDReference.BoundaryNormalForm ν (2*d₀) bd ∧
      (∀ (e : Bool) (y : Complement (ASDGeometry.endKnot (K := K) e))
          (v : TangentSpace (𝓡 3) y), ∃ c : ℝ, (bd e).val y v = c • BoundaryModel.generator) ∧
      (∀ a : ℝ, incomingPreferredRadius a < collarExtensionInnerRadius unknotRepresentative →
        incomingPreferredRealPeriod (bd false).val a = 0) ∧
      (∀ e : Bool, ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (r : ℝ),
        ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧
        0 < r ∧ r ≤ innerRadius (ASDGeometry.endKnot (K := K) e) ∧
        NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (bd e).val freq β r) ∧
      (let βR : CircleForm := sourceBeta m hm freq (targetReferenceBeta m hm freq)
       let rR := min (SourceOriginalCollarGaugeNormalization.r0 m hm) (innerRadius K)
       BetaSmooth βR ∧ 0 < rR ∧ rR ≤ innerRadius K ∧
       NativeCollarNormalForm K (bd true).val freq βR rR) ∧
      (F₀.val.val = (residueB m hm (oldResidue m a)).form ∧
        BoundaryModel.NormalForm K ν (2*d₀) F₀.val ∧
        (∃ (β : CircleForm) (r : ℝ), BetaSmooth β ∧ 0 < r ∧ r ≤ innerRadius K ∧
          NativeCollarNormalForm K F₀.val.val freq β r) ∧
        (∀ A : FlatConnection unknotRepresentative,
          MemLp (fun p => formRows ν A.val p - formRows ν (B false).val p) 2 (patchedConeMeasure unknotRepresentative (ν : ℝ)) →
          ∃ g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge unknotRepresentative, KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g (B false).val = A.val) ∧
        (∀ A : FlatConnection K,
          MemLp (fun p => formRows ν A.val p - formRows ν (B true).val p) 2 (patchedConeMeasure K (ν : ℝ)) →
          ∃ (J : FlatConnection K) (g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge K),
            (J = B true ∨ J = F₀) ∧ KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g J.val = A.val)
      )) ∧
      (∀ (C : ∀ e : Bool, SmoothConnection (ASDGeometry.endKnot (K := K) e)) (Γ : Bool → ℝ),
        (∀ e : Bool,
          let k := ASDGeometry.endKnot (K := K) e
          let μ := endBaseVolume K ν e
          let β := fun y => formRows ν (C e) y - formRows ν (bd e) y
          let Q := quadraticRows ν (C e) (bd e)
          MemLp β 2 μ ∧ MemLp Q 2 μ ∧
          Γ e = -(1/3 : ℝ) * (∫ y, inner ℝ (β y) (Q y) ∂μ) ∧
          ∃ A : FlatConnection k, A.val = C e) →
          ∃ σ z : ℤ, |σ| ≤ 1 ∧ Γ true - Γ false = 2 * Real.pi ^ 2 *
              ((σ : ℝ) * (KnotHolonomy.concretePhaseModel m hm).action freq +
                2 * (z : ℝ) / (ν : ℝ)))) ∧
      (∀ S : ASDSetup.Raw.{u} disk.disk ν freq, S.boundary = bd → S.BoundaryIsFlat) ∧
      (∃ R : ASDSetup.Raw.{u} disk.disk ν freq,
       ∃ (β : Bool → ((s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)) (r : Bool → ℝ),
        R.GeometryConditions ∧
        ASDNormalConventions.PositiveNormalConvention R ∧
        ActualFlatNormalConvention R ∧
        ASDCharacteristicNumbers.ReductionEndCondition R.bundle R.normalReduction ∧
        EndpointIndexContracts.AbelianBoundary R ∧ R.BoundaryIsFlat ∧
        ActualSourceFrameReads R ∧ EndFrameMeasurable R ∧ Measured R ∧
        ActualFlatReferenceInputs R ∧
        R.OriginalAdmissionOutput ∧ R.GaugeComparisonOutput ∧
        IsOpenMap (fun a : R.Solution => (Quot.mk _ a : R.ModuliCoequalizer)) ∧
        ASDClosedGraph.WellPosedExtensionGoal R.bundle R.adjoint R.atlas R.metricData.metric
          R.measure R.reference R.nativeAdjoint R.order (fun _ => 1) ∧
        ASDClosedGraph.OriginalPDEAgreementGoal R.bundle R.adjoint R.atlas R.metricData.metric
          R.measure R.reference R.nativeAdjoint R.order (fun _ => 1) ∧
        R.boundary = bd ∧
        ASDReference.BoundaryNormalForm ν (2*d₀) R.boundary ∧
        (∀ e, NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e)
          (R.boundary e).val freq (β e) (r e)) ∧
        ASDReference.ReferenceExistenceGoal R.bundle R.metricData freq R.boundary ∧
        ASDReference.JointReferenceExistenceGoal R.bundle ν freq R.boundary ∧
        ASDConfiguration.KappaIntegrable R.bundle R.metricData.metric R.measure R.reference ∧
        ASDConfiguration.kappa R.bundle R.metricData.metric R.measure R.reference =
          4 * (p : ℝ) * freq ^ 2 ∧
        (ν : ℝ) ^ 2 * ASDConfiguration.kappa R.bundle R.metricData.metric R.measure R.reference =
          4 * (p : ℝ) * ((2 * d₀ : ℕ) : ℝ) ^ 2 ∧
        R.order = 4 ∧ R.weight = (fun _ => 1) ∧ R.delta = (fun _ => 0) ∧
        (∃ F : ASDClosedGraph.TwoForm R.bundle,
          ASDClosedGraph.CurvatureRepresents R.bundle R.reference.val.val F ∧
          let P := ASDGeometry.Complement R.completion
          letI : MeasurableSpace P := borel P
          let c : P → ℝ := ASDClosedGraph.curvatureKappaDensity R.bundle R.metricData.metric F
          (∫ q, c q ∂R.measure) = 4 * (p : ℝ) * freq ^ 2 ∧
          (ν : ℝ) ^ 2 * (∫ q, c q ∂R.measure) =
            4 * (p : ℝ) * ((2 * d₀ : ℕ) : ℝ) ^ 2) ∧
        ∀ order : ℕ, 4 ≤ order →
        ∀ (weight : ASDGeometry.Complement R.completion → ℝ) (delta : Bool → ℝ),
        let U : ASDSetup.Raw.{u} disk.disk ν freq := { R with order := order }
        let T := EndpointIndexContracts.withWeight U delta weight
        U.GeometryConditions ∧
        ASDNormalConventions.PositiveNormalConvention U ∧
        ActualFlatNormalConvention U ∧
        ASDCharacteristicNumbers.ReductionEndCondition U.bundle U.normalReduction ∧
        EndpointIndexContracts.AbelianBoundary U ∧ U.BoundaryIsFlat ∧
        ActualSourceFrameReads U ∧ EndFrameMeasurable U ∧ Measured U ∧
        ActualFlatReferenceInputs U ∧
        U.OriginalAdmissionOutput ∧ U.GaugeComparisonOutput ∧
        IsOpenMap (fun a : U.Solution => (Quot.mk _ a : U.ModuliCoequalizer)) ∧
        T.GeometryConditions ∧
        ASDNormalConventions.PositiveNormalConvention T ∧
        ActualFlatNormalConvention T ∧
        ASDCharacteristicNumbers.ReductionEndCondition T.bundle T.normalReduction ∧
        EndpointIndexContracts.AbelianBoundary T ∧ T.BoundaryIsFlat ∧
        ActualSourceFrameReads T ∧ EndFrameMeasurable T ∧ Measured T ∧
        ActualFlatReferenceInputs T ∧
        T.OriginalAdmissionOutput ∧ T.GaugeComparisonOutput ∧
        IsOpenMap (fun a : T.Solution => (Quot.mk _ a : T.ModuliCoequalizer)) ∧
        ASDClosedGraph.WellPosedExtensionGoal T.bundle T.adjoint T.atlas T.metricData.metric
          T.measure T.reference T.nativeAdjoint T.order (fun _ => 1) ∧
        ASDClosedGraph.OriginalPDEAgreementGoal T.bundle T.adjoint T.atlas T.metricData.metric
          T.measure T.reference T.nativeAdjoint T.order (fun _ => 1) ∧
        T.SobolevAdmissionOutput 1 (order - 1) (fun _ => 1) ∧
        T.SobolevAdmissionOutput 2 (order - 2) (fun _ => 1) ∧
        T.SobolevAdmissionOutput 1 order weight ∧
        T.SobolevAdmissionOutput 0 (order - 1) weight ∧
        T.SobolevAdmissionOutput 2 (order - 1) weight ∧
        ASDWeightedGauge.OriginalWeakDomainAgreementGoal T.bundle T.endGeometry
          T.atlas T.metricData.metric T.measure T.reference.val.val T.nativeEnd order ∧
        ASDWeightedGauge.GaugeJetFaithfulGoal T.bundle T.endGeometry
          T.atlas T.metricData.metric T.measure T.reference.val.val T.nativeEnd order ∧
        ASDWeightedGauge.GroupAdmissionGoal T.bundle T.endGeometry
          T.atlas T.metricData.metric T.measure T.reference.val.val T.nativeEnd order ∧
        ASDWeightedGauge.OriginalActionGoal T.bundle T.endGeometry T.atlas
          T.metricData.metric T.measure order T.adjoint T.reference T.nativeAdjoint T.nativeEnd ∧
        ASDWeightedGauge.OrbitEquivalenceGoal T.bundle T.endGeometry T.atlas
          T.metricData.metric T.measure order T.adjoint T.reference T.nativeAdjoint T.nativeEnd
            (fun _ => 1) ∧
        ASDWeightedGauge.ASDInvariantGoal T.bundle T.endGeometry T.atlas
          T.metricData.metric T.measure order T.adjoint T.reference T.nativeAdjoint T.nativeEnd
            (fun _ => 1) ∧
        T.order = order ∧ T.weight = weight ∧ T.delta = delta ∧
        T.boundary = bd ∧ T.measure = R.measure ∧
        ASDReference.BoundaryNormalForm ν (2*d₀) T.boundary ∧
        (∀ e, NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e)
          (T.boundary e).val freq (β e) (r e)) ∧
        ASDReference.ReferenceExistenceGoal T.bundle T.metricData freq T.boundary ∧
        ASDReference.JointReferenceExistenceGoal T.bundle ν freq T.boundary ∧
        ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric T.measure T.reference ∧
        ASDConfiguration.kappa T.bundle T.metricData.metric T.measure T.reference =
          4 * (p : ℝ) * freq ^ 2 ∧
        (ν : ℝ) ^ 2 * ASDConfiguration.kappa T.bundle T.metricData.metric T.measure T.reference =
          4 * (p : ℝ) * ((2 * d₀ : ℕ) : ℝ) ^ 2 ∧
        T.Configuration = U.Configuration ∧ T.Solution = U.Solution ∧
        (∀ a b : U.Configuration, T.Equivalent a b ↔ U.Equivalent a b) ∧
        (∀ a : U.Configuration, T.Reducible a ↔ U.Reducible a) ∧
        (∀ m : ℕ,
          ASDLinearization.SourceSet T.bundle T.adjoint T.atlas T.metricData.metric
            T.measure T.reference T.nativeAdjoint m =
            ASDLinearization.SourceSet U.bundle U.adjoint U.atlas U.metricData.metric
              U.measure U.reference U.nativeAdjoint m ∧
          ASDLinearization.TargetSet T.bundle T.adjoint T.atlas T.metricData.metric
            T.measure T.reference T.nativeAdjoint m =
            ASDLinearization.TargetSet U.bundle U.adjoint U.atlas U.metricData.metric
              U.measure U.reference U.nativeAdjoint m) ∧
        (∀ Z : EndpointIndexContracts.TopologyData disk.disk,
          (∀ (a : U.Configuration) (k l : ℝ),
            Z.PhysicalNumbersRelation T a k l ↔ Z.PhysicalNumbersRelation U a k l) ∧
          (∀ k l : ℝ, Z.bulk T k l = Z.bulk U k l) ∧
          ((∀ a : T.Solution, ∃ k l : ℝ, Z.PhysicalNumbersRelation T a.val k l) ↔
            (∀ a : U.Solution, ∃ k l : ℝ, Z.PhysicalNumbersRelation U a.val k l)) ∧
          ((∀ (a : T.Configuration) (k₁ l₁ k₂ l₂ : ℝ),
              Z.PhysicalNumbersRelation T a k₁ l₁ → Z.PhysicalNumbersRelation T a k₂ l₂ →
              k₁ = k₂ ∧ l₁ = l₂) ↔
            (∀ (a : U.Configuration) (k₁ l₁ k₂ l₂ : ℝ),
              Z.PhysicalNumbersRelation U a k₁ l₁ → Z.PhysicalNumbersRelation U a k₂ l₂ →
              k₁ = k₂ ∧ l₁ = l₂)) ∧
          (∀ (a : U.Configuration) (j : ℤ),
            (∀ i : ℤ, U.IndexRelation a i ↔ T.IndexRelation a (i + j)) →
            ∀ r : ℝ, Z.DefectRelation U a r ↔ Z.DefectRelation T a (r + (j : ℝ))) ∧
          ∀ (a : U.Configuration) (r : ℝ),
            Z.DefectRelation T a r ↔
              ∃ (i : ℤ) (k l : ℝ), T.IndexRelation a i ∧
                Z.PhysicalNumbersRelation U a k l ∧ r = (i : ℝ) - Z.bulk U k l) ∧
        ∀ μ : ASDGeometry.VolumeMeasure T.completion,
        ASDGeometry.MetricVolumeCondition T.completion T.metricData.metric μ →
        μ = T.measure ∧
        ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric μ T.reference ∧
        ASDConfiguration.kappa T.bundle T.metricData.metric μ T.reference =
          4 * (p : ℝ) * freq ^ 2 ∧
        (ν : ℝ) ^ 2 * ASDConfiguration.kappa T.bundle T.metricData.metric μ T.reference =
          4 * (p : ℝ) * ((2 * d₀ : ℕ) : ℝ) ^ 2 ∧
        let P := ASDGeometry.Complement T.completion
        letI : MeasurableSpace P := borel P
        let f : P → ℝ := ASDConfiguration.kappaDensity T.bundle T.metricData.metric T.reference
        Integrable f μ ∧
        (∫ q, f q ∂μ) = 4 * (p : ℝ) * freq ^ 2 ∧
        (ν : ℝ) ^ 2 * (∫ q, f q ∂μ) = 4 * (p : ℝ) * ((2 * d₀ : ℕ) : ℝ) ^ 2 ∧
        ∀ s : Set P, MeasurableSet s →
          ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric (μ.restrict s) T.reference ∧
          ASDConfiguration.KappaIntegrable T.bundle T.metricData.metric (μ.restrict sᶜ) T.reference ∧
          ASDConfiguration.kappa T.bundle T.metricData.metric (μ.restrict s) T.reference +
            ASDConfiguration.kappa T.bundle T.metricData.metric (μ.restrict sᶜ) T.reference =
              4 * (p : ℝ) * freq ^ 2 ∧
          (ν : ℝ) ^ 2 * ((∫ q in s, f q ∂μ) + ∫ q in sᶜ, f q ∂μ) =
            4 * (p : ℝ) * ((2 * d₀ : ℕ) : ℝ) ^ 2) ∧
      ∀ S : ASDSetup.Raw.{u} disk.disk ν freq,
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    S.boundary = bd → S.GeometryConditions → Measured S → ActualFlatNormalConvention S →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference = 4 * (p : ℝ) * freq^2 →
    ∃ b₀ : OrthonormalBasis (Fin 3) ℝ ASDAdjoint.AdjointModel,
    ∀ (P₀ : CobordismPerturbations.Data disk.representative)
      (VP : ∀ e, SmoothGradientOutput ν (P₀.family e)), P₀.CutoffConditions →
      (∀ e i, ∃ R₀ : ℝ, 0 < R₀ ∧ R₀ < 1 ∧ ∀ z : ℂ, R₀ ≤ ‖z‖ →
        ((P₀.family e).generator i).disk_density.density z = 0) →
    ∀ (initial : ℕ → ℕ → ℝ≥0),
    ∃ (Q : FamilyAt disk.representative) (T₀ : Bool → Perturbation →L[ℝ] Perturbation)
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
        (∀ (i : ℕ) (A : SmoothConnection (ASDGeometry.endKnot (K := disk.representative) e)),
          (VQ e).gradient (lp.single 1 i (R.weight i)) A =
            (VP e).gradient (lp.single 1 i (P.weight i)) A) ∧
        (∀ j, ∃ b : ℕ, ∀ i, b ≤ i → (initial i j : ℝ) ≤ R.weight i) ∧
        ∀ (p : Perturbation) (A : SmoothConnection (ASDGeometry.endKnot (K := disk.representative) e)),
          ∀ᵐ y ∂patchedConeMeasure (ASDGeometry.endKnot (K := disk.representative) e) (ν : ℝ),
            ‖formRows ν ((VQ e).gradient p A) y‖ ≤ 2 * ‖p‖) ∧
    ∀ (Z : ℕ → Atom S) (old : ℕ → ℕ → ℝ≥0),
    ∃ further : ℕ → ℕ → ℝ≥0,
      (∀ a, ∃ b, ∀ i, further i b = old i a) ∧
    ∀ (value : ℕ → ℝ≥0) (C₄ : Set (Completion.Ambient disk.disk)), IsCompact C₄ →
      (∀ i, ∀ a ∈ originalWholeLoopImage S (Z i), a.val ∈ C₄) →
      (∀ i q, q ∈ tsupport (Z i).ζ → ¬ ActiveEnd S q) →
      ∃ (D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
        sharpBodyTable S Z value further D Ω ∧
        ∀ (fixed transition : Bool → Perturbation)
          (γ : ℝ) (ε C M L B₁ : Bool → ℝ) (b : Coefficients),
        let P : CobordismPerturbations.Data disk.representative :=
          ⟨Q, fixed, transition, P₀.cutoff, P₀.bump⟩
        let V := VQ
        let path := fun e t => P.cutoff e t • P.fixed e + P.bump e t • P.transition e
        let X : Set S.Configuration := {x | ∃ (a : ℕ → ActualCore S) (z : ℕ → EquationSpace S)
          (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
          actualFullZeroTrace S P.family V path γ ε C M L B₁ Ω b x a z F W}
        let R := fun a c : ↥X => S.Equivalent a.val c.val
        let q : ↥X → Quot R := Quot.mk R
        0 ≤ γ → |γ| ≤ ρ → ‖b‖ ≤ ρ → |γ| ≤ 1/8 → (ν : ℝ) * ‖b‖^2 ≤ 1 → smallSelection γ path ε C M L B₁ →
        ∀ (base : ↥X),
        (∀ m : {m : Quot R // m ≠ q base},
          ∃ w : ↥X, q w = m.val ∧ OriginalRegularInput S X w) →
        ∀ r : OpenPartialHomeomorph (Quot R) NNReal,
        q base ∈ r.source → r (q base) = 0 →
        let κ₀ := ASDConfiguration.kappa S.bundle S.metricData.metric S.measure S.reference
        ∃ (y : ℕ → ↥X) (f : ℕ → PhysicalBodyRead S),
          ∃ (a : ℕ → ℕ → ActualCore S) (z : ℕ → ℕ → EquationSpace S)
            (F W : ℕ → ℕ → ASDClosedGraph.TwoForm S.bundle)
            (H : ℕ → ASDClosedGraph.TwoForm S.bundle),
          (∀ j, actualFullZeroTrace S P.family V path γ ε C M L B₁ Ω b (y j).val (a j) (z j) (F j) (W j)) ∧
          (∃ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
            (∀ e, ActualUncutEndRead S e (c e)) ∧
            ∀ j n, ∃ R₁ : EndRestrictionOutput S (CobordismPerturbations.coreConnection S (a j n)),
              actualTimedLift S P.family V path (CobordismPerturbations.coreConnection S (a j n)) R₁ (W j n) ∧
              let β := fun e (q : ℝ × EndBase K e) =>
                if ht : 1 < q.1 then
                  formRows ν (R₁.connection e ⟨q.1,zero_lt_one.trans ht⟩ ht) q.2 -
                    formRows ν (B e).val q.2
                else 0
              let density := fun e (q : ℝ × EndBase K e) =>
                ‖readOriginalFullCurvature S (F j n) (c e (endTimeCylinder K e q)).val‖^2 / (2 : ℝ)
              let Classified := fun e (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 (endBaseVolume K ν e)) =>
                  let A := R₁.connection e ⟨t,zero_lt_one.trans ht⟩ ht
                  let μ := endBaseVolume K ν e
                  ∃ A₀ : FlatConnection (ASDGeometry.endKnot (K := K) e),
                        (∀ y₀, ((V e).gradient (path e t) A₀.val).val y₀ = 0) ∧
                        MemLp (fun y₀ => formRows ν A y₀ - formRows ν A₀.val y₀) 2 μ ∧
                        MemLp (fun y₀ => formRows ν A₀.val y₀ - formRows ν (B e).val y₀) 2 μ ∧
                        (∫ y₀, ‖formRows ν A y₀ - formRows ν A₀.val y₀‖^2 ∂μ) ≤
                          (2 * C e)^2 * ‖U‖^2 ∧
                        (Bool.rec (motive := fun side => FlatConnection (ASDGeometry.endKnot (K := K) side) → Prop)
                          (fun A₁ =>
                          ∃ g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge unknotRepresentative,
                            KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g (B false).val = A₁.val)
                          (fun A₁ =>
                          ∃ (J : FlatConnection K)
                            (g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge K),
                            (J = B true ∨ J = F₀) ∧
                              KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g J.val = A₁.val) e A₀)
              let Good := fun e (t : ℝ) (ht : 1 < t) (U : Lp Triples 2 (endBaseVolume K ν e)) =>
                  let A := R₁.connection e ⟨t,zero_lt_one.trans ht⟩ ht
                  let μ := endBaseVolume K ν e
                  ∃ (G : Lp Triples 2 μ),
                    sliceAnalyticInputs (V e) (path e t) A (ε e) (C e) (M e) (L e) (B₁ e) U G ∧
                    (∀ᵐ y₀ ∂μ,
                      let q := (c e (endTimeCylinder K e (t,y₀))).val
                      ‖readOriginalFullCurvature S
                        (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric (W j n)) q‖^2 =
                          (2 * Real.pi^2)^2 * ‖G y₀‖^2 ∧
                      ∃ T : Triples, ‖readOriginalFullCurvature S (F j n) q‖^2 / 2 =
                        ‖U y₀‖^2 + ‖T‖^2) ∧
                    MemLp (fun y₀ => formRows ν A y₀ - formRows ν (B e).val y₀) 2 μ ∧
                    (‖U‖ < ε e → Classified e t ht U)
              (∀ e : Bool, MemLp (β e) 2 (uncutRealTimeProduct K ν e) ∧
                ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi (1 : ℝ))), ∀ ht : 1 < t,
                  ∃ U, Good e t ht U) ∧
              (∀ w r : ℝ, 0 ≤ w → 1 ≤ r →
                let D := fun e (s : ℝ) =>
                  ∫ y₀, density e (s,y₀) + w * ‖β e (s,y₀)‖^2 ∂endBaseVolume K ν e
                ∃ t ∈ Ioc r (r+1), ∃ ht : 1 < t, ∀ e, ∃ U, Good e t ht U ∧
                  ‖U‖^2 + w * (∫ y₀, ‖β e (t,y₀)‖^2 ∂endBaseVolume K ν e) ≤
                    ∫ s in Ioc r (r+1), D false s + D true s) ∧
              let D := fun e (s : ℝ) =>
                ∫ y₀, density e (s,y₀) + ‖β e (s,y₀)‖^2 ∂endBaseVolume K ν e
              let cost := fun e (t : ℝ) (U : Lp Triples 2 (endBaseVolume K ν e)) =>
                ‖U‖^2 + (∫ y₀, ‖β e (t,y₀)‖^2 ∂endBaseVolume K ν e)
              (∀ e, Integrable (density e) (uncutRealTimeProduct K ν e) ∧
                IntegrableOn (D e) (Ioi 1) volume ∧
                Tendsto (fun r : ℝ => ∫ s in Ioc r (r+1), D e s) atTop (𝓝 0)) ∧
              Tendsto (fun r : ℝ => ∫ s in Ioc r (r+1), D false s + D true s) atTop (𝓝 0) ∧
              ∀ η : ℝ, 0 < η → ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ r ≥ r₀,
                ∃ t ∈ Ioc r (r+1), ∃ ht : 1 < t,
                  ∃ U : ∀ e, Lp Triples 2 (endBaseVolume K ν e),
                    (∀ e, Good e t ht (U e) ∧ ‖U e‖ < ε e ∧ Classified e t ht (U e) ∧
                      cost e t (U e) ≤ (∫ s in Ioc r (r+1), D false s + D true s) ∧
                      cost e t (U e) < η) ∧
                    cost false t (U false) + cost true t (U true) < η) ∧
          (∀ j, sameNativeWeakCurvature S (y j).val (H j) ∧
            ((fun q => f j q) =ᵐ[S.measure] readOriginalFullCurvature S (H j)) ∧
            (1 - γ^2) * (‖f j‖^2 / 2) ≤ 4 * Real.pi^2 * κ₀ + 2 * (1/2 : ℝ)^2 * ‖b‖^2 ∧
            (ν : ℝ) * (‖f j‖^2 / 2) ≤ (15/16 : ℝ) * (4 * Real.pi^2)) ∧
          (
        (∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (n : ℕ) (H : ASDClosedGraph.TwoForm S.bundle),
          sameNativeWeakCurvature S (y n).val H →
          ∀ᵐ q ∂S.measure, ‖readOriginalFullCurvature S
            (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric H) q‖ ≤ C₀) ∧
        SameEscapingPhysicalExtraction S (fun n => (y n).val) H ∧
        SameSmallPhysicalRatioExtraction S (fun n => (y n).val) H ∧
        SameActualStrongFirstExtraction S (fun n => (y n).val) H b₀ ∧
        SameActualStrongThirdExtraction S (fun n => (y n).val) H b₀ ∧
        SamePhysicalStrongCoreExtraction S (fun n => (y n).val) H b₀ ∧
        (∀ (a : Completion.Ambient disk.disk) (δ : ℝ), 0 < δ →
          ∃ O : Set (Completion.Ambient disk.disk), IsOpen O ∧ a ∈ O ∧
            ∀ n, (∫ q in (Subtype.val ⁻¹' O : Set (NativeP S)),
              ‖f n q‖ ^ 2 / 2 ∂S.measure) < δ) ∧
        (∀ (K : Set (Completion.Ambient disk.disk)), IsCompact K → ∀ δ : ℝ, 0 < δ →
          ∃ 𝒰 : Finset (Set (Completion.Ambient disk.disk)), K ⊆ ⋃₀ (𝒰 : Set _) ∧
            ∀ O ∈ 𝒰, IsOpen O ∧
              ∀ n, (∫ q in (Subtype.val ⁻¹' O : Set (NativeP S)),
                ‖f n q‖ ^ 2 / 2 ∂S.measure) < δ) ∧
        ∀ (a : Completion.Ambient disk.disk) (U : ℕ → Set (NativeP S)),
          (∀ O : Set (Completion.Ambient disk.disk), IsOpen O → a ∈ O →
            ∀ᶠ j in atTop, U j ⊆ Subtype.val ⁻¹' O) →
          ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∀ n,
            (∫ q in U j, ‖f n q‖ ^ 2 / 2 ∂S.measure) < δ) ∧
          (∀ g : ℕ → ℕ, StrictMono g →
            ∀ z : ℕ → S.Configuration, (∀ n, S.Equivalent (y (g n)).val (z n)) →
            ¬ CauchySeq z) ∧
          (∀ K₀ : Set S.Configuration, IsCompact K₀ →
            ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ z : S.Configuration,
              S.Equivalent (y n).val z → ∀ x ∈ K₀, δ ≤ dist z x) ∧
      let h := fun p : NativeP S => actualCompletedHeight disk.disk p.val
      let d := fun (U : ASDClosedGraph.TwoForm S.bundle) q => ‖readOriginalFullCurvature S U q‖^2 / (2 : ℝ)
      let T := fun (j : ℕ) (t : ℝ) => ∫ q in {q | t ≤ h q}, d (H j) q ∂S.measure
      (∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t → T j t < η) := sixConclusionsOrClassifiedSmallBandTimesWithChargedAdmission.{u}

end KnotHolonomy.ProofExecution20261113.OriginalClassifiedChargedEscapeHasSmallCommonTimesInEveryFarBand
