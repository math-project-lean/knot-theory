import KnotHolonomy.ProofExecution20261113.OriginalTheActualAxisGaugeCompletesBothEnds
import KnotHolonomy.ProofExecution20261113.OriginalOneIndexThresholdRulesOutThatOrderFourBranch
import KnotHolonomy.ProofExecution20261113.OriginalEveryChosenZeroTraceSequenceHasALimitInTheSameClosedSaturatedTrace
import KnotHolonomy.ProofExecution20261113.OriginalAllSixConclusionsReduceToOneZeroUniverseChargedEscape
import KnotHolonomy.ProofExecution20261113.OriginalEveryHighDiagonalSeedHasItsOwnCompactOrderFourSolutionQuotient
import KnotHolonomy.ProofExecution20261113.OriginalBothFlatEndsHaveTheirExactFiniteClosedForms
import KnotHolonomy.ProofExecution20261113.OriginalOneActualChartAtEveryPointGivesTheEndEstimate
import KnotHolonomy.ProofExecution20261113.OriginalOnePrescribedDiskRetainsItsActualFluxPair
import KnotHolonomy.ProofExecution20261113.OriginalTheSameCoreLineComputesBothPhysicalFluxes
import KnotHolonomy.ProofExecution20261113.OriginalOneBorelChangeKeepsTheChargedDiagonalSplitAndEveryCartanCorrection
import KnotHolonomy.ProofExecution20261113.OriginalTheNativeDiagonalSourceHasBothItsFirstColumnAndItsActualReduction
import KnotHolonomy.ProofExecution20261113.AdjointGeometryConstruction
import KnotHolonomy.ProofExecution20261113.OriginalOneChosenDiagonalSetupCarriesBothTheChargeAndTheScalarEquation
import KnotHolonomy.ProofExecution20261113.OriginalOneChargedDiagonalSplitAdmitsEveryPositiveOrderAndWeight
import KnotHolonomy.ProofExecution20261113.OriginalTheHighReferenceSuppliesTheLowOrbitIndexThreshold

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

open OriginalOneIndexThresholdRulesOutThatOrderFourBranch
open KnotHolonomy.FullContracts20261013.FloerObjects (TargetSpectralPoint)
open KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open private TwoReads read_both from
  KnotHolonomy.ProofExecution20261113.OriginalTheSameCoreLineComputesBothPhysicalFluxes
open private measured_residue from
  KnotHolonomy.ProofExecution20261113.OriginalOneMeasuredNormalChartReadsThePhysicalPlateau
open private transport_on_fixed_frames from
  KnotHolonomy.ProofExecution20261113.OriginalOneBorelChangeKeepsTheChargedDiagonalSplitAndEveryCartanCorrection
open OriginalEveryHighDiagonalSeedHasItsOwnCompactOrderFourSolutionQuotient
open OriginalTheHighReferenceSuppliesTheLowOrbitIndexThreshold
open private OriginalFlatSliceEstimate from
  KnotHolonomy.ProofExecution20261113.OriginalZeroCarriersAndFourthPowerComparisonSupplyUnforcedSlices
open private original_b2238_regions_supply_their_actual_uncut_b2481_reads from
  KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalBothFlatEndsHaveTheirExactFiniteClosedForms
open OriginalOneActualChartAtEveryPointGivesTheEndEstimate
open KnotHolonomy.ProofExecution20261113.OriginalTheActualAxisGaugeCompletesBothEnds

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualAxisGaugeCompletesBothEndsIndependent

universe u

theorem all_six_after_the_original_disk_gate :
∀ (_I : EndpointIndexContracts.Task0306.Input),
  let NoUnitCut {K : Representative} {disk : ImmersedDisk K} {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{0} disk n omega) : Prop :=
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    let g := S.metricData.metric;
    let μ := S.measure;
    let V₂ := EuclideanSpace ℝ (Fin 6);
    let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
    let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
    let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair (by intro i; fin_cases i <;> rfl);
    let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm;
    (¬ ∃ (Γ : ℕ → F)
      (liftΓ : ℕ → Completion.Surface disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ)
      (h : P → V₂)
      (Y : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q)
      (u : ℕ → P → V₂)
      (D : ℕ → P → ℝ),
      (∀ m, CovariantSobolev.SmoothTensor ℝ (tensor (Γ m))) ∧
      (∀ m s, ContDiffOn ℝ ∞ (liftΓ m s)
        (ASDGeometry.uniformizingSource G n (S.atlas.charts s).chart)) ∧
      (∀ m s, let C := (S.atlas.charts s).chart
        ∀ y : ASDAdjoint.OffAxisSource n C, ∀ v : Fin 2 → Model 4,
          liftΓ m s y.val v = Γ m (ASDAdjoint.coverPoint n C y)
            (fun j => ASDAdjoint.coverTangent n C y (v j))) ∧
      (∀ m (side : Bool) (p : UnitS3 × Completion.PositiveTime),
        7 / 4 < p.2.val → ∀ q : P,
          q.val = ASDGeometry.openEndMap (d := disk) side p → Γ m q = 0) ∧
      (∀ m s (side : Bool) (p : UnitS3 × Completion.PositiveTime),
        7 / 4 < p.2.val →
        let C := (S.atlas.charts s).chart
        ∀ z ∈ ASDGeometry.uniformizingSource G n C,
          ASDGeometry.uniformizingMap G n C z = ASDGeometry.openEndMap (d := disk) side p →
            liftΓ m s z = 0) ∧
      (∀ q i j, g.tensor q (Y q i) (Y q j) = if i = j then 1 else 0) ∧
      (∀ q, 0 < ASDGeometry.orientationForm G q (Y q)) ∧
      (∀ m, MemLp (u m) 2 μ) ∧
      MemLp h 2 μ ∧
      Tendsto (fun m => ∫ q, ‖u m q - h q‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun m => ∫ q, inner ℝ (u m q) (J (u m q)) ∂μ)
        atTop (𝓝 1) ∧
      (∀ m, ∀ᵐ q ∂μ,
        let α := fun p => Complex.ofRealCLM.compContinuousAlternatingMap (Γ m p)
        let c := chartAt (Model 4) q
        let t := extChartAt (𝓡 4) q
        let L : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t.symm y) :=
          fun y => mfderivWithin (𝓡 4) (𝓡 4) t.symm (Set.range (⇑(𝓡 4))) y
        let a₀ : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ :=
          fun y => (α (t.symm y)).compContinuousLinearMap (L y)
        let f := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (Y q j) : Model 4)
        ∃ E₀ : Fin 4 → TangentSpace (𝓡 4) q,
        (∀ i j, S.metricData.metric.tensor q (E₀ i) (E₀ j) = if i = j then 1 else 0) ∧
        let e₀ := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E₀ j) : Model 4)
        let z := c q
        let V := EuclideanSpace ℝ (Fin 3)
        let six : V → V → EuclideanSpace ℝ (Fin 6) := fun u v =>
          WithLp.toLp 2 ![u 0,u 1,u 2,v 0,v 1,v 2]
        (∃ (U : Set (Model 4)) (l : (Model 4) → ℝ) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
          (B : (Model 4) → (Model 4) [⋀^Fin 1]→L[ℝ] ℂ)
          (d ρ σ : ℝ) (A B₀ C : V) (W : Fin 4 → ℝ),
        IsOpen U ∧ z ∈ U ∧
        ContDiffOn ℝ ∞ l U ∧ ContDiffOn ℝ ∞ Z U ∧ ContDiffOn ℝ ∞ B U ∧
        let a := (fun y => l y • (Z y - extDeriv B y)) + extDeriv (fun y => l y • B y)
        a₀ =ᶠ[𝓝 z] a ∧
        l z = d ∧
        fderiv ℝ l z (f 0) = -(σ * ρ) ∧
        (∀ i : Fin 3, fderiv ℝ l z (f i.succ) = 0) ∧
        (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
        (∀ i : Fin 3,
          ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
        (∀ i : Fin 3, B z ![f i.succ] = (B₀ i : ℂ)) ∧
        (∀ i : Fin 3,
          ![extDeriv B z ![f 2,f 3],extDeriv B z ![f 3,f 1],
            extDeriv B z ![f 1,f 2]] i = (C i : ℂ)) ∧
        (∀ j : Fin 4,
          ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
            extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
        σ ^ 2 = 1 ∧
        u m q = six (d • A - (σ * ρ) • B₀) (d • A) ∧
        2 * (d ^ 2 * (∑ j : Fin 4, (W j) ^ 2) + ‖ρ • (A - C)‖ ^ 2) ≤ D m q) ∨
        (∃ (U : Set (Model 4)) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
          (A : V) (W : Fin 4 → ℝ),
        IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ ∞ Z U ∧ a₀ =ᶠ[𝓝 z] Z ∧
        (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
        (∀ i : Fin 3,
          ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
        (∀ j : Fin 4,
          ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
            extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
        u m q = six A A ∧
        2 * (∑ j : Fin 4, (W j) ^ 2) ≤ D m q)) ∧
      (∀ m, Integrable (D m) μ) ∧
      Tendsto (fun m => ∫ q, D m q ∂μ) atTop (𝓝 0));
  let BothCharges {K : Representative} {disk : ImmersedDisk K} {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{0} disk n omega) : Prop :=
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∃ F : ASDClosedGraph.TwoForm S.bundle,
      ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F ∧
      (∫ q, ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric F q ∂S.measure)
        = 4 * (positiveDoublePointCount disk : ℝ) * omega^2 ∧
      ∀ Ω : SurfaceCurvature S.completion, AxisCurvatureRelation S F Ω →
        fullSurfaceMonopoleIntegral S.completion Ω =
          -8 * (positiveDoublePointCount disk : ℝ) * omega;
  let HighRead {K : Representative} {disk : ImmersedDisk K} {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{0} disk n omega) : Prop :=
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    let OldCore := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint;
    let old := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint;
    let CoreRead : Prop :=
      (∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p), CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
        ∀ j : ℕ, AEStronglyMeasurable (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
          S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j) S.measure) ∧
      ∀ (p k : ℕ),
        (∀ a b : OldCore p k, ∃ t : OldCore p k,
          t.val.val = a.val.val + b.val.val ∧ old p k t = old p k a + old p k b) ∧
        ∀ (c : ℝ) (a : OldCore p k), ∃ t : OldCore p k,
          t.val.val = c • a.val.val ∧ old p k t = c • old p k a;
    CoreRead →
    let OX := ASDLinearization.SourceSpace S.measure S.order;
    let OY := ASDLinearization.TargetSpace S.measure S.order;
    ∀ (P : Submodule ℝ OX) (Q : Submodule ℝ OY),
      (P : Set OX) = closure (Set.range (old 1 S.order)) →
      (Q : Set OY) = closure (ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint S.order) →
      ∃ D : P →L[ℝ] Q, ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint S.order S.weight 0 P Q D ∧ D.IsFredholm ∧ D.index = 1;
  let DiskGate : Prop :=
    EndpointIndexContracts.Task0306.Input →
    ∀ (x : TargetSpectralPoint) (n : ℕ), 3 ≤ n → 0 < n →
      (∃ ell : ℕ, (n : ℝ) * (x.omega : ℝ) = (ell : ℝ)) →
      ∀ (d : ImmersedDisk (OrientedDoubleTwistEmbedding.actualRepresentative x.m))
        (S : ASDSetup.Raw.{0} d n (x.omega : ℝ)),
        S.GeometryConditions →
        ASDNormalConventions.PositiveNormalConvention S → AbelianBoundary S →
        ReductionEndCondition S.bundle S.normalReduction →
        ∀ (ρ₀ : Bool → ℝ) (φ₀ : ASDGeometry.Complement S.completion → ℝ),
          KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
            (withWeight S ρ₀ φ₀) (fun _ => True) →
          NoUnitCut S ∧
          ∃ ε : ℝ, 0 < ε ∧
            ∀ (δ : Bool → ℝ) (φ : ASDGeometry.Complement S.completion → ℝ),
              (∀ side : Bool, 0 < δ side ∧ δ side < ε) →
              KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
                (withWeight S δ φ) (fun _ => True) →
              BothCharges S → HighRead (withWeight S δ φ);
  DiskGate →
  ∀ m : ℕ, 2 ≤ m →
    (classicalSeifertGenus.{u} (OrientedDoubleTwistEmbedding.actualKnot m) = (1 : ℕ∞) ∧
    classicalSliceGenus.{u} (OrientedDoubleTwistEmbedding.actualKnot m) = (1 : ℕ∞) ∧
    Nat.ceil ((m : ℝ) / 87) ≤ properPositiveClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ∧
    properPositiveClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ≤ properClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ∧
    properClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ≤ geometricUnknottingNumber (OrientedDoubleTwistEmbedding.actualKnot m) ∧
    geometricUnknottingNumber (OrientedDoubleTwistEmbedding.actualKnot m) ≤ m) := by
  classical
  intro I NoUnitCut BothCharges HighRead DiskGate gate m hm
  rcases OriginalAllSixConclusionsReduceToOneZeroUniverseChargedEscape.all_six_conclusions_reduce_to_one_zero_universe_charged_escape.{u} m hm with
    hsix | ⟨D, _, hlt, a, ha, hfreq, hpos, _, _, d₀, _, hd₀, _,
      _, hν, hcompat, _, B, F₀, hpacket, hflat, hmargin, _⟩
  · exact hsix
  exfalso
  let x : SourceSpectralPoint := ⟨m,hm,a,ha⟩
  let freq : ℝ := a
  let ν := 21 * m * d₀
  let K := OrientedDoubleTwistEmbedding.actualRepresentative m
  let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
  obtain ⟨ρ, hρ, _, compactTrace⟩ :=
    OriginalEveryChosenZeroTraceSequenceHasALimitInTheSameClosedSaturatedTrace.every_chosen_zero_trace_sequence_has_a_limit_in_the_same_closed_saturated_trace.{0}
      m hm a ha hfreq d₀ hd₀ hmargin
  obtain ⟨hR,_,hdiag,hI,hcollar,_,hF₀,_,_,hin,hclass⟩ := hpacket.1
  obtain ⟨hex₀,hex₁⟩ :=
    both_flat_ends_have_their_exact_finite_closed_forms m hm (oldResidue m a)
      ha.1 ν hν (B true) F₀ hR hF₀ hclass
  have hcmp (e : Bool) : OriginalFlatSliceEstimate
      (ASDGeometry.endKnot (K := K) e) ν (bd e) 4 := by
    obtain ⟨T,Γ,g,f,point⟩ := all_points_from_collar (B e) hν hcompat (hcollar e)
    let _ : Group Γ := g
    let _ : Fintype Γ := f
    refine estimate_from_points (bd e) T Γ hν ?_ ?_
    · cases e
      · exact fun C _ => (hex₀ C).2
      · exact fun C hr => (hex₁ C hr).2
    · exact fun ρ' ψ hread q => point ρ' ψ hread q
  -- The trace theorem is universal in the setup of order four. Choose the
  -- signed seed now, before instantiating the uniform trace bound.
  let p := positiveDoublePointCount D
  obtain ⟨T₀,hT,hsurf,η,b,ηe,bEnd,Abar,A,gₘ,atlas,χ,href,
    hν',hg,hp,hr,hab,hk,hi,hcarr⟩ :=
    OriginalOnePrescribedDiskRetainsItsActualFluxPair.the_same_prescribed_boundary_carries_the_actual_pair
      m hm a ha ν (2*d₀) hν hcompat B hR hdiag hI hcollar D
  let Seed : ASDSetup.Raw.{0} D ν freq :=
    let G := CompletionGeometryAssembly.geometryData D
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{0} G
    let U : TopologicalSpace.Opens (Completion.Ambient D) := ⟨T₀, hT⟩
    let red := TrivialNormalReduction.trivialNormalReduction.{0} G U hsurf
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    let μ := ASDMetricVolumeConstruction.metricVolume G gₘ.metric
    let J := AdjointGeometryConstruction.geometry E
    let H := EndGeometryConstruction.endGeometry E
    let Dref := NativeAdjointConnectionConstruction.nativeAdjointConnection E J A
    let DE := NativeEndConnectionConstruction.nativeEndConnection E H A
    ⟨G, E, J, H, atlas, gₘ, μ, A, Dref, DE, 4, (fun _ => 1), (fun _ => 0),
      red, χ, η, Abar, bd⟩
  obtain ⟨hData, hKeep⟩ :=
    OriginalTheNativeDiagonalSourceHasBothItsFirstColumnAndItsActualReduction.the_native_diagonal_source_has_both_its_first_column_and_its_actual_reduction.{0}
      D T₀ hT hsurf η b freq bd ηe bEnd Abar A href
  obtain ⟨R, hFib, hN, _hAdj, hgR, hpR, hrR, hfR, _hFlat,
    hbR, _ho, _hw, _hd, hμ, _hcut, hAtlas, hσ, _hSurfaceOrientation, _hComplement,
    hNorm, hHerm, hReal, hTower, hTopology, hFiber, hComplex, hVector,
    hDeterminant, hOuter, hInner, _hAmbientOrientation, hC,
    _hSurfaceMetrics, _hNormalConnections, hProjection, _hAction, _hRange,
    _hReduced, _hAmbientValue, hReferenceValue, _hEtaValue, hMetricValue,
    hComplementOrientation, _hHodge, _hLocalLift, _hWeight⟩ :=
    OriginalASDMeasuredSourceRetainsItsActualOrientedReference.the_measured_source_retains_its_actual_oriented_reference.{0}
      Seed hg hp hr
  obtain ⟨_hPoint, hi', hkseed, hRest⟩ :=
    OriginalASDTheMeasuredRawReferenceRetainsItsActualCharge.the_measured_raw_reference_retains_its_actual_charge.{0}
      Seed R hFib hgR hμ hAtlas hNorm hHerm hReal hTower hTopology hFiber hComplex
      hVector hReferenceValue hMetricValue hComplementOrientation

  obtain ⟨_,_,_,_,F,F',hr₀,hr₁,_,hk',_,hmaps⟩ := hRest
  have hκ := hk'.trans hk
  have hres := measured_residue Seed R hFib hN hNorm hHerm hProjection
  have hpair := read_both Seed R hFib hN hAtlas hC hσ hgR hν' F F'
    (fun q => (hmaps q).1) hres hcarr hr₀ hr₁ hκ
  obtain ⟨hdataR, hkeepsR, hsplitR, _⟩ :=
    transport_on_fixed_frames Seed R hFib hN hAtlas hNorm hHerm hReal hTower hTopology
      hFiber hComplex hVector hDeterminant hOuter hInner hProjection hReferenceValue
      hData hKeep
  have hiR := hi'.mpr hi
  have hkR := hkseed.trans hk
  have haR : EndpointIndexContracts.AbelianBoundary R := by
    unfold EndpointIndexContracts.AbelianBoundary
    rw [hbR]
    exact hab
  obtain ⟨H', D', hchoices⟩ :=
    OriginalOneChargedDiagonalSplitAdmitsEveryPositiveOrderAndWeight.one_charged_diagonal_split_admits_every_positive_order_and_weight
      R p bd hν' hbR hgR hpR haR hfR hrR hiR hkR hdataR hkeepsR
  let V : ASDSetup.Raw.{0} D ν freq := { R with endGeometry := H', nativeEnd := D' }
  let W : ASDSetup.Raw.{0} D ν freq := { V with order := 5 }
  let δ : Bool → ℝ := fun _ => 1
  obtain ⟨weight, hchosen⟩ := hchoices 5 le_rfl δ (fun _ => zero_lt_one)
  let T := EndpointIndexContracts.withWeight W δ weight
  obtain ⟨hgT, hpT, _, hrT, haT, hfT,
    hsT, heT, hmT, _, _, _, _, _, hpde,
    _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, hk4, hbd, _, _, hkT,
    hdata, hkeeps, _⟩ := hchosen
  have hpairT : TwoReads T := hpair
  obtain ⟨Line, split, hline, hpr⟩ := hsplitR
  obtain ⟨B₀, b₀, j₀, hj₀, hB, hCurv, _⟩ :=
    OriginalOnePhysicalCartanPrimitiveEntersTheActualSolutionAndTheSameWeightedRay.one_physical_cartan_primitive_enters_the_actual_solution_and_the_same_weighted_ray.{0}
      T hν' hgT hmT hpde hk4 haT hkeeps Line split hline hpr
  let S₀ : ASDSetup.Raw.{0} D ν freq := { T with order := 4 }
  obtain ⟨hG,hM,hn,hflatS,hF,hadm,_,_,hseq,_⟩ :=
    every_high_diagonal_seed_has_its_own_compact_original_order_four_solution_quotient.{0}
      (d := D) (ν := ν) (freq := freq) (positiveDoublePointCount D)
      bd ρ hρ (fun S => by
        let _ := S.completion.ambientCharts
        let _ := S.completion.ambientManifold
        let _ : MeasurableSpace (NativeP S) := borel _
        intro hbdS hGS hMeasured hNormal hFrames horder href
        refine compactTrace S hGS hMeasured hNormal (hflat S hbdS) hFrames horder
          (positiveDoublePointCount D) hlt.le href B F₀ hbdS hR hF₀ hin hclass ?_
        simp only [hbdS]
        exact hpacket.2) hcmp T hbd hgT hpT hfT hsT heT hkT
  obtain ⟨hno,ε,hε,hi⟩ :=
    same_raw_one_threshold.{0} I gate x.toOriginalNumerical d₀ hd₀ hcompat
      D T hpT haT hrT hG hF
  have hbd₀ : S₀.boundary = bd := hbd
  have hne : Nonempty (ASDGeometry.Complement S₀.completion) := by
    obtain ⟨_,_,c,_⟩ :=
      original_b2238_regions_supply_their_actual_uncut_b2481_reads S₀ hG
    obtain ⟨p⟩ := KnotHolonomy.Family.KnotComplement.complement_nonempty
      (ASDGeometry.endKnot (K := K) false)
    exact ⟨(c false (p,⟨2,by change (1:ℝ) < 2; norm_num⟩)).val⟩
  obtain ⟨hcover,_,hinner,hdet,_⟩ := hdata
  rw [hB] at hCurv
  refine the_order_four_setup_cannot_carry_the_actual_index_threshold
    S₀ hG rfl hadm.unperturbed hseq hM hno hne hn (2*d₀) 1 hν hcompat hpos
    x.toOriginalNumerical.omega.property.2 hflatS ?_ ?_
    ε hε (fun l φ hl hε' hg hw => hi l φ hl hε' hg hw hpairT)
    Line split hpr ?_ j₀ ?_ b₀ hCurv (fun p => (hj₀ p).1)
    hcover hinner hdet hline
  · rw [hbd₀]
    intro e
    obtain ⟨β,r,hβ,hr,_,hcol⟩ := hcollar e
    exact ⟨β,r,hβ,hr,hcol⟩
  · rw [hbd₀]
    exact hdiag
  · intro s hs q v
    have hsec := funext fun y : ASDGeometry.Complement S₀.completion =>
      hline y.val (s y)
    have hleft := congrArg
      (fun t : ASDConfiguration.Section S₀.bundle => S₀.reference.val.val t q v) hsec
    exact hleft.trans (((hkeeps s hs).2 q v).trans
      (hline q.val (S₀.reference.val.val s q v)).symm)
  · intro q w
    let _ : NormedAddCommGroup (S₀.bundle.Fiber q) :=
      ASDSectors.FramedSU2Bundle.normedFiber S₀.bundle q
    let _ : InnerProductSpace ℂ (S₀.bundle.Fiber q) :=
      ASDSectors.FramedSU2Bundle.hermitianFiber S₀.bundle q
    exact ((hj₀ q).2 w).trans (congrArg
      (fun u : S₀.bundle.Fiber q => Complex.I • ((2 : ℂ) • u - w))
      (hline q.val w).symm)

private theorem checkedExpected :
  ∀ (_I : EndpointIndexContracts.Task0306.Input),
  let NoUnitCut {K : Representative} {disk : ImmersedDisk K} {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{0} disk n omega) : Prop :=
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    let g := S.metricData.metric;
    let μ := S.measure;
    let V₂ := EuclideanSpace ℝ (Fin 6);
    let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
    let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
    let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair (by intro i; fin_cases i <;> rfl);
    let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm;
    (¬ ∃ (Γ : ℕ → F)
      (liftΓ : ℕ → Completion.Surface disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ)
      (h : P → V₂)
      (Y : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q)
      (u : ℕ → P → V₂)
      (D : ℕ → P → ℝ),
      (∀ m, CovariantSobolev.SmoothTensor ℝ (tensor (Γ m))) ∧
      (∀ m s, ContDiffOn ℝ ∞ (liftΓ m s)
        (ASDGeometry.uniformizingSource G n (S.atlas.charts s).chart)) ∧
      (∀ m s, let C := (S.atlas.charts s).chart
        ∀ y : ASDAdjoint.OffAxisSource n C, ∀ v : Fin 2 → Model 4,
          liftΓ m s y.val v = Γ m (ASDAdjoint.coverPoint n C y)
            (fun j => ASDAdjoint.coverTangent n C y (v j))) ∧
      (∀ m (side : Bool) (p : UnitS3 × Completion.PositiveTime),
        7 / 4 < p.2.val → ∀ q : P,
          q.val = ASDGeometry.openEndMap (d := disk) side p → Γ m q = 0) ∧
      (∀ m s (side : Bool) (p : UnitS3 × Completion.PositiveTime),
        7 / 4 < p.2.val →
        let C := (S.atlas.charts s).chart
        ∀ z ∈ ASDGeometry.uniformizingSource G n C,
          ASDGeometry.uniformizingMap G n C z = ASDGeometry.openEndMap (d := disk) side p →
            liftΓ m s z = 0) ∧
      (∀ q i j, g.tensor q (Y q i) (Y q j) = if i = j then 1 else 0) ∧
      (∀ q, 0 < ASDGeometry.orientationForm G q (Y q)) ∧
      (∀ m, MemLp (u m) 2 μ) ∧
      MemLp h 2 μ ∧
      Tendsto (fun m => ∫ q, ‖u m q - h q‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun m => ∫ q, inner ℝ (u m q) (J (u m q)) ∂μ)
        atTop (𝓝 1) ∧
      (∀ m, ∀ᵐ q ∂μ,
        let α := fun p => Complex.ofRealCLM.compContinuousAlternatingMap (Γ m p)
        let c := chartAt (Model 4) q
        let t := extChartAt (𝓡 4) q
        let L : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t.symm y) :=
          fun y => mfderivWithin (𝓡 4) (𝓡 4) t.symm (Set.range (⇑(𝓡 4))) y
        let a₀ : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ :=
          fun y => (α (t.symm y)).compContinuousLinearMap (L y)
        let f := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (Y q j) : Model 4)
        ∃ E₀ : Fin 4 → TangentSpace (𝓡 4) q,
        (∀ i j, S.metricData.metric.tensor q (E₀ i) (E₀ j) = if i = j then 1 else 0) ∧
        let e₀ := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E₀ j) : Model 4)
        let z := c q
        let V := EuclideanSpace ℝ (Fin 3)
        let six : V → V → EuclideanSpace ℝ (Fin 6) := fun u v =>
          WithLp.toLp 2 ![u 0,u 1,u 2,v 0,v 1,v 2]
        (∃ (U : Set (Model 4)) (l : (Model 4) → ℝ) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
          (B : (Model 4) → (Model 4) [⋀^Fin 1]→L[ℝ] ℂ)
          (d ρ σ : ℝ) (A B₀ C : V) (W : Fin 4 → ℝ),
        IsOpen U ∧ z ∈ U ∧
        ContDiffOn ℝ ∞ l U ∧ ContDiffOn ℝ ∞ Z U ∧ ContDiffOn ℝ ∞ B U ∧
        let a := (fun y => l y • (Z y - extDeriv B y)) + extDeriv (fun y => l y • B y)
        a₀ =ᶠ[𝓝 z] a ∧
        l z = d ∧
        fderiv ℝ l z (f 0) = -(σ * ρ) ∧
        (∀ i : Fin 3, fderiv ℝ l z (f i.succ) = 0) ∧
        (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
        (∀ i : Fin 3,
          ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
        (∀ i : Fin 3, B z ![f i.succ] = (B₀ i : ℂ)) ∧
        (∀ i : Fin 3,
          ![extDeriv B z ![f 2,f 3],extDeriv B z ![f 3,f 1],
            extDeriv B z ![f 1,f 2]] i = (C i : ℂ)) ∧
        (∀ j : Fin 4,
          ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
            extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
        σ ^ 2 = 1 ∧
        u m q = six (d • A - (σ * ρ) • B₀) (d • A) ∧
        2 * (d ^ 2 * (∑ j : Fin 4, (W j) ^ 2) + ‖ρ • (A - C)‖ ^ 2) ≤ D m q) ∨
        (∃ (U : Set (Model 4)) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
          (A : V) (W : Fin 4 → ℝ),
        IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ ∞ Z U ∧ a₀ =ᶠ[𝓝 z] Z ∧
        (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
        (∀ i : Fin 3,
          ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
        (∀ j : Fin 4,
          ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
            extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
        u m q = six A A ∧
        2 * (∑ j : Fin 4, (W j) ^ 2) ≤ D m q)) ∧
      (∀ m, Integrable (D m) μ) ∧
      Tendsto (fun m => ∫ q, D m q ∂μ) atTop (𝓝 0));
  let BothCharges {K : Representative} {disk : ImmersedDisk K} {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{0} disk n omega) : Prop :=
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∃ F : ASDClosedGraph.TwoForm S.bundle,
      ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F ∧
      (∫ q, ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric F q ∂S.measure)
        = 4 * (positiveDoublePointCount disk : ℝ) * omega^2 ∧
      ∀ Ω : SurfaceCurvature S.completion, AxisCurvatureRelation S F Ω →
        fullSurfaceMonopoleIntegral S.completion Ω =
          -8 * (positiveDoublePointCount disk : ℝ) * omega;
  let HighRead {K : Representative} {disk : ImmersedDisk K} {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{0} disk n omega) : Prop :=
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    let OldCore := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint;
    let old := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint;
    let CoreRead : Prop :=
      (∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p), CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
        ∀ j : ℕ, AEStronglyMeasurable (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
          S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j) S.measure) ∧
      ∀ (p k : ℕ),
        (∀ a b : OldCore p k, ∃ t : OldCore p k,
          t.val.val = a.val.val + b.val.val ∧ old p k t = old p k a + old p k b) ∧
        ∀ (c : ℝ) (a : OldCore p k), ∃ t : OldCore p k,
          t.val.val = c • a.val.val ∧ old p k t = c • old p k a;
    CoreRead →
    let OX := ASDLinearization.SourceSpace S.measure S.order;
    let OY := ASDLinearization.TargetSpace S.measure S.order;
    ∀ (P : Submodule ℝ OX) (Q : Submodule ℝ OY),
      (P : Set OX) = closure (Set.range (old 1 S.order)) →
      (Q : Set OY) = closure (ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint S.order) →
      ∃ D : P →L[ℝ] Q, ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint S.order S.weight 0 P Q D ∧ D.IsFredholm ∧ D.index = 1;
  let DiskGate : Prop :=
    EndpointIndexContracts.Task0306.Input →
    ∀ (x : TargetSpectralPoint) (n : ℕ), 3 ≤ n → 0 < n →
      (∃ ell : ℕ, (n : ℝ) * (x.omega : ℝ) = (ell : ℝ)) →
      ∀ (d : ImmersedDisk (OrientedDoubleTwistEmbedding.actualRepresentative x.m))
        (S : ASDSetup.Raw.{0} d n (x.omega : ℝ)),
        S.GeometryConditions →
        ASDNormalConventions.PositiveNormalConvention S → AbelianBoundary S →
        ReductionEndCondition S.bundle S.normalReduction →
        ∀ (ρ₀ : Bool → ℝ) (φ₀ : ASDGeometry.Complement S.completion → ℝ),
          KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
            (withWeight S ρ₀ φ₀) (fun _ => True) →
          NoUnitCut S ∧
          ∃ ε : ℝ, 0 < ε ∧
            ∀ (δ : Bool → ℝ) (φ : ASDGeometry.Complement S.completion → ℝ),
              (∀ side : Bool, 0 < δ side ∧ δ side < ε) →
              KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
                (withWeight S δ φ) (fun _ => True) →
              BothCharges S → HighRead (withWeight S δ φ);
  DiskGate →
  ∀ m : ℕ, 2 ≤ m →
    (classicalSeifertGenus.{u} (OrientedDoubleTwistEmbedding.actualKnot m) = (1 : ℕ∞) ∧
    classicalSliceGenus.{u} (OrientedDoubleTwistEmbedding.actualKnot m) = (1 : ℕ∞) ∧
    Nat.ceil ((m : ℝ) / 87) ≤ properPositiveClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ∧
    properPositiveClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ≤ properClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ∧
    properClaspNumber (OrientedDoubleTwistEmbedding.actualKnot m) ≤ geometricUnknottingNumber (OrientedDoubleTwistEmbedding.actualKnot m) ∧
    geometricUnknottingNumber (OrientedDoubleTwistEmbedding.actualKnot m) ≤ m) := all_six_after_the_original_disk_gate.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualAxisGaugeCompletesBothEndsIndependent
