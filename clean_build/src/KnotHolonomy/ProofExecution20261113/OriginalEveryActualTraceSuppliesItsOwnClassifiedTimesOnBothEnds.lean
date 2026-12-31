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

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryActualTraceSuppliesItsOwnClassifiedTimesOnBothEnds

universe u

open private common_band_time_with_baseline from
  KnotHolonomy.ProofExecution20261113.OriginalClassifiedChargedEscapeHasSmallCommonTimesInEveryFarBand

/-- Every prescribed full zero trace already has the simultaneous physical band tests. -/
theorem every_actual_trace_supplies_its_own_classified_times_on_both_ends :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {ω₀ : ℝ}
    (S : ASDSetup.Raw.{u} d ν ω₀),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    ActualSourceFrameReads S →
    ∀ (B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e)) (F₀ : FlatConnection K),
    let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
    S.boundary = bd →
    (∀ A : FlatConnection unknotRepresentative,
      MemLp (fun p => formRows ν A.val p - formRows ν (B false).val p) 2 (patchedConeMeasure unknotRepresentative (ν : ℝ)) →
      ∃ g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge unknotRepresentative, KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g (B false).val = A.val) →
    (∀ A : FlatConnection K,
      MemLp (fun p => formRows ν A.val p - formRows ν (B true).val p) 2 (patchedConeMeasure K (ν : ℝ)) →
      ∃ (J : FlatConnection K) (g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge K),
        (J = B true ∨ J = F₀) ∧ KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g J.val = A.val) →
    ∀ (P : CobordismPerturbations.Data K) (V : ∀ e, SmoothGradientOutput ν (P.family e))
      (γ : ℝ) (ε C M L B₁ : Bool → ℝ) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S)
      (b : Coefficients),
    let path := fun e t => P.cutoff e t • P.fixed e + P.bump e t • P.transition e
    smallSelection γ path ε C M L B₁ →
    ∀ (x : ℕ → S.Configuration) (a : ℕ → ℕ → ActualCore S)
      (z : ℕ → ℕ → EquationSpace S) (F W : ℕ → ℕ → ASDClosedGraph.TwoForm S.bundle),
      (∀ j, actualFullZeroTrace S P.family V path γ ε C M L B₁ Ω b (x j) (a j) (z j) (F j) (W j)) →
    ∃ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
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
              cost false t (U false) + cost true t (U true) < η := by
  intro K d ν ω₀ S
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  intro hDeg hG hNormal hFlat hFrames B F₀ bd hbd hin hout P V γ ε C M L B₁ Ω b
    path hsel x a₁ z F W htrace
  have hbE (e : Bool) : S.boundary e = (B e).val := congrFun hbd e
  obtain ⟨c, _, hc, _⟩ := actual_uncut_gradient_coordinates_preserve_the_same_native_measure S hG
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
    S hG hNormal hFlat hFrames bd hbd (a₁ j n) R₁ Acore (F j n) hProto c hc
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
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {ω₀ : ℝ}
    (S : ASDSetup.Raw.{u} d ν ω₀),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    ActualSourceFrameReads S →
    ∀ (B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e)) (F₀ : FlatConnection K),
    let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
    S.boundary = bd →
    (∀ A : FlatConnection unknotRepresentative,
      MemLp (fun p => formRows ν A.val p - formRows ν (B false).val p) 2 (patchedConeMeasure unknotRepresentative (ν : ℝ)) →
      ∃ g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge unknotRepresentative, KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g (B false).val = A.val) →
    (∀ A : FlatConnection K,
      MemLp (fun p => formRows ν A.val p - formRows ν (B true).val p) 2 (patchedConeMeasure K (ν : ℝ)) →
      ∃ (J : FlatConnection K) (g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge K),
        (J = B true ∨ J = F₀) ∧ KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g J.val = A.val) →
    ∀ (P : CobordismPerturbations.Data K) (V : ∀ e, SmoothGradientOutput ν (P.family e))
      (γ : ℝ) (ε C M L B₁ : Bool → ℝ) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S)
      (b : Coefficients),
    let path := fun e t => P.cutoff e t • P.fixed e + P.bump e t • P.transition e
    smallSelection γ path ε C M L B₁ →
    ∀ (x : ℕ → S.Configuration) (a : ℕ → ℕ → ActualCore S)
      (z : ℕ → ℕ → EquationSpace S) (F W : ℕ → ℕ → ASDClosedGraph.TwoForm S.bundle),
      (∀ j, actualFullZeroTrace S P.family V path γ ε C M L B₁ Ω b (x j) (a j) (z j) (F j) (W j)) →
    ∃ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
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
              cost false t (U false) + cost true t (U true) < η := every_actual_trace_supplies_its_own_classified_times_on_both_ends.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryActualTraceSuppliesItsOwnClassifiedTimesOnBothEnds
