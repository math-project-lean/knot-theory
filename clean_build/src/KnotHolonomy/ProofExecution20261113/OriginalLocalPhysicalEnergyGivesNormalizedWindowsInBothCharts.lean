import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryAndCenteredCoverGaugesReadOneActualPhysicalSequence
import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryLocalCurvatureSuppliesTheSamePhysicalFrame
import KnotHolonomy.ProofExecution20261113.OriginalCenteredSequencesUseOnlyTheirLocalPhysicalEnergyAndVanishing

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace traceNormal metricDelta)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow actualAd matrixRead)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues nativePairRead positiveProjectedPair)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Curvature)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalWeakCurvatureKeepsItsActualWeightedEnergy (actualWeakBallCurvatureEnergy)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy (protectedCurvatureDensity)

open OriginalMovedRescalingCombinesItsActualMetricAndForcing (nativeChristoffel)

open KnotHolonomy.ProofExecution20261113.OriginalGoodBallCoulombHasItsSameHolderFields
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (fieldColor derivativeColor)
open OriginalPhysicalCoulombHasItsSameLocalW16 (lebesgueWeakJet)
open OriginalCoulombGaugeSuppliesItsActualLocalW16 (Graph6)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau (nativeObservedEnergyDensity)
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 1400000
set_option maxHeartbeats 36000000
open OriginalOrdinaryAndCenteredCoverGaugesReadOneActualPhysicalSequence
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy hiding V
open B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open scoped Matrix Matrix.Norms.Elementwise MatrixOrder
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 7500000
set_option backward.isDefEq.respectTransparency false
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open KnotHolonomy.Dots.Development.ManifoldConnections
open OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows
open OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows.MeasureSupport
open KnotHolonomy.Dots.Development.SingularAnalysis
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 38000000
open KnotHolonomy.ProofExecution20261113.OriginalOrdinaryPhysicalRowsKeepOneActualFrameForTheEntireSequence
open KnotHolonomy.ProofExecution20261113.OriginalCenteredPhysicalRowsRetainOneMetricAndEveryDeckBoundOfTheirSequence
open KnotHolonomy.ProofExecution20261113.OriginalSubcriticalPhysicalDeckAndOrdinaryChartsHaveTheirActualCommonGaugeSubsequence
open OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint (SameFullPhysicalInput)
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open OriginalOrdinaryLocalCurvatureSuppliesTheSamePhysicalFrame
open OriginalCenteredSequencesUseOnlyTheirLocalPhysicalEnergyAndVanishing

namespace KnotHolonomy.ProofExecution20261113.OriginalLocalPhysicalEnergyGivesNormalizedWindowsInBothCharts

universe u

private theorem axis_fixed (ν : ℕ) (c : Model 4) (hc : ASDGeometry.normalProjection c = 0) :
    ASDGeometry.normalUniformizingCoordinates ν c = c := by
  have hz := (original_normal_projection_zero_iff c).mp hc
  have hZero : NormalCone.coverMap ν (0 : Model 2) = 0 :=
    norm_eq_zero.mp (by rw [NormalCone.coverMap_norm, norm_zero])
  rw [ASDGeometry.normalUniformizingCoordinates, hc, hZero, map_zero, add_zero]
  ext i
  fin_cases i <;>
    simp [ASDGeometry.tangentialProjection, EuclideanSpace.inner_single_left, hz.1, hz.2]

private theorem closedAxisWindow (c : Model 4) (U : Set (Model 4))
    (hu : U ∈ 𝓝 c) :
    ∃ R : ℝ, 0 < R ∧ R < Real.pi ∧ Metric.closedBall c R ⊆ U := by
  obtain ⟨b,hb,hbU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
  let R := min b (Real.pi / 2)
  have hR : 0 < R := lt_min hb (half_pos Real.pi_pos)
  have hπ : R < Real.pi := (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos)
  have hRU : Metric.closedBall c R ⊆ U :=
    (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hbU
  exact ⟨R,hR,hπ,hRU⟩

theorem local_energy_and_vanishing_give_normalized_windows_for_the_same_ordinary_and_centered_rows :
  ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V),
    letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
    ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (δ C₀ E₁ Q C₃ C₆ C_sec : ℝ),
      actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
      0 < δ ∧ 0 < C₀ ∧ 0 < E₁ ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < C_sec ∧
    ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let V := ASDAdjoint.AdjointModel
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    let P := ASDGeometry.Complement G
    let μ := S.measure
    let plus := ASDClosedGraph.selfDualPart E S.metricData.metric
    ∀ (hG : S.GeometryConditions), 0 < ν →
    ∀ Ω : Set (Completion.Ambient disk), IsOpen Ω →
      let Ω₀ := {q : P | q.val ∈ Ω}
      ∀ (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm E)
        (f : ℕ → Lp ActualReadVector 2 μ) (E₀ : ℝ),
        0 ≤ E₀ → E₀ < 4 * Real.pi^2 →
        (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
        (∀ n, (fun q => f n q) =ᵐ[μ] readOriginalFullCurvature S (F n)) →
        (∀ n, ∀ Q ⊆ Ω₀, (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ) ≤ E₀) →
        (∀ n, ∀ᵐ q ∂μ, q ∈ Ω₀ → readOriginalFullCurvature S (plus (F n)) q = 0) →
        (∀ n, ∀ Q ⊆ Ω₀, (ν : ℝ) * (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ) ≤ E₀) →
      (∀ a : ASDGeometry.Complement G, a ∈ Ω₀ →
      let χ := extChartAt (𝓡 4) a
      let T := trivializationAt V (ASDAdjoint.Fiber E) a
      let U := χ.target ∩ (χ.symm ⁻¹' T.baseSet)
        let e := S4StereographicMetric.basis
        let b := ASDDomains.coefficientBasis
        let c := χ a
        ∃ (R sgn₀ : ℝ) (g : Model 4 → Matrix (Fin 4) (Fin 4) ℝ)
          (r : Fin 4 → Model 4 → V)
          (h : ℕ → ASDAdjoint.CovariantTensor E 1) (k : ℕ → ASDAdjoint.CovariantTensor E 2)
          (Fref : ℕ → ASDClosedGraph.TwoForm E),
          let K := Metric.closedBall c R
          let O := Metric.ball c R
          let A := fun n (j : Fin 4) (z : Model 4) =>
            r j z + ∑ l, CovariantWeakSobolev.tensorCoefficient V b (h n) a ![j] l z • b l
          let D := fun n (i j : Fin 4) (z : Model 4) =>
            fderiv ℝ (r j) z (e i) +
              ∑ l, CovariantWeakSobolev.weakPartialCoefficient V S.metricData.metric S.nativeAdjoint.val b
                (h n) (k n) a i ![j] l z • b l
          0 < R ∧ K ⊆ U ∧ MapsTo χ.symm K Ω₀ ∧ (sgn₀ = 1 ∨ sgn₀ = -1) ∧
          Measurable g ∧ (∀ z, (g z).PosDef) ∧
          (∀ i j, ContDiffOn ℝ ∞ (fun z => g z i j) χ.target) ∧
          (∀ z ∈ χ.target, g z = ASDGeometry.chartMetricGram G S.metricData.metric a z) ∧
          (∀ i, ContDiffOn ℝ ∞ (r i) U) ∧
          (∀ z ∈ U, ∀ i (m l : Fin ASDDomains.coefficientDimension),
            b.repr (originalModelCommutatorBilinear (r i z) (b l)) m =
              CovariantWeakSobolev.connectionCoefficient V S.nativeAdjoint.val b a i m l z) ∧
          (∀ n, ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric S.measure
             S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) (x n) (h n) ∧
            CovariantWeakSobolev.WeakCovariantDerivative V S.metricData.metric S.nativeAdjoint.val b
              (h n) (k n) ∧
            ASDClosedGraph.CurvatureRepresents E S.reference.val.val (Fref n) ∧
            ASDClosedGraph.WeakCurvatureIdentity E S.measure (h n) (k n) (Fref n) (F n)) ∧
          SameFullPhysicalInput S x F hG (.inl a) R sgn₀ g A D ∧
          SameOriginalChartRows S x (.inl a) R A ∧
          SameNormalizedPhysicalWindows m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec 1 0 sgn₀ c K O g A D) ∧
      ∀ s : Completion.Surface disk, Completion.surfaceMap disk s ∈ Ω →
        let e := S4StereographicMetric.basis
        let C := S.atlas.charts s
        let c := C.chart.chart.symm (Completion.surfaceMap disk s)
        let U := ASDGeometry.uniformizingSource G ν C.chart
        let gC := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s)
        let gram := CovariantSobolev.metricGram gC
        ∃ R : ℝ, 0 < R ∧ R < Real.pi ∧ ASDGeometry.normalProjection c = 0 ∧
          Metric.closedBall c R ⊆ U ∧
          {p : P | p.val ∈ C.chart.chart.target ∧ dist (C.chart.chart.symm p.val) c < R} ⊆ Ω₀ ∧
          let K₀ := Metric.closedBall c (R / 2)
          let O := Metric.ball c (R / 2)
          ∃ (sgn₀ : ℝ) (A : ℕ → Fin 4 → Model 4 → V) (D : ℕ → Fin 4 → Fin 4 → Model 4 → V),
          (sgn₀ = 1 ∨ sgn₀ = -1) ∧
          (∀ n : ℕ,
            ∃ (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
              (Fref : ASDClosedGraph.TwoForm E)
              (BC : Model 4 → Model 4 →L[ℝ] V →L[ℝ] V)
              (L : (V →L[ℝ] V) →L[ℝ] V),
              let Γ := originalCoverChristoffelLinear gC
              let r := fun i z => L (BC z (e i))
              let h := originalActualOffAxisCoverTensor E J C 1 a
              let k := originalActualOffAxisCoverTensor E J C 2 da
              let Ar : Fin 4 → Model 4 → V := fun i z => r i z + h z ![e i]
              let Dr : Fin 4 → Fin 4 → Model 4 → V := fun i j z =>
                fderiv ℝ (r j) z (e i) + k z ![e i,e j] - BC z (e i) (h z ![e j]) +
                  ∑ l : Fin 4, (Γ z (e i) (e j)).ofLp l • h z ![e l]
              ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric S.measure
                S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) (x n) a ∧
              CovariantWeakSobolev.WeakCovariantDerivative V S.metricData.metric S.nativeAdjoint.val
                ASDDomains.coefficientBasis a da ∧
              ASDClosedGraph.CurvatureRepresents E S.reference.val.val Fref ∧
              ASDClosedGraph.WeakCurvatureIdentity E S.measure a da Fref (F n) ∧
              ASDAdjoint.CoverConnectionCondition E C J S.reference.val.val S.nativeAdjoint BC ∧
              Function.LeftInverse L originalModelCommutatorBilinear ∧
              (∀ i z, z ∈ Metric.ball c R → originalModelCommutatorBilinear (r i z) = BC z (e i)) ∧
              A n = Ar ∧ D n = Dr) ∧
          SameFullPhysicalInput S x F hG (.inr s) (R / 2) sgn₀ gram A D ∧
          SameOriginalChartRows S x (.inr s) (R / 2) A ∧
          SameNormalizedPhysicalWindows m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec ν C.ell sgn₀ c K₀ O gram A D := by
  intro m basisColor
  have witnesses :=
    each_subcritical_physical_chart_keeps_one_signed_normalization_and_its_actual_fixed_ball_curvature_and_holder_limits m basisColor
  refine Exists.elim witnesses (fun X remaining0 => ?_)
  refine Exists.elim remaining0 (fun tr remaining1 => ?_)
  refine Exists.elim remaining1 (fun δ remaining2 => ?_)
  refine Exists.elim remaining2 (fun C₀ remaining3 => ?_)
  refine Exists.elim remaining3 (fun E₁ remaining4 => ?_)
  refine Exists.elim remaining4 (fun Q remaining5 => ?_)
  refine Exists.elim remaining5 (fun C₃ remaining6 => ?_)
  refine Exists.elim remaining6 (fun C₆ remaining7 => ?_)
  refine Exists.elim remaining7 (fun C_sec data => ?_)
  have constants := data.2.2.2
  have bounds := constants.2.2.2.2
  have windows := bounds.2.2.2
  refine ⟨X, tr, δ, C₀, E₁, Q, C₃, C₆, C_sec,
    data.1, data.2.1, data.2.2.1, constants.1, constants.2.1, constants.2.2.1,
    constants.2.2.2.1, bounds.1, bounds.2.1, bounds.2.2.1, ?_⟩
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro P μ plus hG hν Ω hΩ Ω₀ x F f E₀ hE hsmall hx hf hmass hself hweighted
  have hΩ₀ : IsOpen Ω₀ := hΩ.preimage (continuous_subtype_val : Continuous (fun p : P => p.val))
  refine And.intro ?_ ?_
  · intro a ha χ T U e b c
    have frameWitnesses :=
      the_local_curvature_and_zero_self_dual_readings_supply_the_same_completed_ordinary_frame
        S hG Ω₀ hΩ₀ a ha x F f E₀ hE hsmall hx hf hmass hself
    refine Exists.elim frameWitnesses (fun R frameTail0 => ?_)
    refine Exists.elim frameTail0 (fun sgn₀ frameTail1 => ?_)
    refine Exists.elim frameTail1 (fun g frameTail2 => ?_)
    refine Exists.elim frameTail2 (fun r frameTail3 => ?_)
    refine Exists.elim frameTail3 (fun h frameTail4 => ?_)
    refine Exists.elim frameTail4 (fun k frameTail5 => ?_)
    refine Exists.elim frameTail5 (fun Fref ordinary => ?_)
    refine ⟨R, sgn₀, g, r, h, k, Fref, ?_⟩
    intro K O A D
    have sign := ordinary.2.2.2
    have metricData := sign.2
    have reference := metricData.2.2.2.2
    have inputs := reference.2.2.2
    have affine := inputs.2.2
    have energy := affine.2.2.2
    refine ⟨ordinary.1, ordinary.2.1, ordinary.2.2.1, sign.1,
      metricData.1, metricData.2.1, metricData.2.2.1, metricData.2.2.2.1,
      reference.1, reference.2.1, reference.2.2.1, inputs.1, inputs.2.1, ?_⟩
    have hKχ : K ⊆ χ.target := ordinary.2.1.trans inter_subset_left
    have hOK : O ⊆ K := Metric.ball_subset_closedBall
    have hgs := metricData.2.2.1
    have projection := energy.2.2.2
    have step := windows 1 0 sgn₀ c K O O g A D E₀
      (isCompact_closedBall _ _) Metric.isOpen_ball Metric.isOpen_ball
      (Subset.refl O) hOK (Metric.mem_ball_self ordinary.1) sign.1 metricData.1
      (fun i j => (hgs i j).continuousOn.mono hKχ)
      (fun i j => (hgs i j).mono (hOK.trans hKχ)) (fun z _ => metricData.2.1 z)
      affine.1 affine.2.1 (Or.inl ⟨rfl, rfl⟩) energy.1 hE energy.2.1 hsmall
    set_option backward.isDefEq.respectTransparency true in
    have winOrd := step (by
      intro L P' g' hdet heq hnorm
      refine ⟨0, le_rfl, ?_⟩
      with_reducible_and_instances exact projection L hdet heq hnorm)
    unfold SameNormalizedPhysicalWindows
    set_option backward.isDefEq.respectTransparency true in
    with_reducible_and_instances exact winOrd
  intro s hs e C c U gC gram
  have hsource : c ∈ C.chart.chart.source :=
    C.chart.chart.map_target (S.atlas.covers_surface s)
  have himage : C.chart.chart c = Completion.surfaceMap disk s :=
    C.chart.chart.right_inv (S.atlas.covers_surface s)
  have hc : ASDGeometry.normalProjection c = 0 :=
    (original_normal_projection_zero_iff c).2 ((C.chart.surface_iff c hsource).1 ⟨s,himage.symm⟩)
  have hcU : c ∈ U := by
    change ASDGeometry.normalUniformizingCoordinates ν c ∈ C.chart.chart.source
    rw [axis_fixed ν c hc]
    exact hsource
  have hu : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C.chart
  have hcont : ContinuousAt C.chart.chart c :=
    C.chart.chart.continuousOn.continuousAt (C.chart.chart.open_source.mem_nhds hsource)
  have htarget : C.chart.chart c ∈ Ω := by rw [himage]; exact hs
  have hlocal : U ∩ C.chart.chart ⁻¹' Ω ∈ 𝓝 c :=
    inter_mem (hu.mem_nhds hcU) (hcont.preimage_mem_nhds (hΩ.mem_nhds htarget))
  obtain ⟨R, hR, hπ, hclosed⟩ := closedAxisWindow c _ hlocal
  have hU : Metric.closedBall c R ⊆ U := hclosed.trans inter_subset_left
  let W := {p : P | p.val ∈ C.chart.chart.target ∧ dist (C.chart.chart.symm p.val) c < R}
  have hW : W ⊆ Ω₀ := by
    intro p hp
    have hz : C.chart.chart.symm p.val ∈ Metric.closedBall c R :=
      Metric.mem_closedBall.mpr hp.2.le
    have hmem : C.chart.chart (C.chart.chart.symm p.val) ∈ Ω := (hclosed hz).2
    rw [C.chart.chart.right_inv hp.1] at hmem
    exact hmem
  refine ⟨R, hR, hπ, hc, hU, hW, ?_⟩
  intro K₀ O
  have hKO : K₀ ⊆ Metric.ball c R := Metric.closedBall_subset_ball (half_lt_self hR)
  have hOK : O ⊆ K₀ := Metric.ball_subset_closedBall
  have hK : IsCompact K₀ := isCompact_closedBall _ _
  have hO : IsOpen O := Metric.isOpen_ball
  have hcO : c ∈ O := Metric.mem_ball_self (half_pos hR)
  have axisWitnesses :=
    the_actual_centered_sequence_uses_only_the_local_physical_energy_and_self_dual_vanishing
      S hG s R hc hν hR hπ hU K₀ O hK hKO hO hOK hcO
      x F f E₀ hE hsmall hx hf (fun n => hweighted n W hW)
      (fun n => (hself n).mono fun _ hp hz => hp (hW hz))
  refine Exists.elim axisWitnesses (fun sgn₀ axisTail0 => ?_)
  refine Exists.elim axisTail0 (fun A axisTail1 => ?_)
  refine Exists.elim axisTail1 (fun D cover => ?_)
  have physical := cover.2.2.2.2
  have affine := physical.2
  have deck := affine.2.2.2.2
  have energy := deck.2.2
  refine ⟨sgn₀, A, D, cover.1, physical.1, ?_, ?_, ?_⟩
  · refine ⟨R, hR, hπ, hc, hU, ?_⟩
    exact ⟨sgn₀, A, D, cover.1, physical.1, rfl, rfl, rfl, rfl, rfl⟩
  · have halfLe : R / 2 ≤ R := half_le_self hR.le
    have closedValid : K₀ ⊆ U := (Metric.closedBall_subset_closedBall halfLe).trans hU
    have openValid : O ⊆ Metric.ball c R := Metric.ball_subset_ball halfLe
    refine ⟨half_pos hR, hc, closedValid, ?_⟩
    intro n
    refine Exists.elim (physical.1 n) (fun a ha => ?_)
    refine Exists.elim ha (fun da hda => ?_)
    refine Exists.elim hda (fun Fref href => ?_)
    refine Exists.elim href (fun BC hbc => ?_)
    refine Exists.elim hbc (fun L jets => ?_)
    have connection := jets.2.2.2.2
    have rows := connection.2.2.2
    refine ⟨a, BC, L, jets.1, connection.1, connection.2.1, ?_, ?_⟩
    · intro j z hz
      exact connection.2.2.1 j z (openValid hz)
    · exact rows.1
  have hgs := cover.2.2.1
  let _ : NeZero ν := ⟨Nat.ne_of_gt hν⟩
  have projection := energy.2.2
  have step := windows ν C.ell sgn₀ c K₀ O O gram A D E₀ hK hO hO (Subset.refl O)
    hOK hcO cover.1 cover.2.1 (fun i j => (hgs i j).continuous.continuousOn)
    (fun i j => (hgs i j).contDiffOn) (fun z _ => cover.2.2.2.1 z)
    affine.1 affine.2.1 (Or.inr ⟨deck.1, deck.2.1⟩) energy.1 hE energy.2.1 hsmall
  set_option backward.isDefEq.respectTransparency true in
  have winAxis := step (by
    with_reducible_and_instances exact projection)
  unfold SameNormalizedPhysicalWindows
  set_option backward.isDefEq.respectTransparency true in
  with_reducible_and_instances exact winAxis

private theorem checkedExpected :
  ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V),
    letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
    ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (δ C₀ E₁ Q C₃ C₆ C_sec : ℝ),
      actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
      0 < δ ∧ 0 < C₀ ∧ 0 < E₁ ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < C_sec ∧
    ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let V := ASDAdjoint.AdjointModel
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    let P := ASDGeometry.Complement G
    let μ := S.measure
    let plus := ASDClosedGraph.selfDualPart E S.metricData.metric
    ∀ (hG : S.GeometryConditions), 0 < ν →
    ∀ Ω : Set (Completion.Ambient disk), IsOpen Ω →
      let Ω₀ := {q : P | q.val ∈ Ω}
      ∀ (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm E)
        (f : ℕ → Lp ActualReadVector 2 μ) (E₀ : ℝ),
        0 ≤ E₀ → E₀ < 4 * Real.pi^2 →
        (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
        (∀ n, (fun q => f n q) =ᵐ[μ] readOriginalFullCurvature S (F n)) →
        (∀ n, ∀ Q ⊆ Ω₀, (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ) ≤ E₀) →
        (∀ n, ∀ᵐ q ∂μ, q ∈ Ω₀ → readOriginalFullCurvature S (plus (F n)) q = 0) →
        (∀ n, ∀ Q ⊆ Ω₀, (ν : ℝ) * (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ) ≤ E₀) →
      (∀ a : ASDGeometry.Complement G, a ∈ Ω₀ →
      let χ := extChartAt (𝓡 4) a
      let T := trivializationAt V (ASDAdjoint.Fiber E) a
      let U := χ.target ∩ (χ.symm ⁻¹' T.baseSet)
        let e := S4StereographicMetric.basis
        let b := ASDDomains.coefficientBasis
        let c := χ a
        ∃ (R sgn₀ : ℝ) (g : Model 4 → Matrix (Fin 4) (Fin 4) ℝ)
          (r : Fin 4 → Model 4 → V)
          (h : ℕ → ASDAdjoint.CovariantTensor E 1) (k : ℕ → ASDAdjoint.CovariantTensor E 2)
          (Fref : ℕ → ASDClosedGraph.TwoForm E),
          let K := Metric.closedBall c R
          let O := Metric.ball c R
          let A := fun n (j : Fin 4) (z : Model 4) =>
            r j z + ∑ l, CovariantWeakSobolev.tensorCoefficient V b (h n) a ![j] l z • b l
          let D := fun n (i j : Fin 4) (z : Model 4) =>
            fderiv ℝ (r j) z (e i) +
              ∑ l, CovariantWeakSobolev.weakPartialCoefficient V S.metricData.metric S.nativeAdjoint.val b
                (h n) (k n) a i ![j] l z • b l
          0 < R ∧ K ⊆ U ∧ MapsTo χ.symm K Ω₀ ∧ (sgn₀ = 1 ∨ sgn₀ = -1) ∧
          Measurable g ∧ (∀ z, (g z).PosDef) ∧
          (∀ i j, ContDiffOn ℝ ∞ (fun z => g z i j) χ.target) ∧
          (∀ z ∈ χ.target, g z = ASDGeometry.chartMetricGram G S.metricData.metric a z) ∧
          (∀ i, ContDiffOn ℝ ∞ (r i) U) ∧
          (∀ z ∈ U, ∀ i (m l : Fin ASDDomains.coefficientDimension),
            b.repr (originalModelCommutatorBilinear (r i z) (b l)) m =
              CovariantWeakSobolev.connectionCoefficient V S.nativeAdjoint.val b a i m l z) ∧
          (∀ n, ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric S.measure
             S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) (x n) (h n) ∧
            CovariantWeakSobolev.WeakCovariantDerivative V S.metricData.metric S.nativeAdjoint.val b
              (h n) (k n) ∧
            ASDClosedGraph.CurvatureRepresents E S.reference.val.val (Fref n) ∧
            ASDClosedGraph.WeakCurvatureIdentity E S.measure (h n) (k n) (Fref n) (F n)) ∧
          SameFullPhysicalInput S x F hG (.inl a) R sgn₀ g A D ∧
          SameOriginalChartRows S x (.inl a) R A ∧
          SameNormalizedPhysicalWindows m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec 1 0 sgn₀ c K O g A D) ∧
      ∀ s : Completion.Surface disk, Completion.surfaceMap disk s ∈ Ω →
        let e := S4StereographicMetric.basis
        let C := S.atlas.charts s
        let c := C.chart.chart.symm (Completion.surfaceMap disk s)
        let U := ASDGeometry.uniformizingSource G ν C.chart
        let gC := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s)
        let gram := CovariantSobolev.metricGram gC
        ∃ R : ℝ, 0 < R ∧ R < Real.pi ∧ ASDGeometry.normalProjection c = 0 ∧
          Metric.closedBall c R ⊆ U ∧
          {p : P | p.val ∈ C.chart.chart.target ∧ dist (C.chart.chart.symm p.val) c < R} ⊆ Ω₀ ∧
          let K₀ := Metric.closedBall c (R / 2)
          let O := Metric.ball c (R / 2)
          ∃ (sgn₀ : ℝ) (A : ℕ → Fin 4 → Model 4 → V) (D : ℕ → Fin 4 → Fin 4 → Model 4 → V),
          (sgn₀ = 1 ∨ sgn₀ = -1) ∧
          (∀ n : ℕ,
            ∃ (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
              (Fref : ASDClosedGraph.TwoForm E)
              (BC : Model 4 → Model 4 →L[ℝ] V →L[ℝ] V)
              (L : (V →L[ℝ] V) →L[ℝ] V),
              let Γ := originalCoverChristoffelLinear gC
              let r := fun i z => L (BC z (e i))
              let h := originalActualOffAxisCoverTensor E J C 1 a
              let k := originalActualOffAxisCoverTensor E J C 2 da
              let Ar : Fin 4 → Model 4 → V := fun i z => r i z + h z ![e i]
              let Dr : Fin 4 → Fin 4 → Model 4 → V := fun i j z =>
                fderiv ℝ (r j) z (e i) + k z ![e i,e j] - BC z (e i) (h z ![e j]) +
                  ∑ l : Fin 4, (Γ z (e i) (e j)).ofLp l • h z ![e l]
              ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric S.measure
                S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) (x n) a ∧
              CovariantWeakSobolev.WeakCovariantDerivative V S.metricData.metric S.nativeAdjoint.val
                ASDDomains.coefficientBasis a da ∧
              ASDClosedGraph.CurvatureRepresents E S.reference.val.val Fref ∧
              ASDClosedGraph.WeakCurvatureIdentity E S.measure a da Fref (F n) ∧
              ASDAdjoint.CoverConnectionCondition E C J S.reference.val.val S.nativeAdjoint BC ∧
              Function.LeftInverse L originalModelCommutatorBilinear ∧
              (∀ i z, z ∈ Metric.ball c R → originalModelCommutatorBilinear (r i z) = BC z (e i)) ∧
              A n = Ar ∧ D n = Dr) ∧
          SameFullPhysicalInput S x F hG (.inr s) (R / 2) sgn₀ gram A D ∧
          SameOriginalChartRows S x (.inr s) (R / 2) A ∧
          SameNormalizedPhysicalWindows m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec ν C.ell sgn₀ c K₀ O gram A D := local_energy_and_vanishing_give_normalized_windows_for_the_same_ordinary_and_centered_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalLocalPhysicalEnergyGivesNormalizedWindowsInBothCharts
