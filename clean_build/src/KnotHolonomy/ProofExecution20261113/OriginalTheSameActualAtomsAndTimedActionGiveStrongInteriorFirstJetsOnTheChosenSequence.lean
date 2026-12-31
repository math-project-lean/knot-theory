import KnotHolonomy.ProofExecution20261113.OriginalAlignedPhysicalSelfDualMatrixConvergenceGivesStrongFirstJetsOnTheSameActualCover
import KnotHolonomy.ProofExecution20261113.OriginalTheActualLoopAndTimedReadingsGiveTheSameSixProjectedCoordinatesOnThePhysicalWindow
import KnotHolonomy.ProofExecution20261113.OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint
import KnotHolonomy.ProofExecution20261113.OriginalChosenCoulombWindowRetainsItsActualGaugeAndOuterDerivatives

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
open OriginalNormalizedPhysicalGaugesFitEveryPrescribedOpenNeighborhood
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
open OriginalOrdinaryAndAxisGaugesFitAllTheActualPrescribedNeighborhoods OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
open OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint
open OriginalPerturbedPhysicalZeroSuppliesItsActualOrientedCurvedProjection (atCover actualOrdered)
open scoped Classical
set_option maxRecDepth 49000
set_option maxHeartbeats 131000000
set_option synthInstance.maxSize 4096
open OriginalAffineCoordinatesRecoverTheActualSelfDualRowsOnThePrescribedCoulombBall OriginalChosenCoulombGaugesGiveBothSignedSystemsFromTheirSameFullCurvature OriginalStrongInteriorOrdersForTheActualSemilinearSignedColorSystemOnOneSequence OriginalStrongProjectedInputsOnTheChosenSmallCoreGiveTheSameStrongCoulombFirstJets OriginalTheActualSmallCoulombCoreHasAllStrongOrdersSuppliedByItsLiteralProjectedWords
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalChosenCoulombWindowRetainsItsActualGaugeAndOuterDerivatives
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (C signedPrincipal)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (Slots)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (forcingRead)
open scoped BoundedContinuousFunction
open OriginalTheStrongSignedInteriorGainReadsTheActualSelfDualCurvatureOfTheChosenPhysicalSequence OriginalAlignedSelfDualCoordinatesSupplyTheTrueZerothForcingOnEverySmallPhysicalBall OriginalSelectedPhysicalWindowsTransferFullMeasureTestsAndEveryTrueTwoFormBound
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 194000000
set_option maxRecDepth 61000
set_option synthInstance.maxSize 4096
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry
open OriginalAlignedPhysicalSelfDualMatrixConvergenceGivesStrongFirstJetsOnTheSameActualCover OriginalTheActualLoopAndTimedReadingsGiveTheSameSixProjectedCoordinatesOnThePhysicalWindow
set_option synthInstance.maxHeartbeats 2400000
set_option maxHeartbeats 237000000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameActualAtomsAndTimedActionGiveStrongInteriorFirstJetsOnTheChosenSequence

universe u

private theorem restrict_window_test
    {r r₁ : ℝ} {y : Model 4}
    (hrB : Metric.closedBall (0 : Model 4) r ⊆ Ball)
    (hsub : Metric.closedBall y r₁ ⊆ Metric.ball 0 r)
    {test : Model 4 → Prop}
    (hw : ∀ᵐ z ∂μ, test z) :
    ∀ᵐ z ∂(volume : Measure (Model 4)).restrict (Metric.ball y r₁), test z := by
  have hOr : Metric.ball y r₁ ⊆ Metric.ball (0 : Model 4) r :=
    Metric.ball_subset_closedBall.trans hsub
  have hOB : Metric.ball y r₁ ⊆ Ball :=
    hOr.trans (Metric.ball_subset_closedBall.trans hrB)
  have hle : (volume : Measure (Model 4)).restrict (Metric.ball y r₁) ≤ μ :=
    Measure.restrict_mono hOB le_rfl
  exact hw.filter_mono (ae_mono hle)

private theorem identify_point_over_chart
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (i : ASDGeometry.Complement S.completion ⊕ Completion.Surface disk)
    (z : Model 4) (q a : ASDGeometry.Complement S.completion) :
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let proj := Sum.elim (fun (b : ASDGeometry.Complement G) (w : Model 4) =>
      ((extChartAt (𝓡 4) b).symm w).val)
      (fun s => ASDGeometry.uniformizingMap G ν (S.atlas.charts s).chart) i
    let above := Sum.elim
      (fun b : ASDGeometry.Complement G => (extChartAt (𝓡 4) b).symm z = q)
      (fun s => ∃ hz : z ∈ atCover S s,
        ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨z,hz⟩ = q) i
    above → proj z = a.val → q = a := by
  intro G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  cases i with
  | inl b =>
    intro proj above hq ha
    have he : (extChartAt (𝓡 4) b).symm z = q := hq
    apply Subtype.ext
    exact (congrArg Subtype.val he).symm.trans ha
  | inr s =>
    intro proj above hq ha
    have hw : ∃ hz : z ∈ atCover S s,
        ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨z,hz⟩ = q := hq
    obtain ⟨hz, he⟩ := hw
    have hv : ASDGeometry.uniformizingMap G ν (S.atlas.charts s).chart z = q.val :=
      congrArg Subtype.val he
    apply Subtype.ext
    exact hv.symm.trans ha

private theorem read_six_in_given_frame
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (Z : ℕ → Atom S)
    (A₀ : ℕ → ASDConfiguration.SmoothSU2Connection S.bundle)
    (Y₀ : ℕ → ASDClosedGraph.TwoForm S.bundle)
    (q a : ASDGeometry.Complement S.completion)
    (he : q = a)
    (obs : ASDAdjoint.Section S.bundle → ASDAdjoint.AdjointModel)
    (U : ℕ → SU2)
    (η : ℕ → Fin 6 → Matrix2) :
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    (∀ B : E.Fiber q ≃ₗᵢ[ℂ] SU2Model,
      (∀ (u : ASDAdjoint.Section E) (w : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs u) (B w) =
          B (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (u q) w)) →
      ∀ U' : ℕ → SU2, SameLateAlignedAtomActions S Z A₀ q B U' →
      (∀ v : Fin 2 → TangentSpace (𝓡 4) q, CauchySeq (fun n =>
        (U' n : Matrix2) * ASDAdjoint.modelMatrix
          (AdjointUnitaryConjugation.adjointConjugation E q B (Y₀ n q v)) *
            star (U' n : Matrix2))) →
      ∀ j : Fin 6, CauchySeq (fun n => (U' n : Matrix2) *
        η n j * star (U' n : Matrix2))) →
    ∀ B : E.Fiber a ≃ₗᵢ[ℂ] SU2Model,
      (∀ (u : ASDAdjoint.Section E) (w : E.Fiber a),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs u) (B w) =
          B (ASDAdjoint.AdjointFiber.toEnd (E.Fiber a) (u a) w)) →
      SameLateAlignedAtomActions S Z A₀ a B U →
      (∀ v : Fin 2 → TangentSpace (𝓡 4) a, CauchySeq (fun n =>
        (U n : Matrix2) * ASDAdjoint.modelMatrix
          (AdjointUnitaryConjugation.adjointConjugation E a B (Y₀ n a v)) *
            star (U n : Matrix2))) →
      ∀ j : Fin 6, CauchySeq (fun n => (U n : Matrix2) *
        η n j * star (U n : Matrix2)) := by
  subst q
  intro G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E htest B hobs hlate htime
  exact htest B hobs U hlate htime

private theorem align_with_identity
    (U : ℕ → Matrix2) (η : ℕ → Fin 6 → Matrix2)
    (hsix : ∀ j, CauchySeq (fun n => U n * η n j * star (U n))) :
    (∀ n, (1 : Matrix2) * U n = U n) ∧
      CauchySeq (fun _ : ℕ => (1 : Matrix2)) ∧
      ∀ j, CauchySeq (fun n => U n * η n j * star (U n)) := by
  exact ⟨fun n => one_mul (U n), cauchySeq_const _, hsix⟩

theorem the_same_physical_atom_actions_and_timed_lifts_supply_strong_first_jets_on_every_inner_ball :
  ∀ (b : OrthonormalBasis (Fin 3) ℝ V), ∃ θ : ℝ, 0 < θ ∧ θ < 1/16 ∧
    ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm S.bundle) (hG : S.GeometryConditions)
    (i : ASDGeometry.Complement S.completion ⊕ Completion.Surface disk)
    (rad σ₀ : ℝ) (g : MetricField) (A : ℕ → Fin 4 → Model 4 → V)
    (D : ℕ → Fin 4 → Fin 4 → Model 4 → V)
    [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))]
    (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X) (δ C₀ E₁ Q C₃ C₆ C_sec : ℝ)
    (ord ell : ℕ)
    (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ) (α : Model 4 ≃ₜ Model 4) (ρ : ℝ)
    (vs : ℕ → GaugeSecondJet) (Us : ℕ → Model 4 → SU2) (as_ : ℕ → Fin 4 → X),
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
    let ctr := Sum.elim (fun a : ASDGeometry.Complement G => (extChartAt (𝓡 4) a) a)
      (fun s => (S.atlas.charts s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let proj := Sum.elim (fun (a : ASDGeometry.Complement G) (z : Model 4) =>
      ((extChartAt (𝓡 4) a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (S.atlas.charts s).chart) i
    let obs := fun (u : ASDAdjoint.Section E) (z : Model 4) =>
      Sum.elim
        (fun a : ASDGeometry.Complement G =>
          let χ := extChartAt (𝓡 4) a
          let T := trivializationAt V (ASDAdjoint.Fiber E) a
          T.continuousLinearMapAt ℝ (χ.symm z) (u (χ.symm z)))
        (fun s => if hz : z ∈ atCover S s then
          (S.atlas.charts s).fiberIsometry ⟨z,hz⟩
            (u (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨z,hz⟩)) else 0) i
    let P : Matrix (Fin 4) (Fin 4) ℝ := fun a j => (L (S4StereographicMetric.basis j)).ofLp a
    let h := fun z => Pᵀ * (g (α z) * P)
    let enc := fun F : Fin 4 → V => (WithLp.toLp 2
      (fun p : Fin 3 × Fin 4 => colorRead b p.1 (F p.2)) : C)
    let a := fun n z => enc (fun i => (as_ n i).val.1 z)
    let da := fun n j z => enc (fun i => (as_ n i).val.2 j z)
    0 < ν →
    (∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ᵐ q ∂S.measure,
      ‖readOriginalFullCurvature S (ASDClosedGraph.selfDualPart E S.metricData.metric (F n)) q‖ ≤ M) →
    actualTraceGraph X tr →
    (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
    SameFullPhysicalInput S x F hG i rad σ₀ g A D →
    SameSelectedPhysicalGauge m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec ord ell σ₀ ctr
      (Metric.closedBall ctr rad) (Metric.ball ctr rad) g A D L t α ρ vs Us as_ →
    ∀ (r : ℝ), 0 < r → r < 1 / 8 →
    Metric.closedBall (0 : (Model 4)) r ⊆ Ball →
    Metric.closedBall (0 : (Model 4)) r ⊆ {z : (Model 4) | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi} →
    ContDiffOn ℝ ∞ h (Metric.ball 0 r) →
    (∀ z ∈ Metric.closedBall (0 : (Model 4)) r, (h z).PosDef ∧
      ∀ j k : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) j k - (h z)⁻¹ j k| ≤ θ) →
    let K₀ := Metric.closedBall (0 : (Model 4)) (1/8 : ℝ)
    ∀ (s : ℕ → ℕ) (W : ℕ → Fin 4 → (↥K₀ →ᵇ V)) (w : Fin 4 → (↥K₀ →ᵇ V)),
    (∀ n i, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict K₀, ∀ hz : z ∈ K₀,
      W n i ⟨z,hz⟩ = (as_ (s n) i).val.1 z) →
    (∀ i, Tendsto (fun n => W n i) atTop (𝓝 (w i))) →
    ∀ (y : (Model 4)) (r₁ : ℝ), 0 < r₁ → Metric.closedBall y r₁ ⊆ Metric.ball 0 r →
    let O := Metric.ball y r₁
    let muO := (volume : Measure (Model 4)).restrict O
    ∀ (Z : ℕ → Atom S) (A₀ : ℕ → ASDConfiguration.SmoothSU2Connection E)
      (T : ℕ → ℕ → ASDClosedGraph.TwoForm E) (Y₀ : ℕ → ASDClosedGraph.TwoForm E),
      (∀ n i, fixedPhysicalAtomRead S (Z i) (A₀ n) (T n i)) →
      (∀ n i p, p ∉ tsupport (Z i).ζ → T n i p = 0) →
      (∀ᵐ q ∂S.measure, ∀ (J : ℕ → ActualReadVector →L[ℝ] Matrix2) (d : ℝ),
        0 ≤ d → (∀ n u, ‖J n u‖ ≤ d * ‖u‖) →
        (∀ i, CauchySeq (fun n => J n (readOriginalFullCurvature S (T n i) q))) →
        CauchySeq (fun n => J n (readOriginalFullCurvature S (Y₀ n) q)) →
        CauchySeq (fun n => J n (readOriginalFullCurvature S (ASDClosedGraph.selfDualPart E S.metricData.metric (F (s n))) q))) →
      (∀ᵐ z ∂muO,
        ∃ a : ASDGeometry.Complement G, proj (α z) = a.val ∧
          ∃ B : E.Fiber a ≃ₗᵢ[ℂ] SU2Model,
            (∀ (u : ASDAdjoint.Section E) (v : E.Fiber a),
              ASDAdjoint.AdjointFiber.toEnd SU2Model (obs u (α z)) (B v) =
                B (ASDAdjoint.AdjointFiber.toEnd (E.Fiber a) (u a) v)) ∧
            SameLateAlignedAtomActions S Z A₀ a B (fun n => Us (s n) z) ∧
              ∀ v : Fin 2 → TangentSpace (𝓡 4) a,
                CauchySeq (fun n => (Us (s n) z : Matrix2) *
                  ASDAdjoint.modelMatrix (AdjointUnitaryConjugation.adjointConjugation E a B
                    (Y₀ n a v)) * star (Us (s n) z : Matrix2))) →
    ∀ r₂ : ℝ, 0 < r₂ → r₂ < r₁ →
    let D := Metric.ball y r₂
    let muD := (volume : Measure (Model 4)).restrict D
    ∃ (v : ℕ → Slots D) (q : Slots D),
      (∀ n, OrderedWeakJets D 1 (v n) ∧
        ((fun z => v n [] z) =ᵐ[muD] a (s n)) ∧
        (∀ j, (fun z => v n [j] z) =ᵐ[muD] da (s n) j)) ∧
      OrderedWeakJets D 1 q ∧
      (∀ᵐ z ∂muD, ∀ hz : z ∈ K₀, q [] z = enc (fun i => w i ⟨z,hz⟩)) ∧
      ∀ l : List (Fin 4), l.length ≤ 1 →
        CauchySeq (fun n => v n l) ∧ Tendsto (fun n => v n l) atTop (𝓝 (q l)) := by
  intro b
  obtain ⟨θ, hθ, hsmall, gain⟩ :=
    the_original_bound_and_the_aligned_self_dual_matrix_limits_supply_the_first_strong_coulomb_derivatives.{u} b
  refine ⟨θ, hθ, hsmall, ?_⟩
  intro Knot disk ν omega S x F hG i rad σ₀ g A D _ _ m basisColor X tr
    δ C₀ E₁ Q C₃ C₆ C_sec ord ell L t α ρ vs Us as_ G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ctr proj obs P h enc a da hν hbound htr hF hfull hselected
    r hr hr₈ hrB hrπ hdiff hmetric K₀ s W w hW hw y r₁ hr₁ hsub O muO
    Z A₀ T Y₀ hread hoff hpass haligned
  let Y := fun n => ASDClosedGraph.selfDualPart E S.metricData.metric (F (s n))
  have hwindow :=
    the_actual_pointwise_projection_criterion_transfers_atom_tails_and_the_same_timed_read_to_six_chart_coordinates
      S x F hG i rad σ₀ g A D m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec ord ell
      L t α ρ vs Us as_ hν hfull hselected Z A₀ T Y Y₀ hread hoff hpass
  have hlocal := restrict_window_test hrB hsub hwindow
  refine gain S x F hG i rad σ₀ g A D m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec
    ord ell L t α ρ vs Us as_ hν hbound htr hF hfull hselected
    r hr hr₈ hrB hrπ hdiff hmetric s W w hW hw y r₁ hr₁ hsub
    (fun _ _ => 1) (fun n z => (Us (s n) z : Matrix2)) ?_
  filter_upwards [hlocal, haligned] with z hz hu
  obtain ⟨_, _, q, hq, htest⟩ := hz
  obtain ⟨p, hp, B, hobs, hlate, htime⟩ := hu
  have he : q = p := identify_point_over_chart S i (α z) q p hq hp
  refine align_with_identity (fun n => (Us (s n) z : Matrix2)) _ ?_
  exact read_six_in_given_frame S Z A₀ Y₀ q p he (fun u => obs u (α z))
    (fun n => Us (s n) z) _ htest B hobs hlate htime

end KnotHolonomy.ProofExecution20261113.OriginalTheSameActualAtomsAndTimedActionGiveStrongInteriorFirstJetsOnTheChosenSequence
