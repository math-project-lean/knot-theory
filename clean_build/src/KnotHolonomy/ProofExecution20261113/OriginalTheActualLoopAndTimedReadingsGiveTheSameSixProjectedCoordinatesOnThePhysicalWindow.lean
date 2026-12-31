import KnotHolonomy.ProofExecution20261113.OriginalAllPhysicalPairsInOneActualFrameSupplyTheSixRescaledAlignedChartReadings
import KnotHolonomy.ProofExecution20261113.OriginalPointwiseWeakGaugeReadingsFollowFromAtomDependentTailsOfTheSamePhysicalGaugeSequence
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
open OriginalAffineCoordinatesRecoverTheActualSelfDualRowsOnThePrescribedCoulombBall KnotHolonomy.ProofExecution20261113.OriginalOrdinaryChartsKeepExactLocalEnergyAndPhysicalComponentBounds KnotHolonomy.ProofExecution20261113.OriginalOrdinaryPhysicalNullSetsAndMomentsSurviveTheChart KnotHolonomy.ProofExecution20261113.OriginalPhysicalReadBoundsAllActualCoverComponentsOnCompactWindows KnotHolonomy.ProofExecution20261113.OriginalChosenCoulombWindowRetainsItsActualGaugeAndOuterDerivatives
open OriginalSelectedPhysicalWindowsTransferFullMeasureTestsAndEveryTrueTwoFormBound OriginalTheAlignedGaugeActionOnAnyActualPairIsABoundedLinearReadOfThePhysicalCurvature
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 58000
set_option maxHeartbeats 35000000
set_option synthInstance.maxHeartbeats 1800000
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry
open private restrictedFrame from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
open OriginalAllPhysicalPairsInOneActualFrameSupplyTheSixRescaledAlignedChartReadings OriginalPointwiseWeakGaugeReadingsFollowFromAtomDependentTailsOfTheSamePhysicalGaugeSequence
set_option maxHeartbeats 53000000
def KnotHolonomy.ProofExecution20261113.OriginalTheActualLoopAndTimedReadingsGiveTheSameSixProjectedCoordinatesOnThePhysicalWindow.SameLateAlignedAtomActions.{u}
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (Z : ℕ → Atom S) (A : ℕ → ASDConfiguration.SmoothSU2Connection S.bundle)
    (q : NativeP S) (B : S.bundle.Fiber q ≃ₗᵢ[ℂ] SU2Model) (P₀ : ℕ → SU2) : Prop :=
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    (∀ i, q ∈ tsupport (Z i).ζ →
          let X := Z i
          let c := extChartAt (𝓡 4) X.baseChart
          let K := ↥(tsupport X.ζ)
          let loop := fun (p : K) j t => X.Q j (c p.val, t)
          let I₀ := Icc (0 : ℝ) 1
          let R := restrictedFrame E X.frameChart q
          ∃ (d : ℕ) (g : ℕ → P S → SU2) (f : ℕ → E.Fiber q ≃L[ℂ] E.Fiber q)
            (Q : ℕ → SU2) (C : ℕ → K → Fin X.arity → ℝ → Matrix2),
            (∀ n w, op (g n q) (R w) = R (f n w)) ∧
            (∀ n w, op (Q n) (B w) = B (f n w)) ∧
            CauchySeq (fun n => (P₀ (d + n) : Matrix2) * star (Q n : Matrix2)) ∧
            (∀ (n : ℕ) (p : K) (i : Fin X.arity) (t : ℝ), t ∈ I₀ →
              let q := loop p i t
              let v := realCurveTangent (𝓡 4) (loop p i) t
              ∀ χ : P S → ℝ, (∀ j, ASDConfiguration.SmoothSection E (cutColumn E X.frameChart χ j)) →
              χ =ᶠ[𝓝 q] (fun _ => 1) →
              HasDerivWithinAt (fun s => (g n (loop p i s) : Matrix2))
                ((g n q : Matrix2) * cutColumnMatrix E X.frameChart χ (A (d + n)) q v -
                  C n p i t * (g n q : Matrix2)) I₀ t) ∧
            (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ p i t, t ∈ I₀ →
              ‖C m p i t - C n p i t‖ < ε))

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualLoopAndTimedReadingsGiveTheSameSixProjectedCoordinatesOnThePhysicalWindow

universe u

theorem the_actual_pointwise_projection_criterion_transfers_atom_tails_and_the_same_timed_read_to_six_chart_coordinates :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm S.bundle) (hG : S.GeometryConditions)
    (i : ASDGeometry.Complement S.completion ⊕ Completion.Surface disk)
    (R σ₀ : ℝ) (g : MetricField) (A : ℕ → Fin 4 → Model 4 → V)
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
    let dom := Sum.elim
      (fun a : ASDGeometry.Complement G =>
        let χ := extChartAt (𝓡 4) a
        let T := trivializationAt V (ASDAdjoint.Fiber E) a
        χ.target ∩ (χ.symm ⁻¹' T.baseSet))
      (fun s => atCover S s) i
    let read := fun (Y : ASDClosedGraph.TwoForm E) (z : Model 4) (k l : Fin 4) =>
      Sum.elim
        (fun a : ASDGeometry.Complement G =>
          let χ := extChartAt (𝓡 4) a
          let T := trivializationAt V (ASDAdjoint.Fiber E) a
          T.continuousLinearMapAt ℝ (χ.symm z) (Y (χ.symm z) ![chartFrame a z k, chartFrame a z l]))
        (fun s => if hz : z ∈ atCover S s then actualOrdered S s Y ⟨z,hz⟩ k l else 0) i
    let P : Matrix (Fin 4) (Fin 4) ℝ := fun a j => (L (S4StereographicMetric.basis j)).ofLp a
    let FL := fun (Y : ASDClosedGraph.TwoForm E) z (j l : Fin 4) =>
      ∑ a : Fin 4, ∑ b : Fin 4, (P a j * P b l) • read Y z a b
    let obs := fun (u : ASDAdjoint.Section E) (z : Model 4) =>
      Sum.elim
        (fun a : ASDGeometry.Complement G =>
          let χ := extChartAt (𝓡 4) a
          let T := trivializationAt V (ASDAdjoint.Fiber E) a
          T.continuousLinearMapAt ℝ (χ.symm z) (u (χ.symm z)))
        (fun s => if hz : z ∈ atCover S s then
          (S.atlas.charts s).fiberIsometry ⟨z,hz⟩
            (u (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨z,hz⟩)) else 0) i
    let above := fun (z : Model 4) (q : ASDGeometry.Complement G) =>
      Sum.elim
        (fun a : ASDGeometry.Complement G => (extChartAt (𝓡 4) a).symm z = q)
        (fun s => ∃ hz : z ∈ atCover S s,
          ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨z,hz⟩ = q) i
    0 < ν →
    SameFullPhysicalInput S x F hG i R σ₀ g A D →
    SameSelectedPhysicalGauge m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec ord ell σ₀ ctr
      (Metric.closedBall ctr R) (Metric.ball ctr R) g A D L t α ρ vs Us as_ →
    ∀ (Z : ℕ → Atom S) (A₀ : ℕ → ASDConfiguration.SmoothSU2Connection E)
      (T : ℕ → ℕ → ASDClosedGraph.TwoForm E) (Y W : ℕ → ASDClosedGraph.TwoForm E),
      (∀ n i, fixedPhysicalAtomRead S (Z i) (A₀ n) (T n i)) →
      (∀ n i p, p ∉ tsupport (Z i).ζ → T n i p = 0) →
      (∀ᵐ q ∂S.measure, ∀ (J : ℕ → ActualReadVector →L[ℝ] Matrix2) (d : ℝ),
        0 ≤ d → (∀ n u, ‖J n u‖ ≤ d * ‖u‖) →
        (∀ i, CauchySeq (fun n => J n (readOriginalFullCurvature S (T n i) q))) →
        CauchySeq (fun n => J n (readOriginalFullCurvature S (W n) q)) →
        CauchySeq (fun n => J n (readOriginalFullCurvature S (Y n) q))) →
      ∀ᵐ z ∂μ, α z ∈ dom ∧ α z ∈ Metric.ball ctr R ∧
      ∃ q : ASDGeometry.Complement G, above (α z) q ∧
        ∀ B : E.Fiber q ≃ₗᵢ[ℂ] SU2Model,
          (∀ (u : ASDAdjoint.Section E) (w : E.Fiber q),
            ASDAdjoint.AdjointFiber.toEnd SU2Model (obs u (α z)) (B w) =
              B (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (u q) w)) →
          ∀ U : ℕ → SU2, SameLateAlignedAtomActions S Z A₀ q B U →
          (∀ v : Fin 2 → TangentSpace (𝓡 4) q, CauchySeq (fun n =>
            (U n : Matrix2) * ASDAdjoint.modelMatrix
              (AdjointUnitaryConjugation.adjointConjugation E q B (W n q v)) *
                star (U n : Matrix2))) →
          ∀ j : Fin 6, CauchySeq (fun n => (U n : Matrix2) *
            matrixRead (t ^ 2 • nativePairRead (FL (Y n) (α z)) j) * star (U n : Matrix2)) := by
  intro Knot disk ν omega S x F hG i R σ₀ g A D
    inst₂ inst₄ m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec ord ell L t α ρ vs Us as_ G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ctr dom read P FL obs above hν hw hgauge Z A₀ T Y W hread hoff hpass
  let criterion (q : ASDGeometry.Complement G) : Prop :=
    ∀ (H : ℕ → ActualReadVector →L[ℝ] Matrix2) (d : ℝ),
      0 ≤ d → (∀ n u, ‖H n u‖ ≤ d * ‖u‖) →
      (∀ k, CauchySeq (fun n => H n (readOriginalFullCurvature S (T n k) q))) →
      CauchySeq (fun n => H n (readOriginalFullCurvature S (W n) q)) →
      CauchySeq (fun n => H n (readOriginalFullCurvature S (Y n) q))
  have hwindow :=
    ordinary_and_centered_six_row_convergence_follows_from_the_actual_observations_on_one_physical_full_measure_set
      S x F hG i R σ₀ g A D m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec ord ell
      L t α ρ vs Us as_ hν hw hgauge criterion hpass
  filter_upwards [hwindow] with z hz
  obtain ⟨hd, hb, q, hq, hcrit, hsix⟩ := hz
  refine ⟨hd, hb, q, hq, ?_⟩
  intro B frame U htails hW
  refine hsix B frame Y U ?_
  intro v
  exact each_atom_may_start_on_its_own_tail_when_passing_to_the_projected_curvature_in_one_unitary_frame
    S q v B Z A₀ T Y W U hread hoff hcrit htails (hW v)

end KnotHolonomy.ProofExecution20261113.OriginalTheActualLoopAndTimedReadingsGiveTheSameSixProjectedCoordinatesOnThePhysicalWindow
