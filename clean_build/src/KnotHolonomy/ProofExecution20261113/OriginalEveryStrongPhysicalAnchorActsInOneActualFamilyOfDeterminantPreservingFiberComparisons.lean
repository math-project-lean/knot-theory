import KnotHolonomy.ProofExecution20261113.OriginalStrongGaugeComparisonsOnTheActualCoverGiveOneNormalizedActedConnectionOnEachAnchor
import KnotHolonomy.ProofExecution20261113.OriginalNormalizedAnchorsAreOnePointwiseComparisonOnTheActualComplexBundle
import KnotHolonomy.ProofExecution20261113.OriginalChartQuotientsActOnTheSameActualFibersInEveryPermittedWindow
import KnotHolonomy.ProofExecution20261113.OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
import KnotHolonomy.ProofExecution20261113.OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts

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
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (V Ball ClosedBall Sphere μ σ MetricField)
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
open OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint OriginalCountableCoreCoverHasItsCompactNormalizedOverlapFibers OriginalChosenCoulombWindowRetainsItsActualGaugeAndOuterDerivatives OriginalChosenPhysicalWindowsAdmitOneFurtherLimitOnEveryCountableSubcover
open scoped BoundedContinuousFunction
open scoped Classical Pointwise
open OriginalCoulombOverlapHasItsActualRelativeGauge
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
private abbrev relativeOperatorSpace : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] relativeOperatorSpace
open OriginalWeakCurvatureYieldsOneCountableCoverWithItsActualGaugesAndAllLiftedSubcores OriginalCountablePhysicalCentersSupplyAllActualCompactTransitionsAndTheirSimultaneousCocycle
set_option maxRecDepth 26000
set_option maxHeartbeats 54000000
open OriginalOnePhysicalCoverControlsTheActualLocalSamplesAndEveryBufferedTransition OriginalCompactChartFamiliesShareFinitelyManyGenuineBufferedLifts OriginalFiniteTransitionsCompareTheActualGaugePairsInTheirOwnFrames
open OriginalFinitePhysicalChartsHaveTheSameWeakAndUniformGaugeComparisons
open OriginalActualChartPairsReadOneComparisonAndOneClassicalProductOnAllLifts
set_option maxHeartbeats 68000000
set_option maxRecDepth 32000
open OriginalCompactPhysicalPairsAdmitOneClassicalComparisonInEitherPermittedTargetLift OriginalActiveChartReadingsGiveAUniqueNormalizedComparisonAtEachAnchor
open OriginalClassicalCoverComparisonsNormalizeOnEveryActivePhysicalSubwindow OriginalCompactWeightSupportsHaveActualOrientedAnchorNeighborhoods
set_option maxHeartbeats 85000000
open OriginalSubordinateCoreWeightsDetermineTheSameNormalizedGaugeInEveryAnchor OriginalChartQuotientsActOnTheSameActualFibersInEveryPermittedWindow OriginalTwoUnitaryReadingsOfOneFiberRecoverTheSameQuotientEndomorphism OriginalPointwiseBundleComparisonsUseTheSameNormalizedFiberMapForEveryReading
set_option maxHeartbeats 105000000
set_option maxRecDepth 47000
open OriginalStrongGaugeComparisonsOnTheActualCoverGiveOneNormalizedActedConnectionOnEachAnchor OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts OriginalNormalizedAnchorsAreOnePointwiseComparisonOnTheActualComplexBundle
open private physical_weights_at_a_lift choose_comparison_before_anchors
  simultaneous_active_actions from KnotHolonomy.ProofExecution20261113.OriginalNormalizedAnchorsAreOnePointwiseComparisonOnTheActualComplexBundle
set_option maxHeartbeats 776000000
set_option maxRecDepth 155000
set_option synthInstance.maxHeartbeats 5400000
set_option synthInstance.maxSize 6800
set_option backward.isDefEq.respectTransparency.types false
def KnotHolonomy.ProofExecution20261113.OriginalEveryStrongPhysicalAnchorActsInOneActualFamilyOfDeterminantPreservingFiberComparisons.SameStrongPointwiseAnchors.{u}
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (D₀ : Set (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk))
    (α : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → E4 ≃ₜ E4)
    (O : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → Set (Completion.Ambient disk))
    (U₁ : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → ℕ → E4 → SU2)
    (ψ : ℕ → ℕ) (b : ↥D₀ → ℕ → Fin 4 → E4 → Matrix2) : Prop :=
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let valid := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let M := Completion.Ambient disk
    let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    let V₀ := fun i => α i ⁻¹' valid i
    let q := fun i => proj i ∘ α i
    let U := fun i => U₁ i ∘ ψ
    let e := S4StereographicMetric.basis
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    ∀ Z : Set M, IsCompact Z →
      ∃ (C₀ : Finset (Set M)) (τ : ↥C₀ → ↥D₀),
        (∀ p ∈ Z, ∃ W : ↥C₀, p ∈ W.val) ∧
        (∀ W : ↥C₀,
          let i := (τ W).val
          let X := V₀ i ∩ q i ⁻¹' W.val
          IsOpen W.val ∧ IsCompact (closure W.val) ∧ closure W.val ⊆ O i ∧
            IsOpen X ∧ X ⊆ B₂) ∧
        ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ m ≥ N₀, ∀ t : ℕ → ℕ, StrictMono t →
          (∀ n, N₀ ≤ t n) →
          ∃ g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p,
            (∀ n p v w, E.Hermitian p (g n p v) (g n p w) = E.Hermitian p v w) ∧
            (∀ n p v w, E.Determinant p (g n p v) (g n p w) = E.Determinant p v w) ∧
            ∀ W : ↥C₀,
              let i := (τ W).val
              let X := V₀ i ∩ q i ⁻¹' W.val
              ∃ H : ℕ → E4 → Matrix2,
                (∀ n,
                  ContDiffOn ℝ 1 (H n) X ∧
                  (∀ z ∈ X, H n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
                    ‖H n z - 1‖ < ε ∧ ∀ k, ‖fderiv ℝ (H n) z (e k)‖ < ε) ∧
                  ∀ᵐ z ∂(volume : Measure E4).restrict X,
                    ∃ p : P, q i z = p.val ∧
                      (∃ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α i z) p A) ∧
                      ∀ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α i z) p A →
                        ∀ v, op (star (U i m z : Matrix2) * H n z * (U i (t n) z : Matrix2)) (A v) =
                          A (g n p v)) ∧
                ∀ x ∈ X, StrongWithRowsAt 3 x H ∧
                  ∀ j, StrongReadAt 3 x (fun n z =>
                    (H n z * b (τ W) (t n) j z -
                      fderiv ℝ (H n) z (e j)) * star (H n z))

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryStrongPhysicalAnchorActsInOneActualFamilyOfDeterminantPreservingFiberComparisons

universe u

theorem all_the_high_anchor_rows_are_read_on_the_same_actual_physical_fibers_of_the_original_comparison :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (D₀ : Set (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk))
    (α : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → E4 ≃ₜ E4)
    (O : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → Set (Completion.Ambient disk))
    (U₁ : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → ℕ → E4 → SU2)
    (ψ : ℕ → ℕ) (b : ↥D₀ → ℕ → Fin 4 → E4 → Matrix2),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let valid := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let M := Completion.Ambient disk
    let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
    let q := fun i => proj i ∘ α i
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (R : I → ℝ) (A₀ : I → ℕ → Fin 4 → Model 4 → V)
      (L : I → Model 4 ≃L[ℝ] Model 4) (t : I → ℝ),
      let lifts := fun i (K : Set M) => (α i ⁻¹' valid i) ∩ q i ⁻¹' K
      (∀ i,
        SameOriginalChartRows S x i (R i) (A₀ i) ∧ 0 < t i ∧
        (∀ z, α i z = L i ((L i).symm (ctr i) + t i • z)) ∧
        α i '' ClosedBall ⊆ Metric.ball (ctr i) (R i) ∧
        ∀ K : Set M, IsCompact K → K ⊆ closure (O i) →
          lifts i K ⊆ B₂ ∧ q i '' lifts i K = K) →
      SameStrongAnchorReadings S D₀ α O U₁ ψ b →
      SameStrongPointwiseAnchors S D₀ α O U₁ ψ b := by
  intro Knot disk ν omega S D₀ α O U₁ ψ b G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  let : MeasurableSpace P := borel _
  intro I C χ T ctr proj obs valid M B₂ q hG x R A₀ L t lifts hcharts hnormalized
  let U := fun i : I => U₁ i ∘ ψ
  obtain ⟨D, htarget, hsource⟩ :=
    one_family_of_physical_endomorphisms_realizes_all_actual_active_gauge_quotients_in_every_anchor
      S hG x R A₀ L t α O U hcharts
  obtain ⟨η, _, _, _, hcompact⟩ := hnormalized
  let V₀ := fun i : I => α i ⁻¹' valid i
  let e := S4StereographicMetric.basis
  let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
  let N := fun M : Matrix2 => (Real.sqrt M.det.re)⁻¹ • M
  let Reads := fun (i j : I) (m n : ℕ) (z : E4) (g : SU2) =>
    ∀ y ∈ B₂, q j y = q i z →
    ∀ (ρ : V ≃ₗᵢ[ℝ] V) (T₂ : Matrix2 →L[ℝ] Matrix2) (Φ : SU2 → SU2),
      (∀ γ, obs i γ (α i z) = ρ (obs j γ (α j y))) →
      (∀ v, T₂ (matrixRead v) = matrixRead (ρ v)) →
      (∀ u : SU2, T₂ (u : Matrix2) = (Φ u : Matrix2)) →
      (∀ X Y, T₂ (X * Y) = T₂ X * T₂ Y) →
      (g : Matrix2) = T₂ (star (U j m y : Matrix2) * (U j n y : Matrix2))
  let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
    ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
      ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
        A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
  have hresult : ∀ Z : Set M, IsCompact Z →
      ∃ (C₀ : Finset (Set M)) (τ : ↥C₀ → ↥D₀),
        (∀ p ∈ Z, ∃ W : ↥C₀, p ∈ W.val) ∧
        (∀ W : ↥C₀,
          let i := (τ W).val
          let X := V₀ i ∩ q i ⁻¹' W.val
          IsOpen W.val ∧ IsCompact (closure W.val) ∧ closure W.val ⊆ O i ∧
            IsOpen X ∧ X ⊆ B₂) ∧
        ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ m ≥ N₀, ∀ t : ℕ → ℕ, StrictMono t →
          (∀ n, N₀ ≤ t n) →
          ∃ g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p,
            (∀ n p v w, E.Hermitian p (g n p v) (g n p w) = E.Hermitian p v w) ∧
            (∀ n p v w, E.Determinant p (g n p v) (g n p w) = E.Determinant p v w) ∧
            ∀ W : ↥C₀,
              let i := (τ W).val
              let X := V₀ i ∩ q i ⁻¹' W.val
              ∃ H : ℕ → E4 → Matrix2,
                (∀ n,
                  ContDiffOn ℝ 1 (H n) X ∧
                  (∀ z ∈ X, H n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
                    ‖H n z - 1‖ < ε ∧ ∀ k, ‖fderiv ℝ (H n) z (e k)‖ < ε) ∧
                  ∀ᵐ z ∂(volume : Measure E4).restrict X,
                    ∃ p : P, q i z = p.val ∧
                      (∃ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α i z) p A) ∧
                      ∀ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α i z) p A →
                        ∀ v, op (star (U i m z : Matrix2) * H n z * (U i (t n) z : Matrix2)) (A v) =
                          A (g n p v)) ∧
                ∀ x ∈ X, StrongWithRowsAt 3 x H ∧
                  ∀ j, StrongReadAt 3 x (fun n z =>
                    (H n z * b (τ W) (t n) j z -
                      fderiv ℝ (H n) z (e j)) * star (H n z)) := by
    intro Z hZ
    obtain ⟨J₀, σ, Y, C₀, τ, _, _, hsupport, _, _, hcover, hgeom, hlate⟩ :=
      hcompact Z hZ
    let j := fun k : ↥J₀ => (σ k).val
    let w := fun (k : ↥J₀) (p : P) => η k.val p.val
    refine ⟨C₀, fun W => σ (τ W), hcover, ?_, ?_⟩
    · intro W
      obtain ⟨ho, hc, _, hs, hx, hb, _⟩ := hgeom W
      exact ⟨ho, hc, hs, hx, hb⟩
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hlate ε hε
    refine ⟨N₀, ?_⟩
    intro m hm seq hseq htail
    let d := fun (n : ℕ) (k : ↥J₀) => D (j k) m (seq n)
    have hex := fun n : ℕ => choose_comparison_before_anchors E w (d n)
    let g := fun n : ℕ => Classical.choose (hex n)
    have hg := fun n : ℕ => Classical.choose_spec (hex n)
    refine ⟨g, fun n => (hg n).1, fun n => (hg n).2.1, ?_⟩
    intro W i X
    obtain ⟨_, _, _, _, hx, hb, _⟩ := hgeom W
    have hframe := hsource i X hx hb
    obtain ⟨Q, H, hrows, hstrong⟩ := hN₀ m hm seq hseq htail W
    refine ⟨fun n => N ∘ H n, ?_, hstrong⟩
    intro n
    obtain ⟨hdiff, hsmall, hread⟩ := hrows n
    refine ⟨hdiff, ?_, ?_⟩
    · intro z hz
      obtain ⟨_, hunit, hval, hder⟩ := hsmall z hz
      exact ⟨hunit, hval, hder⟩
    filter_upwards [hframe, hread] with z hsrc hrow
    obtain ⟨p, hp, A₀', hA₀', _⟩ := hsrc
    obtain ⟨hunique, hsum, _, hpos, hunit, _, hrestore⟩ := hrow
    let Rel := fun k : ↥J₀ => Reads i (j k) m (seq n) z
    obtain ⟨hactive, hu, hq⟩ :=
      physical_weights_at_a_lift (fun k : ↥J₀ => η k.val)
        (fun k => O (j k)) hsupport (q i z) p.val hp Rel (Q n z) hunique hsum
    refine ⟨p, hp, ⟨A₀', hA₀'⟩, ?_⟩
    intro A hA
    refine (hg n).2.2 p A Rel (Q n z) (U i m z) (U i (seq n) z) (N (H n z))
      hu hq ?_ hpos hunit hrestore
    let Zp := fun γ : ASDAdjoint.Section E =>
      ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p)
    let a := fun γ : ASDAdjoint.Section E => obs i γ (α i z)
    let other := fun (k : ↥J₀) (γ : ASDAdjoint.Section E) (y : E4) =>
      obs (j k) γ (α (j k) y)
    let left := fun k : ↥J₀ => U (j k) m
    let right := fun k : ↥J₀ => U (j k) (seq n)
    let values := fun k : ↥J₀ => w k p
    let maps := fun k : ↥J₀ => d n k p
    have hleft : ∀ γ v,
        ASDAdjoint.AdjointFiber.toEnd SU2Model (a γ) (A v) = A (Zp γ v) := hA
    refine simultaneous_active_actions Zp a other (fun k => O (j k)) (fun k => q (j k))
      p.val (q i z) hp B₂ values maps left right Rel hactive ?_ ?_ A hleft
    · intro k hmemb
      obtain ⟨y, hy, hyq, B, hB, hD⟩ := htarget (j k) p hmemb
      have hright : ∀ γ v,
          ASDAdjoint.AdjointFiber.toEnd SU2Model (other k γ y) (B v) = B (Zp γ v) := hB
      have hreadB : ∀ v, B (maps k v) =
          op (star (left k y : Matrix2) * (right k y : Matrix2)) (B v) :=
        hD m (seq n)
      exact ⟨y, hy, hyq, B, hright, hreadB⟩
    · intro k r hr y hy heq
      exact hr y hy heq
  exact hresult

end KnotHolonomy.ProofExecution20261113.OriginalEveryStrongPhysicalAnchorActsInOneActualFamilyOfDeterminantPreservingFiberComparisons
