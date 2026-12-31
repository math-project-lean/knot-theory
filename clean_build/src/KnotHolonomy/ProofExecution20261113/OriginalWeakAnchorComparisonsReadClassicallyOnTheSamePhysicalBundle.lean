import KnotHolonomy.ProofExecution20261113.OriginalCompactAnchorComparisonsHaveTheirActualSmallWeakGaugeEquation
import KnotHolonomy.ProofExecution20261113.OriginalAnchorQuotientsHaveTheirActualPointwiseSmallClassicalGaugeDefect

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
open OriginalNormalizedAnchorsAreOnePointwiseComparisonOnTheActualComplexBundle OriginalSmallAnchorRowsControlTheActualPhysicalGaugeEquationInEveryDirection
set_option maxHeartbeats 105000000
open OriginalCompactAnchorComparisonsHaveTheirActualSmallWeakGaugeEquation OriginalAnchorQuotientsHaveTheirActualPointwiseSmallClassicalGaugeDefect
set_option maxHeartbeats 102000000
def KnotHolonomy.ProofExecution20261113.OriginalWeakAnchorComparisonsReadClassicallyOnTheSamePhysicalBundle.SameClassicalPhysicalErrors.{u}
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (D₀ : Set (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk))
    (α : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → E4 ≃ₜ E4)
    (O : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → Set (Completion.Ambient disk))
    (ψ : ℕ → ℕ) (F : ↥D₀ → ℕ → Fin 4 → E4 → V) : Prop :=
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
        ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ m ≥ N₀, ∀ n ≥ N₀,
          ∃ g : ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p,
            (∀ p v w, E.Hermitian p (g p v) (g p w) = E.Hermitian p v w) ∧
            (∀ p v w, E.Determinant p (g p v) (g p w) = E.Determinant p v w) ∧
            ∀ W : ↥C₀,
              let i := (τ W).val
              let X := V₀ i ∩ q i ⁻¹' W.val
              ∃ Y : E4 → Matrix2,
                ContDiffOn ℝ 1 Y X ∧
                (∀ z ∈ X, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
                  ∀ k, ‖fderiv ℝ Y z (e k) + matrixRead (F (τ W) (ψ m) k z) * Y z -
                    Y z * matrixRead (F (τ W) (ψ n) k z)‖ < ε) ∧
                ∀ᵐ z ∂(volume : Measure E4).restrict X,
                  ∃ p : P, q i z = p.val ∧
                    (∃ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α i z) p A) ∧
                    ∀ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α i z) p A →
                      ∀ v, op (Y z) (A v) =
                        A (g p v)

namespace KnotHolonomy.ProofExecution20261113.OriginalWeakAnchorComparisonsReadClassicallyOnTheSamePhysicalBundle

universe u

private theorem coefficients_on_the_anchor
    {X B : Set E4}
    (hXB : X ⊆ B)
    (A B' : Fin 4 → E4 → V)
    (a b : Fin 4 → E4 → V)
    (ha : (∀ k, ContinuousOn (a k) B) ∧
      ∀ᵐ z ∂(volume : Measure E4).restrict B, ∀ k, a k z = A k z)
    (hb : (∀ k, ContinuousOn (b k) B) ∧
      ∀ᵐ z ∂(volume : Measure E4).restrict B, ∀ k, b k z = B' k z) :
    (∀ k, ContinuousOn (a k) X ∧ ContinuousOn (b k) X) ∧
    (∀ᵐ z ∂(volume : Measure E4).restrict X,
      ∀ k, a k z = A k z ∧ b k z = B' k z) := by
  constructor
  · intro k
    exact ⟨(ha.1 k).mono hXB, (hb.1 k).mono hXB⟩
  · have hleft : ∀ᵐ z ∂(volume : Measure E4).restrict X,
        ∀ k, a k z = A k z :=
      ae_restrict_of_ae_restrict_of_subset hXB ha.2
    have hright : ∀ᵐ z ∂(volume : Measure E4).restrict X,
        ∀ k, b k z = B' k z :=
      ae_restrict_of_ae_restrict_of_subset hXB hb.2
    filter_upwards [hleft, hright] with z hz hz'
    intro k
    exact ⟨hz k, hz' k⟩

private theorem representatives_on_the_anchor
    {X B : Set E4}
    (hXB : X ⊆ B)
    (U W : E4 → SU2)
    (u₀ w₀ : E4 → SU2)
    (hu : (u₀ =ᵐ[(volume : Measure E4).restrict B] U) ∧
      ContDiffOn ℝ 1 (fun z => (u₀ z : Matrix2)) B)
    (hw : (w₀ =ᵐ[(volume : Measure E4).restrict B] W) ∧
      ContDiffOn ℝ 1 (fun z => (w₀ z : Matrix2)) B) :
    (u₀ =ᵐ[(volume : Measure E4).restrict X] U) ∧
    (w₀ =ᵐ[(volume : Measure E4).restrict X] W) ∧
    ContDiffOn ℝ 1 (fun z => (u₀ z : Matrix2)) X ∧
    ContDiffOn ℝ 1 (fun z => (w₀ z : Matrix2)) X := by
  have hleft : ∀ᵐ z ∂(volume : Measure E4).restrict X, u₀ z = U z :=
    ae_restrict_of_ae_restrict_of_subset hXB hu.1
  have hright : ∀ᵐ z ∂(volume : Measure E4).restrict X, w₀ z = W z :=
    ae_restrict_of_ae_restrict_of_subset hXB hw.1
  exact ⟨hleft, hright, hu.2.mono hXB, hw.2.mono hXB⟩

private theorem classical_product_on_the_anchor
    (X : Set E4)
    (hX : IsOpen X)
    (hsmall : X ⊆ Metric.ball (0 : E4) (1 / 8 : ℝ))
    (U W : E4 → SU2)
    (u₀ w₀ : E4 → SU2)
    (H : E4 → Matrix2)
    (A B : Fin 4 → E4 → V)
    (a b : Fin 4 → E4 → V)
    (ε : ℝ) (hε : 0 < ε)
    (hu : (u₀ =ᵐ[(volume : Measure E4).restrict X] U))
    (hw : (w₀ =ᵐ[(volume : Measure E4).restrict X] W))
    (hu₁ : ContDiffOn ℝ 1 (fun z => (u₀ z : Matrix2)) X)
    (hw₁ : ContDiffOn ℝ 1 (fun z => (w₀ z : Matrix2)) X)
    (hH : ContDiffOn ℝ 1 H X)
    (hSU : ∀ z ∈ X, H z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hcont : ∀ k, ContinuousOn (a k) X ∧ ContinuousOn (b k) X)
    (hcoeff : ∀ᵐ z ∂(volume : Measure E4).restrict X,
      ∀ k, a k z = A k z ∧ b k z = B k z) :
    let η := (volume : Measure E4).restrict X
    let e := S4StereographicMetric.basis
    let Y := fun z => star (U z : Matrix2) * H z * (W z : Matrix2)
    let Y₀ := fun z => star (u₀ z : Matrix2) * H z * (w₀ z : Matrix2)
    (∃ D : Fin 4 → E4 → Matrix2,
      (∀ k, MemLp (D k) 2 η ∧ overlapWeakDerivative X Y (D k) k) ∧
      ∀ᵐ z ∂η, ∀ k,
        ‖D k z + matrixRead (A k z) * Y z -
          Y z * matrixRead (B k z)‖ < ε / 2) →
    ContDiffOn ℝ 1 Y₀ X ∧
    (∀ z ∈ X, Y₀ z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      ∀ k, ‖fderiv ℝ Y₀ z (e k) + matrixRead (a k z) * Y₀ z -
        Y₀ z * matrixRead (b k z)‖ < ε) ∧
    (Y₀ =ᵐ[η] Y) := by
  intro η e Y Y₀
  intro hweak
  obtain ⟨D, hD, herr⟩ := hweak
  have hball : X ⊆ OriginalMetricNormalZeroGraphHasItsActualP2Estimate.Ball := by
    apply hsmall.trans
    exact Metric.ball_subset_ball (by norm_num)
  obtain ⟨hclassical, heq, _, hpoint⟩ :=
    the_inverse_middle_forward_product_in_the_same_continuous_frames_is_classical_and_has_small_error_everywhere
      X U W u₀ w₀ H A B a b D ε
      hX hball hε
      hu hw hu₁ hw₁
      hH hSU
      hcont hcoeff
      hD herr
  exact ⟨hclassical, hpoint, heq⟩

private theorem all_frame_readings_of_the_classical_product
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let P := ASDGeometry.Complement S.completion
    let E := S.bundle
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    ∀ (X : Set E4)
      (q : E4 → Completion.Ambient disk)
      (Frame : E4 → ∀ p : P, (E.Fiber p ≃ₗᵢ[ℂ] SU2Model) → Prop)
      (g : ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p)
      (Y₀ Y : E4 → Matrix2),
      (Y₀ =ᵐ[(volume : Measure E4).restrict X] Y) →
      (∀ᵐ z ∂(volume : Measure E4).restrict X,
        ∃ p : P, q z = p.val ∧
          (∃ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame z p A) ∧
          ∀ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame z p A →
            ∀ v, op (Y z) (A v) = A (g p v)) →
      ∀ᵐ z ∂(volume : Measure E4).restrict X,
        ∃ p : P, q z = p.val ∧
          (∃ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame z p A) ∧
          ∀ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame z p A →
            ∀ v, op (Y₀ z) (A v) = A (g p v) := by
  intro P E op
  intro X q Frame g
  intro Y₀ Y heq hread
  filter_upwards [heq, hread] with z hz hphysical
  obtain ⟨p, hp, hexists, hframes⟩ := hphysical
  refine ⟨p, hp, hexists, ?_⟩
  intro A hA v
  calc
    op (Y₀ z) (A v) = op (Y z) (A v) :=
      congrArg (fun T : Matrix2 => op T (A v)) hz
    _ = A (g p v) := hframes A hA v

theorem one_family_of_classical_special_unitary_readings_has_the_actual_pointwise_defect_and_the_same_fiber_values :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (D₀ : Set (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk))
    (α : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → E4 ≃ₜ E4)
    (O : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → Set (Completion.Ambient disk))
    (U₁ : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → ℕ → E4 → SU2)
    (ψ : ℕ → ℕ)
    (A₀ : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) →
      ℕ → Fin 4 → E4 → V),
    let B₂ := Metric.ball (0 : E4) (1 / 8 : ℝ)
    let η := (volume : Measure E4).restrict B₂
    ∀ (F : ↥D₀ → ℕ → Fin 4 → E4 → V) (u₀ : ↥D₀ → ℕ → E4 → SU2),
      (∀ i n, (∀ j, ContinuousOn (F i n j) B₂) ∧
        ∀ᵐ z ∂η, ∀ j, F i n j z = A₀ i.val n j z) →
      (∀ i n, (u₀ i n =ᵐ[η] U₁ i.val (ψ n)) ∧
        ContDiffOn ℝ 1 (fun z => (u₀ i n z : Matrix2)) B₂) →
      SameWeakAnchorErrors S D₀ α O U₁ ψ A₀ →
      SameClassicalPhysicalErrors S D₀ α O ψ F := by
  intro Knot disk ν omega S D₀ α O U₁ ψ A₀
  intro B₂ η F u₀
  intro hF hu₀ hweak
  unfold SameClassicalPhysicalErrors
  intro G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  letI : MeasurableSpace P := borel _
  intro I C χ T
  intro proj obs valid
  intro M Bsmall Frame V₀ q e op
  intro Z hZ
  unfold SameWeakAnchorErrors at hweak
  obtain ⟨C₀, τ, hcover, hwindows, htail⟩ := hweak Z hZ
  refine ⟨C₀, τ, hcover, hwindows, ?_⟩
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨N₀, hN₀⟩ := htail (ε / 2) hhalf
  refine ⟨N₀, ?_⟩
  intro m hm
  intro n hn
  obtain ⟨g, hHerm, hdet, hlocal⟩ := hN₀ m hm n hn
  refine ⟨g, hHerm, hdet, ?_⟩
  intro W
  let i : I := (τ W).val
  let X : Set E4 := V₀ i ∩ q i ⁻¹' W.val
  have hX : IsOpen X :=
    (hwindows W).2.2.2.1
  have hsmall : X ⊆ B₂ :=
    (hwindows W).2.2.2.2
  let U : E4 → SU2 := U₁ i (ψ m)
  let L : E4 → SU2 := U₁ i (ψ n)
  let u : E4 → SU2 := u₀ (τ W) m
  let l : E4 → SU2 := u₀ (τ W) n
  let A : Fin 4 → E4 → V := A₀ i (ψ m)
  let B : Fin 4 → E4 → V := A₀ i (ψ n)
  let a : Fin 4 → E4 → V := F (τ W) (ψ m)
  let b : Fin 4 → E4 → V := F (τ W) (ψ n)
  have hleftRows :
      (∀ j, ContinuousOn (a j) B₂) ∧
      ∀ᵐ z ∂η, ∀ j, a j z = A j z :=
    hF (τ W) (ψ m)
  have hrightRows :
      (∀ j, ContinuousOn (b j) B₂) ∧
      ∀ᵐ z ∂η, ∀ j, b j z = B j z :=
    hF (τ W) (ψ n)
  have hleftGauge :
      (u =ᵐ[η] U) ∧
      ContDiffOn ℝ 1 (fun z => (u z : Matrix2)) B₂ :=
    hu₀ (τ W) m
  have hrightGauge :
      (l =ᵐ[η] L) ∧
      ContDiffOn ℝ 1 (fun z => (l z : Matrix2)) B₂ :=
    hu₀ (τ W) n
  obtain ⟨hcont, hcoeff⟩ :=
    coefficients_on_the_anchor hsmall A B a b
      hleftRows hrightRows
  obtain ⟨hu, hl, hu₁, hl₁⟩ :=
    representatives_on_the_anchor hsmall U L u l
      hleftGauge hrightGauge
  obtain ⟨H, hH, hsize, hrow, hread⟩ := hlocal W
  have hSU : ∀ z ∈ X, H z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    intro z hz
    exact (hsize z hz).1
  let Y : E4 → Matrix2 :=
    fun z => star (U z : Matrix2) * H z * (L z : Matrix2)
  let Y₀ : E4 → Matrix2 :=
    fun z => star (u z : Matrix2) * H z * (l z : Matrix2)
  have hderivative :
      ∃ D : Fin 4 → E4 → Matrix2,
        (∀ k, MemLp (D k) 2 ((volume : Measure E4).restrict X) ∧
          overlapWeakDerivative X Y (D k) k) ∧
        ∀ᵐ z ∂(volume : Measure E4).restrict X, ∀ k,
          ‖D k z + matrixRead (A k z) * Y z -
            Y z * matrixRead (B k z)‖ < ε / 2 :=
    hrow.2
  obtain ⟨hclassical, hpoint, heq⟩ :=
    classical_product_on_the_anchor
      X hX hsmall U L u l H A B a b ε hε
      hu hl hu₁ hl₁ hH hSU hcont hcoeff hderivative
  refine ⟨Y₀, hclassical, hpoint, ?_⟩
  let compatible : E4 → ∀ p : P, (E.Fiber p ≃ₗᵢ[ℂ] SU2Model) → Prop :=
    fun z => Frame i (α i z)
  have hphysical :
      ∀ᵐ z ∂(volume : Measure E4).restrict X,
        ∃ p : P, q i z = p.val ∧
          (∃ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, compatible z p A) ∧
          ∀ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, compatible z p A →
            ∀ v, op (Y z) (A v) = A (g p v) :=
    hread
  exact all_frame_readings_of_the_classical_product
    S X (q i) compatible g Y₀ Y heq hphysical

end KnotHolonomy.ProofExecution20261113.OriginalWeakAnchorComparisonsReadClassicallyOnTheSamePhysicalBundle
