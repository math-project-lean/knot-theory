import KnotHolonomy.ProofExecution20261113.OriginalActualActiveQuotientReadingsDetermineTheStrongGaugedConnectionOnOneCommonWindow
import KnotHolonomy.ProofExecution20261113.OriginalSubordinateCoreWeightsDetermineTheSameNormalizedGaugeInEveryAnchor
import KnotHolonomy.ProofExecution20261113.OriginalClassicalCoverComparisonsNormalizeOnEveryActivePhysicalSubwindow
import KnotHolonomy.ProofExecution20261113.OriginalCompactWeightSupportsHaveActualOrientedAnchorNeighborhoods
import KnotHolonomy.ProofExecution20261113.OriginalCompactPhysicalPairsAdmitOneClassicalComparisonInEitherPermittedTargetLift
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
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization OriginalActualActiveQuotientReadingsDetermineTheStrongGaugedConnectionOnOneCommonWindow OriginalSubordinateCoreWeightsDetermineTheSameNormalizedGaugeInEveryAnchor
open private choose_window_labels lifted_window_in_anchor selected_derivatives_have_one_bound
  restrict_anchor_partition weight_vanishes_or_window_lies_in_pair from
  KnotHolonomy.ProofExecution20261113.OriginalSubordinateCoreWeightsDetermineTheSameNormalizedGaugeInEveryAnchor
set_option maxHeartbeats 724000000
set_option maxRecDepth 158000
set_option synthInstance.maxHeartbeats 5100000
set_option synthInstance.maxSize 6500
set_option backward.isDefEq.respectTransparency.types false
def KnotHolonomy.ProofExecution20261113.OriginalStrongGaugeComparisonsOnTheActualCoverGiveOneNormalizedActedConnectionOnEachAnchor.SameStrongCoreEdges.{u}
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
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let readFrame := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
      let B₂ := Metric.ball (0 : E4) (1 / 8 : ℝ)
      let obs := fun i (γ : ASDAdjoint.Section E) z => readFrame i γ (α i z)
      let q := fun i => proj i ∘ α i
      let U := fun i => U₁ i ∘ ψ
      let Reads := fun i j m n (z : E4) (g : SU2) =>
        ∀ y ∈ B₂, q j y = q i z →
        ∀ (σ : V ≃ₗᵢ[ℝ] V) (T₂ : Matrix2 →L[ℝ] Matrix2) (Φ : SU2 → SU2),
          (∀ γ, obs i γ z = σ (obs j γ y)) →
          (∀ v, T₂ (matrixRead v) = matrixRead (σ v)) →
          (∀ u : SU2, T₂ (u : Matrix2) = (Φ u : Matrix2)) →
          (∀ M N, T₂ (M * N) = T₂ M * T₂ N) →
          (g : Matrix2) = T₂ (star (U j m y : Matrix2) * (U j n y : Matrix2))
      ∀ S₀ : Finset ↥D₀, ∀ ε : ℝ, 0 < ε → ∃ d : ℕ,
        ∀ i ∈ S₀, ∀ x ∈ B₂, q i.val x ∈ closure (O i.val) →
          (∀ (t : ℕ → ℕ), StrictMono t → ∀ j, StrongReadAt 3 x (fun n => b i (t n) j)) ∧
          ∀ j ∈ S₀, (∀ a : P, i.val = .inl a → ∃ c : P, j.val = .inl c) →
            q i.val x ∈ closure (O j.val) →
            ∃ (Y : Set E4) (L : ℕ → E4 → Matrix2),
              IsOpen Y ∧ x ∈ Y ∧ StrongWithRowsAt 3 x L ∧
              (∀ z ∈ Y, ∀ m ≥ d, ∀ n ≥ d, ‖L m z * star (L n z) - 1‖ ≤ ε) ∧
              ∀ m ≥ d, ∀ n ≥ d, ∀ᵐ z ∂(volume : Measure E4).restrict Y,
                ∀ g, Reads i.val j.val m n z g →
                  L m z * star (L n z) =
                    (U i.val m z : Matrix2) * (g : Matrix2) * star (U i.val n z : Matrix2)

def KnotHolonomy.ProofExecution20261113.OriginalStrongGaugeComparisonsOnTheActualCoverGiveOneNormalizedActedConnectionOnEachAnchor.SameStrongAnchorReadings.{u}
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
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let readFrame := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
      let B₂ := Metric.ball (0 : E4) (1 / 8 : ℝ)
      let obs := fun i (γ : ASDAdjoint.Section E) z => readFrame i γ (α i z)
      let valid := fun i : I => Sum.elim (fun a : P => (χ a).target)
        (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
      let V₀ := fun i => α i ⁻¹' valid i
      let q := fun i => proj i ∘ α i
      let U := fun i => U₁ i ∘ ψ
      let e := S4StereographicMetric.basis
      let M := Completion.Ambient disk
      let Reads := fun i j m n (z : E4) (g : SU2) =>
        ∀ y ∈ B₂, q j y = q i z →
        ∀ (σ : V ≃ₗᵢ[ℝ] V) (T₂ : Matrix2 →L[ℝ] Matrix2) (Φ : SU2 → SU2),
          (∀ γ, obs i γ z = σ (obs j γ y)) →
          (∀ v, T₂ (matrixRead v) = matrixRead (σ v)) →
          (∀ u : SU2, T₂ (u : Matrix2) = (Φ u : Matrix2)) →
          (∀ M N, T₂ (M * N) = T₂ M * T₂ N) →
          (g : Matrix2) = T₂ (star (U j m y : Matrix2) * (U j n y : Matrix2))
      ∃ η : ℕ → M → ℝ,
        LocallyFinite (fun n => tsupport (η n)) ∧
        (∀ n p, 0 ≤ η n p ∧ η n p ≤ 1) ∧ (∀ p, ∑ᶠ n, η n p = 1) ∧
        ∀ Z : Set M, IsCompact Z →
        ∃ (J₀ : Finset ℕ) (σ : ↥J₀ → ↥D₀) (Y : Set M)
          (C₀ : Finset (Set M)) (τ : ↥C₀ → ↥J₀),
          IsOpen Y ∧ Z ⊆ Y ∧
          (∀ n : ↥J₀, tsupport (η n.val) ⊆ O (σ n).val) ∧
          (∀ n ∉ J₀, Disjoint Y (tsupport (η n))) ∧
          (∀ p ∈ Y, ∑ n : ↥J₀, η n.val p = 1) ∧
          (∀ p ∈ Z, ∃ W : ↥C₀, p ∈ W.val) ∧
          (∀ W : ↥C₀,
            let i := (σ (τ W)).val
            let X := V₀ i ∩ q i ⁻¹' W.val
            IsOpen W.val ∧ IsCompact (closure W.val) ∧ closure W.val ⊆ Y ∧
              closure W.val ⊆ O i ∧ IsOpen X ∧ X ⊆ B₂ ∧
              ∀ k : ↥J₀, Disjoint (closure W.val) (tsupport (η k.val)) ∨
                (closure W.val ⊆ O (σ k).val ∧
                  ∀ a : P, i = .inl a → ∃ b : P, (σ k).val = .inl b)) ∧
          ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ m ≥ N₀, ∀ t : ℕ → ℕ, StrictMono t →
            (∀ n, N₀ ≤ t n) → ∀ W : ↥C₀,
            let i := (σ (τ W)).val
            let X := V₀ i ∩ q i ⁻¹' W.val
            let w := fun k : ↥J₀ => η k.val ∘ q i
            let L := U i m
            let μ₀ := (volume : Measure E4).restrict X
            let N := fun M : Matrix2 => (Real.sqrt M.det.re)⁻¹ • M
            ∃ (Q H : ℕ → E4 → Matrix2),
              (∀ n, let R := fun z => (U i (t n) z)⁻¹
                    let P := fun k : ↥J₀ => Reads i (σ k).val m (t n)
                    let Q := Q n
                    let H := H n
                    ContDiffOn ℝ 1 (N ∘ H) X ∧
                    (∀ x ∈ X, 0 < (H x).det.re ∧ N (H x) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
                      ‖N (H x) - 1‖ < ε ∧ ∀ k, ‖fderiv ℝ (N ∘ H) x (e k)‖ < ε) ∧
                    ∀ᵐ x ∂μ₀,
                      (∀ i, w i x ≠ 0 → ∃! g, P i x g) ∧
                      (∀ U : ↥J₀ → SU2, (∀ i, w i x ≠ 0 → P i x (U i)) →
                        Q x = ∑ i, w i x • (U i : Matrix2)) ∧
                      H x = (L x : Matrix2) * Q x * (R x : Matrix2) ∧
                      0 < (Q x).det.re ∧ N (Q x) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
                      N (H x) = (L x : Matrix2) * N (Q x) * (R x : Matrix2) ∧
                      N (Q x) = star (L x : Matrix2) * N (H x) * star (R x : Matrix2)) ∧
              ∀ x ∈ X, let A := fun n => N ∘ H n
                       StrongWithRowsAt 3 x A ∧
                       ∀ j, StrongReadAt 3 x (fun n z =>
                         (A n z * b (σ (τ W)) (t n) j z -
                           fderiv ℝ (A n) z (e j)) * star (A n z))

namespace KnotHolonomy.ProofExecution20261113.OriginalStrongGaugeComparisonsOnTheActualCoverGiveOneNormalizedActedConnectionOnEachAnchor

universe u

theorem one_finite_system_of_anchors_recovers_every_strong_normalized_row_on_the_same_physical_core :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (D₀ : Set (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk))
    (α : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → E4 ≃ₜ E4)
    (O : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → Set (Completion.Ambient disk))
    (U₁ : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → ℕ → E4 → SU2)
    (ψ : ℕ → ℕ) (b : ↥D₀ → ℕ → Fin 4 → E4 → Matrix2),
    SameAnchoredCoreWeights S D₀ α O →
    SameClassicalCoreComparisons S (fun i : ↥D₀ => i.val)
      (fun i => α i.val) (fun i => U₁ i.val) ψ (fun i => O i.val) →
    SameStrongCoreEdges S D₀ α O U₁ ψ b →
    SameStrongAnchorReadings S D₀ α O U₁ ψ b := by
  intro Knot disk ν omega S D₀ α O U₁ ψ b hweights hcomparisons hedges
  unfold SameStrongAnchorReadings
  intro G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  let : MeasurableSpace P := borel _
  intro I C χ T proj readFrame B₂ obs valid V₀ q U e M Reads
  unfold SameAnchoredCoreWeights at hweights
  obtain ⟨η, hfinite, hη, htotal, _, hcompact⟩ := hweights
  have hunit : ∀ n p, 0 ≤ η n p ∧ η n p ≤ 1 := by
    intro n p
    exact (hη n).2.2.1 p
  refine ⟨η, hfinite, hunit, htotal, ?_⟩
  intro Z hZ
  obtain ⟨J₀, σ, Y, hopen, hZY, hsub, houtside, hsum,
    ⟨C₀, hcover, hwindow⟩, hcharts⟩ := hcompact Z hZ
  let label : ↥J₀ → I := fun j => (σ j).val
  let orient : ↥J₀ → ↥J₀ → Prop := fun j k =>
    ∀ a : P, label j = .inl a → ∃ b : P, label k = .inl b
  let weight : ↥J₀ → M → ℝ := fun k => η k.val
  obtain ⟨τ, hτ⟩ := choose_window_labels C₀ Y
    (fun j : ↥J₀ => O (label j)) weight orient hwindow
  let A : I → Set E4 := fun i => V₀ i ∩ q i ⁻¹' closure (O i)
  let X : ↥C₀ → Set E4 := fun W =>
    V₀ (label (τ W)) ∩ q (label (τ W)) ⁻¹' W.val
  let w : ↥J₀ → ↥J₀ → E4 → ℝ := fun j k => weight k ∘ q (label j)
  have lifted : ∀ W : ↥C₀,
      let i := label (τ W)
      IsOpen (X W) ∧ X W ⊆ B₂ ∧
        X W ⊆ V₀ i ∩ q i ⁻¹' Y ∧ X W ⊆ A i := by
    intro W i
    obtain ⟨hW, _, hY, hO, _⟩ := hτ W
    obtain ⟨_, hV, hq, _, _, _, _, hB, _⟩ := hcharts i
    exact lifted_window_in_anchor (q i) (V₀ i) B₂ W.val Y (O i)
      hV hq hW hY hO hB
  have physical : ∀ W : ↥C₀,
      let i := label (τ W)
      IsOpen W.val ∧ IsCompact (closure W.val) ∧ closure W.val ⊆ Y ∧
        closure W.val ⊆ O i ∧ IsOpen (X W) ∧ X W ⊆ B₂ ∧
        ∀ k : ↥J₀, Disjoint (closure W.val) (tsupport (weight k)) ∨
          (closure W.val ⊆ O (label k) ∧ orient (τ W) k) := by
    intro W
    obtain ⟨hW, hcl, hY, hO, hbranch⟩ := hτ W
    obtain ⟨hX, hB, _⟩ := lifted W
    exact ⟨hW, hcl, hY, hO, hX, hB, hbranch⟩
  refine ⟨J₀, σ, Y, C₀, τ, hopen, hZY, hsub, houtside, hsum, ?_, physical, ?_⟩
  · intro p hp
    obtain ⟨W, hW, hmem⟩ := hcover p hp
    exact ⟨⟨W, hW⟩, hmem⟩
  have hlocal : ∀ j : ↥J₀, ∃ c : ℝ, 0 ≤ c ∧
      ∀ k, ∀ x ∈ A (label j), ‖fderiv ℝ (w j k) x‖ ≤ c := by
    intro j
    obtain ⟨_, _, _, _, _, _, _, _, hbound⟩ := hcharts (label j)
    exact hbound
  obtain ⟨C₁, hC₁, hderiv⟩ :=
    selected_derivatives_have_one_bound (fun j => A (label j)) w hlocal
  have restricted : ∀ W : ↥C₀,
      let f := w (τ W)
      (∀ k, ContDiffOn ℝ ∞ (f k) (X W) ∧
        ∀ x ∈ X W, 0 ≤ f k x ∧ f k x ≤ 1 ∧ ‖fderiv ℝ (f k) x‖ ≤ C₁) ∧
      (∀ x ∈ X W, (∑ k, f k x) = 1 ∧ (∑ k, fderiv ℝ (f k) x) = 0) := by
    intro W
    let i := label (τ W)
    obtain ⟨_, _, hY, hA⟩ := lifted W
    obtain ⟨_, _, _, _, hw, hs, _⟩ := hcharts i
    have hV : X W ⊆ V₀ i := by
      intro x hx
      exact hx.1
    have hsmooth :
        ∀ k : ↥J₀, ContDiffOn ℝ ∞ (w (τ W) k) (V₀ i) := by
      intro k
      exact (hw k).1
    have hvalues :
        ∀ k : ↥J₀, ∀ x, 0 ≤ w (τ W) k x ∧ w (τ W) k x ≤ 1 := by
      intro k x
      exact hunit k.val (q i x)
    have hbound :
        ∀ k : ↥J₀, ∀ x ∈ A i, ‖fderiv ℝ (w (τ W) k) x‖ ≤ C₁ := by
      intro k x hx
      exact hderiv (τ W) k x hx
    have hrows :
        ∀ x ∈ V₀ i ∩ q i ⁻¹' Y,
          (∑ k, w (τ W) k x) = 1 ∧
          (∑ k, fderiv ℝ (w (τ W) k) x) = 0 := by
      intro x hx
      exact hs x hx
    exact restrict_anchor_partition (w (τ W)) C₁
      (V₀ i) (A i) (V₀ i ∩ q i ⁻¹' Y) (X W)
      hV hA hY hsmooth hvalues hbound hrows
  have branches : ∀ W : ↥C₀, ∀ k : ↥J₀,
      let i := label (τ W)
      (∀ x ∈ X W, w (τ W) k x = 0) ∨
        (orient (τ W) k ∧
          X W ⊆ B₂ ∩ q i ⁻¹' (closure (O i) ∩ closure (O (label k)))) := by
    intro W k i
    obtain ⟨_, _, _, hO, hbranch⟩ := hτ W
    have hq : ∀ x ∈ X W, q i x ∈ W.val := by
      intro x hx
      exact hx.2
    have hbase : closure W.val ⊆ O i := hO
    have hchoice :
        Disjoint (closure W.val) (tsupport (weight k)) ∨
          (closure W.val ⊆ O (label k) ∧ orient (τ W) k) := hbranch k
    have hball : X W ⊆ B₂ := (lifted W).2.1
    exact weight_vanishes_or_window_lies_in_pair
      (q i) W.val (O i) (O (label k)) (X W) B₂ (weight k)
      (orient (τ W) k) hball hq hbase hchoice
  intro ε hε
  obtain ⟨N₀, hN₀⟩ :=
    one_common_index_normalizes_the_actual_active_gauge_readings_on_every_subwindow_of_the_selected_finite_family
      S (fun i : ↥D₀ => i.val) (fun i => α i.val) (fun i => U₁ i.val)
      ψ (fun i => O i.val) hcomparisons σ C₁ hC₁ ε hε
  obtain ⟨δ, hδ, readStrong⟩ :=
    one_uniform_comparison_radius_recovers_every_strong_acted_row_from_the_actual_ae_quotient_partition
  let S₀ : Finset ↥D₀ := Finset.univ.image σ
  have hσ (j : ↥J₀) : σ j ∈ S₀ :=
    Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  unfold SameStrongCoreEdges at hedges
  obtain ⟨d, hd⟩ := hedges S₀ δ hδ
  refine ⟨max N₀ d, ?_⟩
  intro m hm t ht htail W
  have hm₀ : N₀ ≤ m := (le_max_left _ _).trans hm
  have hmd : d ≤ m := (le_max_right _ _).trans hm
  have ht₀ (n : ℕ) : N₀ ≤ t n := (le_max_left _ _).trans (htail n)
  have htd (n : ℕ) : d ≤ t n := (le_max_right _ _).trans (htail n)
  obtain ⟨hsmooth, hpartition⟩ := restricted W
  have readings := fun n : ℕ =>
    hN₀ m hm₀ (t n) (ht₀ n) (τ W) (X W) (w (τ W))
      (lifted W).1 hsmooth hpartition (branches W)
  choose Q H hQ using readings
  refine ⟨Q, H, hQ, ?_⟩
  intro x hx
  let i := label (τ W)
  have hX : IsOpen (X W) := (lifted W).1
  have hB : X W ⊆ B₂ := (lifted W).2.1
  have hball : X W ⊆ Metric.ball (0 : E4) 1 :=
    hB.trans (Metric.ball_subset_ball (by norm_num : (1 / 8 : ℝ) ≤ 1))
  have hcl : q i x ∈ closure (O i) := ((lifted W).2.2.2 hx).2
  have edge := hd (σ (τ W)) (hσ (τ W)) x (hB hx) hcl
  refine readStrong 3 (X W) (w (τ W)) (U i)
    (fun k n => Reads i (label k) m (t n)) m t Q H
    (fun j n => b (σ (τ W)) (t n) j)
    hX hball ht.tendsto_atTop (fun k => (hsmooth k).1)
    (fun z hz => ⟨fun k => ((hsmooth k).2 z hz).1, (hpartition z hz).1⟩)
    (fun n => (hQ n).1.continuousOn) ?_ x hx (edge.1 t ht) ?_
  · intro n
    exact (hQ n).2.2.mono fun z hz => ⟨hz.1, hz.2.1, hz.2.2.1⟩
  · intro k
    rcases branches W k with hzero | ⟨horient, hpair⟩
    · left
      filter_upwards [hX.mem_nhds hx] with z hz
      exact hzero z hz
    · obtain ⟨Y', L', hopen', hx', hstrong, hbound, hread⟩ :=
        edge.2 (σ k) (hσ k) horient (hpair hx).2.2
      exact Or.inr ⟨Y', L', hopen', hx', hstrong,
        fun z hz n => hbound z hz m hmd (t n) (htd n),
        fun n => hread m hmd (t n) (htd n)⟩

end KnotHolonomy.ProofExecution20261113.OriginalStrongGaugeComparisonsOnTheActualCoverGiveOneNormalizedActedConnectionOnEachAnchor
