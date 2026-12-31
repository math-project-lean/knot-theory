import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryPhysicalRowsKeepOneActualFrameForTheEntireSequence
import KnotHolonomy.ProofExecution20261113.OriginalCenteredPhysicalRowsRetainOneMetricAndEveryDeckBoundOfTheirSequence
import KnotHolonomy.ProofExecution20261113.OriginalSubcriticalPhysicalDeckAndOrdinaryChartsHaveTheirActualCommonGaugeSubsequence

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

def KnotHolonomy.ProofExecution20261113.OriginalOrdinaryAndCenteredCoverGaugesReadOneActualPhysicalSequence.SameNormalizedPhysicalWindows
    [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))]
    (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X) (δ C E Q C₃ C₆ C_sec : ℝ)
    (ν ell : ℕ) (sgn₀ : ℝ) (c : E4) (K U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V) : Prop :=
    let raw := fun n => nativeObservedEnergyDensity g (A n) (J n)
    let hctr := fun (k : ℤ) (x : E4) => c + integerDeck ν k (x - c)
    ∃ L : E4 ≃L[ℝ] E4,
    let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
    let x₀ := L.symm c
    let g₀ := fun x : E4 => Pᵀ * (g (L x) * P)
    let A₀ := fun (j : ℕ) (i : Fin 4) (x : E4) => ∑ a : Fin 4, P a i • A j a (L x)
    let J₀ := fun (j : ℕ) (i l : Fin 4) (x : E4) =>
      ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b l) • J j a b (L x)
    let centered := fun (k : ℤ) (x : E4) => x₀ + integerDeck ν k (x - x₀)
    let F₀ := fun j x => curvatureRow (fun i => A₀ j i x) (fun i l => J₀ j i l x)
    let d₀ := fun x : E4 => Real.sqrt ((g₀ x).det)
    0 < sgn₀ * P.det ∧ P.det = LinearMap.det L.toLinearEquiv.toLinearMap ∧
    (∀ (k : ℤ) x, L (centered k x) = hctr k (L x)) ∧
    g₀ x₀ = 1 ∧ Measurable g₀ ∧
    (∀ i l, ContinuousOn (fun x => g₀ x i l) (L ⁻¹' K)) ∧
    (∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x => g₀ x i j) (L ⁻¹' U)) ∧
    (∀ x ∈ L ⁻¹' K, (g₀ x).PosDef) ∧
    ((∀ (k : ℤ) x, x ∈ L ⁻¹' U → centered k x ∈ L ⁻¹' U → ∀ i j : Fin 4,
        g₀ (centered k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
          integerRotationEntry ν k i p * g₀ x p q * integerRotationEntry ν k j q) ∧
      (∀ j (k : ℤ) i, A₀ j i =ᵐ[((volume : Measure E4).restrict (L ⁻¹' U))] fun x =>
        ∑ l : Fin 4, integerRotationEntry ν k l i •
          actualAd (integerLift ν ell k)⁻¹ (A₀ j l (centered k x)))) ∧
    ∃ M : ℝ, 0 ≤ M ∧
    (∀ j p, MemLp (fun x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ j x)) p)
        ⊤ (physicalVolume (L ⁻¹' U) d₀) ∧
        eLpNorm (fun x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ j x)) p)
          ⊤ (physicalVolume (L ⁻¹' U) d₀) ≤ ENNReal.ofReal M) ∧
      let ξ₀ := fun j x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ j x))
      ∃ e : ℕ → E4 → ℝ,
      (∀ j, Integrable (e j) (volume : Measure E4) ∧
        e j =ᵐ[(volume : Measure E4).restrict (L ⁻¹' U)] fun x =>
          protectedCurvatureDensity (d₀ x) g₀ x (F₀ j x)) ∧
      ∀ (r : ℕ → ℝ), Tendsto r atTop (𝓝 0) → (∀ n, 0 < r n) →
      ∀ᶠ n in atTop,
        let t := r n
        let ψ := fun x : E4 => x₀ + t • x
        (∀ j (Q : Set E4), MeasurableSet Q → Q ⊆ ClosedBall →
          (∫ x in Q, t^4 * e j (ψ x)) = ∫ y in (L ∘ ψ) '' Q, raw j y) ∧
        0 < t ∧ t ≤ 1 ∧ ψ '' ClosedBall ⊆ L ⁻¹' U ∧
        ∃ (g G : MetricField) (d : E4 → ℝ) (normal : Sphere → Fin 4 → ℝ),
          (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) ∧
          (∀ x ∈ ClosedBall, (g x).PosDef ∧ g x = g₀ (ψ x) ∧ (1 / 2 : ℝ) ≤ d x ∧ d x ≤ 2) ∧
          physicalCoefficientRows g d G normal ∧
          (∀ k x, ψ (integerDeck ν k x) = centered k (ψ x)) ∧
          (∀ (k : ℤ) x, x ∈ ClosedBall → ∀ i j : Fin 4,
            G (integerDeck ν k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
              integerRotationEntry ν k i p * G x p q * integerRotationEntry ν k j q) ∧
          ∃ (Axs : ℕ → Fin 4 → X) (Fs : ℕ → Curvature 2) (vs : ℕ → GaugeSecondJet)
            (Us : ℕ → E4 → SU2) (as_ : ℕ → Fin 4 → X) (as₄ : ℕ → Fin 4 → Lp V 4 μ),
          (∀ j : ℕ,
            let Ain := Axs j
            let F := Fs j
            let v := vs j
            let U := Us j
            let a := as_ j
            let a₄ := as₄ j
            let eStage := fun x : E4 => t ^ 4 * e j (ψ x)
            let ξ := fun (x : E4) (p : Fin 6) => t ^ 2 • ξ₀ j (ψ x) p
          (∀ i, (fun x : E4 => (Ain i).val.1 x) =ᵐ[μ] fun x => t • A₀ j i (ψ x)) ∧
          (∀ k i, (fun x : E4 => (Ain i).val.2 k x) =ᵐ[μ] fun x => t ^ 2 • J₀ j k i (ψ x)) ∧
          (∀ i l, (fun x : E4 => F i l x) =ᵐ[μ] fun x => t ^ 2 • F₀ j (ψ x) i l) ∧
          actualWeakBallCurvatureEnergy g d F = ENNReal.ofReal (∫ x in Ball, eStage x) ∧
          weakMatrixSecond v ∧ Measurable U ∧
          ((fun x : E4 => v.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) ∧
          (∀ k : ℤ, (fun x : E4 => U (integerDeck ν k x)) =ᵐ[μ]
            fun x => integerLift ν ell k * U x * (integerLift ν ell k)⁻¹) ∧
          (∀ᵐ x ∂μ, ∀ i, v.2.1 i x =
            (U x : Matrix2) * matrixRead ((Ain i).val.1 x) -
              matrixRead ((a i).val.1 x) * (U x : Matrix2)) ∧
          traceNormal tr normal a =ᵐ[σ] (0 : Sphere → V) ∧
          metricDelta d G (fun i => (a i).val) =ᵐ[μ] (0 : E4 → V) ∧
          (∀ i, (fun x : E4 => a₄ i x) =ᵐ[μ] fun x => (a i).val.1 x) ∧
          ‖a₄‖ < δ ∧
          ‖(fun i => (a i).val)‖ + ‖a₄‖ ≤ C * Real.sqrt (actualWeakBallCurvatureEnergy g d F).toReal ∧
          (∀ᵐ x ∂μ, ∀ i j,
            curvatureRow (fun k => (a k).val.1 x) (fun k l => (a l).val.2 k x) i j =
              actualAd (U x) (F i j x)) ∧
          (∀ p, MemLp (fun x => ξ x p) ⊤ (physicalVolume Ball d) ∧
            eLpNorm (fun x => ξ x p) ⊤ (physicalVolume Ball d) ≤ ENNReal.ofReal (t ^ 2 * M)) ∧
          (∀ᵐ x ∂physicalVolume Ball d, ∀ p,
            ‖ξ x p‖ ≤ t ^ 2 * M ∧
              positiveProjectedPair (g x) (nativePairRead (fun i j => F i j x)) p = ξ x p) ∧
          (fun x => protectedCurvatureDensity (d x) g x
            (curvatureRow (fun k => (a k).val.1 x) (fun k l => (a l).val.2 k x))) =ᵐ[μ] eStage ∧
          SamePhysicalLocalW16 basisColor a a₄ d E 8 Q C₃ C₆ C_sec M) ∧
          ∀ K : Set E4, IsCompact K → K ⊆ innerBall →
          ∃ H : ℝ, 0 ≤ H ∧
      ∃ (w : ℕ → Fin m → Fin 4 → (BoundedContinuousFunction K ℝ)) (s : ℕ → ℕ) (l : Fin m → Fin 4 → (BoundedContinuousFunction K ℝ))
          (W : ℕ → Fin 4 → (BoundedContinuousFunction K V)) (A : Fin 4 → (BoundedContinuousFunction K V)),
        SameHolderTransfer (H) (fun n => fieldColor basisColor (as_ n)) w s l ∧
        (∀ n i x, W n i x = ∑ c : Fin m, w n c i x • basisColor c) ∧
        (∀ i x, A i x = ∑ c : Fin m, l c i x • basisColor c) ∧
        (∀ n i, ∀ᵐ x ∂physicalVolume K d, ∀ hx : x ∈ K, W n i ⟨x,hx⟩ = (as_ n i).val.1 x) ∧
        ∀ i, Tendsto (fun n => W (s n) i) atTop (nhds (A i))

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

namespace KnotHolonomy.ProofExecution20261113.OriginalOrdinaryAndCenteredCoverGaugesReadOneActualPhysicalSequence

universe u

private theorem ordinaryEnergyFromPositiveOrder (ν : ℕ) (hν : 0 < ν)
    (t E₀ : ℝ) (hmass : (ν : ℝ) * (t ^ 2 / 2) ≤ E₀) :
    t ^ 2 / 2 ≤ E₀ := by
  have hone : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hν
  have ht : 0 ≤ t ^ 2 / 2 := by positivity
  exact (le_mul_of_one_le_left ht hone).trans hmass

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
    (hu : IsOpen U) (hcU : c ∈ U) :
    ∃ R : ℝ, 0 < R ∧ R < Real.pi ∧ Metric.closedBall c R ⊆ U := by
  obtain ⟨b,hb,hbU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds hcU)
  let R := min b (Real.pi / 2)
  have hR : 0 < R := lt_min hb (half_pos Real.pi_pos)
  have hπ : R < Real.pi := (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos)
  have hRU : Metric.closedBall c R ⊆ U :=
    (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hbU
  exact ⟨R,hR,hπ,hRU⟩

set_option maxHeartbeats 2000000 in
theorem every_ordinary_point_and_every_axis_center_have_the_same_normalized_gauge_windows_for_the_original_sequence :
  (
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V),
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
    ∀ (hG : S.GeometryConditions), 0 < ν →
      ∀ (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm E)
        (f : ℕ → Lp ActualReadVector 2 S.measure) (M E₀ : ℝ),
        0 ≤ M → 0 ≤ E₀ → E₀ < 4 * Real.pi^2 →
        (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
        (∀ n, (fun q => f n q) =ᵐ[S.measure] readOriginalFullCurvature S (F n)) →
        (∀ n, (ν : ℝ) * (‖f n‖ ^ 2 / 2) ≤ E₀) →
        (∀ n, ∀ᵐ q ∂S.measure, ‖readOriginalFullCurvature S
          (ASDClosedGraph.selfDualPart E S.metricData.metric (F n)) q‖ ≤ M) →
      (∀ a : ASDGeometry.Complement G,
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
          0 < R ∧ K ⊆ U ∧ (sgn₀ = 1 ∨ sgn₀ = -1) ∧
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
          SameNormalizedPhysicalWindows m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec 1 0 sgn₀ c K O g A D) ∧
      ∀ s : Completion.Surface disk,
        let e := S4StereographicMetric.basis
        let C := S.atlas.charts s
        let c := C.chart.chart.symm (Completion.surfaceMap disk s)
        let U := ASDGeometry.uniformizingSource G ν C.chart
        let gC := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s)
        let gram := CovariantSobolev.metricGram gC
        ∃ R : ℝ, 0 < R ∧ R < Real.pi ∧ ASDGeometry.normalProjection c = 0 ∧
          Metric.closedBall c R ⊆ U ∧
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
          SameNormalizedPhysicalWindows m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec ν C.ell sgn₀ c K₀ O gram A D
  ) := by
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
  intro hG hν x F f M E₀ hM hE hsmall hx hf hmass hself
  refine And.intro ?_ ?_
  · intro a χ T U e b c
    have hordinary (n : ℕ) : ‖f n‖ ^ 2 / 2 ≤ E₀ :=
      ordinaryEnergyFromPositiveOrder ν hν ‖f n‖ E₀ (hmass n)
    have frameWitnesses :=
      one_actual_ordinary_frame_keeps_the_completed_connection_representatives_and_every_signed_projection_bound
        S hG a x F f M E₀ hM hE hsmall hx hf hordinary hself
    refine Exists.elim frameWitnesses (fun R frameTail0 => ?_)
    refine Exists.elim frameTail0 (fun sgn₀ frameTail1 => ?_)
    refine Exists.elim frameTail1 (fun g frameTail2 => ?_)
    refine Exists.elim frameTail2 (fun r frameTail3 => ?_)
    refine Exists.elim frameTail3 (fun h frameTail4 => ?_)
    refine Exists.elim frameTail4 (fun k frameTail5 => ?_)
    refine Exists.elim frameTail5 (fun Fref ordinary => ?_)
    refine ⟨R, sgn₀, g, r, h, k, Fref, ?_⟩
    intro K O A D
    have metricData := ordinary.2.2.2
    have reference := metricData.2.2.2.2
    have affine := reference.2.2.2
    have energy := affine.2.2.2
    refine ⟨ordinary.1, ordinary.2.1, ordinary.2.2.1,
      metricData.1, metricData.2.1, metricData.2.2.1, metricData.2.2.2.1,
      reference.1, reference.2.1, reference.2.2.1, ?_⟩
    have hKχ : K ⊆ χ.target := ordinary.2.1.trans inter_subset_left
    have hOK : O ⊆ K := Metric.ball_subset_closedBall
    have hgs := metricData.2.2.1
    have projection := energy.2.2.2
    have step := windows 1 0 sgn₀ c K O O g A D E₀
      (isCompact_closedBall _ _) Metric.isOpen_ball Metric.isOpen_ball
      (Subset.refl O) hOK (Metric.mem_ball_self ordinary.1) ordinary.2.2.1 metricData.1
      (fun i j => (hgs i j).continuousOn.mono hKχ)
      (fun i j => (hgs i j).mono (hOK.trans hKχ)) (fun z _ => metricData.2.1 z)
      affine.1 affine.2.1 (Or.inl ⟨rfl, rfl⟩) energy.1 hE energy.2.1 hsmall
    set_option backward.isDefEq.respectTransparency true in
    have winOrd := step (by
      with_reducible_and_instances exact projection)
    unfold SameNormalizedPhysicalWindows
    set_option backward.isDefEq.respectTransparency true in
    with_reducible_and_instances exact winOrd
  intro s e C c U gC gram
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
  obtain ⟨R, radius⟩ := closedAxisWindow c U hu hcU
  have hR := radius.1
  refine ⟨R, hR, radius.2.1, hc, radius.2.2, ?_⟩
  intro K₀ O
  have hKO : K₀ ⊆ Metric.ball c R := Metric.closedBall_subset_ball (half_lt_self hR)
  have hOK : O ⊆ K₀ := Metric.ball_subset_closedBall
  have hK : IsCompact K₀ := isCompact_closedBall _ _
  have hO : IsOpen O := Metric.isOpen_ball
  have hcO : c ∈ O := Metric.mem_ball_self (half_pos hR)
  have axisWitnesses :=
    the_actual_centered_cover_supplies_its_deck_invariant_sequence_with_all_original_representatives_and_projection_bounds
      S hG s R hc hν hR radius.2.1 radius.2.2 K₀ O hK hKO hO hOK hcO
      x F f M E₀ hM hE hsmall hx hf hmass hself
  refine Exists.elim axisWitnesses (fun sgn₀ axisTail0 => ?_)
  refine Exists.elim axisTail0 (fun A axisTail1 => ?_)
  refine Exists.elim axisTail1 (fun D cover => ?_)
  have physical := cover.2.2.2.2
  have affine := physical.2
  have deck := affine.2.2.2.2
  have energy := deck.2.2
  refine ⟨sgn₀, A, D, cover.1, physical.1, ?_⟩
  have hgs := cover.2.2.1
  letI : NeZero ν := ⟨Nat.ne_of_gt hν⟩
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

end KnotHolonomy.ProofExecution20261113.OriginalOrdinaryAndCenteredCoverGaugesReadOneActualPhysicalSequence
