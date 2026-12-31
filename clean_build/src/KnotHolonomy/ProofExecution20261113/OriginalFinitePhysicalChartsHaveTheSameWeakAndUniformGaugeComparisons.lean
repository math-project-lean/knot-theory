import KnotHolonomy.ProofExecution20261113.OriginalCompactChartFamiliesShareFinitelyManyGenuineBufferedLifts
import KnotHolonomy.ProofExecution20261113.OriginalFiniteTransitionsCompareTheActualGaugePairsInTheirOwnFrames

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
def KnotHolonomy.ProofExecution20261113.OriginalFinitePhysicalChartsHaveTheSameWeakAndUniformGaugeComparisons.SameCompactFrameComparisons.{u, v}
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    {J₀ : Type v} (ζ : J₀ → ASDGeometry.Complement S.completion ⊕ Completion.Surface disk)
    (A : J₀ → ℕ → Fin 4 → E4 → V)
    (M : J₀ → E4 ≃L[ℝ] E4) (t : J₀ → ℝ) (α : J₀ → E4 ≃ₜ E4)
    (a₁ : J₀ → ℕ → Fin 4 → E4 → V) (U₁ : J₀ → ℕ → E4 → SU2)
    (φ : ℕ → ℕ) (Ubase : J₀ → Set (Completion.Ambient disk)) : Prop :=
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
      let obs := fun i (γ : ASDAdjoint.Section E) z => readFrame (ζ i) γ (α i z)
      let A₁ := fun i (n : ℕ) (j : Fin 4) z =>
        t i • ∑ k : Fin 4, (M i (S4StereographicMetric.basis j)).ofLp k • A i n k (α i z)
      let orient := fun i j => ∀ a : P, ζ i = .inl a → ∃ b : P, ζ j = .inl b
      let q₀ := fun i => proj (ζ i) ∘ α i
      let Label := (OpenPartialHomeomorph E4 E4) × (E4 → V ≃ₗᵢ[ℝ] V) × (Fin 4 → E4 → V)
      let Edge := (J₀ × J₀) × Label × E4 × ℝ
      ∃ Λ : Set Edge,
      let I₁ := ↥Λ
      let src := fun i : I₁ => i.val.1.1
      let dst := fun i : I₁ => i.val.1.2
      let F := fun i : I₁ => i.val.2.1.1
      let τ := fun i : I₁ => i.val.2.1.2.1
      let b₀ := fun i : I₁ => i.val.2.1.2.2
      let O := fun i : I₁ => Metric.ball i.val.2.2.1 (2 * i.val.2.2.2)
      let K := fun i : I₁ => Metric.closedBall i.val.2.2.1 i.val.2.2.2
      let U := fun i => U₁ (src i) ∘ φ
      let U' := fun i => U₁ (dst i) ∘ φ
      let a := fun i => a₁ (src i) ∘ φ
      let b := fun i => a₁ (dst i) ∘ φ
      let J := fun i => closure (O i)
      let D := fun i => F i '' J i
      let ν := fun i => (volume : Measure E4).restrict (O i)
      let P := fun i (k j : Fin 4) (x : E4) =>
        (fderiv ℝ (fun z => F i z) x (S4StereographicMetric.basis k)).ofLp j
      let y := fun i (n : ℕ) (k : Fin 4) (x : E4) =>
        τ i x (∑ j : Fin 4, P i k j x • b i n j (F i x)) + b₀ i k x
      let L₀ := fun i x => (τ i x).toContinuousLinearEquiv.toContinuousLinearMap
      let e := S4StereographicMetric.basis
      Λ.Countable ∧
      (∀ i : I₁, orient (src i) (dst i) ∧ 0 < i.val.2.2.2 ∧
        ∀ z ∈ (F i).source, q₀ (src i) z = q₀ (dst i) (F i z)) ∧
      (∀ i j, orient i j → ∀ z ∈ B₂, ∀ y ∈ B₂, q₀ i z = q₀ j y →
        ∃ e : I₁, src e = i ∧ dst e = j ∧ z ∈ interior (K e) ∧ F e z = y) ∧
      (∀ i j, orient i j → ∀ Z : Set E4, IsCompact Z → Z ⊆ B₂ →
        (∀ z ∈ Z, ∃ y ∈ B₂, q₀ i z = q₀ j y) →
        ∃ D₀ : Finset I₁, (∀ e ∈ D₀, src e = i ∧ dst e = j) ∧
          ∀ z ∈ Z, ∃ e ∈ D₀, z ∈ interior (K e)) ∧
      (∀ S₀ : Finset J₀, ∃ E₀ : Finset I₁,
        (∀ e ∈ E₀, src e ∈ S₀ ∧ dst e ∈ S₀) ∧
        ∀ i ∈ S₀, ∀ j ∈ S₀, orient i j → ∀ z ∈ B₂,
          q₀ i z ∈ closure (Ubase i) ∩ closure (Ubase j) →
          ∃ e ∈ E₀, src e = i ∧ dst e = j ∧ z ∈ interior (K e) ∧
            F e z ∈ B₂ ∧ q₀ i z = q₀ j (F e z)) ∧
      (∀ i x, x ∈ O i → ∀ γ, obs (src i) γ x = τ i x (obs (dst i) γ (F i x))) ∧
      (∀ i, ContDiffOn ℝ ∞ (F i) (F i).source ∧
        ContDiffOn ℝ ∞ (F i).symm (F i).target ∧ IsOpen (O i) ∧
        J i ⊆ B₂ ∩ (F i).source ∧ D i ⊆ B₂ ∧ ContDiffOn ℝ ∞ (L₀ i) (F i).source ∧
        (∀ k, ContDiffOn ℝ ∞ (b₀ i k) (F i).source) ∧ IsCompact (K i)) ∧
      (∀ i, ∀ᵐ x ∂ν i, ∃ M : Matrix2, star M * M = 1 ∧ M * star M = 1 ∧
        ∀ v : V, matrixRead (τ i x v) = M * matrixRead v * star M) ∧
      (∀ i, ∀ᵐ x ∂ν i, ∀ k v, (fderiv ℝ (L₀ i) x (e k)) v = bracket (τ i x v) (b₀ i k x)) ∧
      (∀ i n, ∀ᵐ x ∂ν i, ∀ k, A₁ (src i) n k x =
        τ i x (∑ j : Fin 4, P i k j x • A₁ (dst i) n j (F i x)) + b₀ i k x) ∧
      ∃ hKO : ∀ i, K i ⊆ O i,
        ∃ (u : ∀ i, ℕ → Fin 4 → (↥(J i) →ᵇ V)) (v : ∀ i, ℕ → Fin 4 → (↥(D i) →ᵇ V))
        (p : ∀ i, Fin 4 → (↥(J i) →ᵇ V)) (q : ∀ i, Fin 4 → (↥(D i) →ᵇ V)),
        let X := fun i (x : ↥(K i)) => (⟨x.1, subset_closure (hKO i x.property)⟩ : ↥(J i))
        let Z := fun i (x : ↥(K i)) =>
          (⟨F i x, Set.mem_image_of_mem (F i) (X i x).property⟩ : ↥(D i))
        (∀ i n k, ∀ᵐ x ∂(volume : Measure E4).restrict (J i),
          ∀ hx : x ∈ J i, u i n k ⟨x,hx⟩ = a i n k x) ∧
        (∀ i n j, ∀ᵐ x ∂(volume : Measure E4).restrict (D i),
          ∀ hx : x ∈ D i, v i n j ⟨x,hx⟩ = b i n j x) ∧
        (∀ i k, Tendsto (fun n => u i n k) atTop (𝓝 (p i k))) ∧
        (∀ i j, Tendsto (fun n => v i n j) atTop (𝓝 (q i j))) ∧
        ∃ (T : I₁ → E4 → Matrix2 →L[ℝ] Matrix2) (Ψ : I₁ → E4 → SU2 → SU2),
          let h := fun i n => overlapGaugeValue (U i n) (fun x => Ψ i x (U' i n (F i x)))
          let R := fun i n => overlapRelativeRow (h i n) (a i n) (y i n)
          (∀ i, ContDiffOn ℝ ∞ (T i) (F i).source ∧
            (∀ x v, T i x (matrixRead v) = matrixRead (τ i x v)) ∧
            ∀ x ∈ O i, (∀ w : SU2, T i x (w : Matrix2) = (Ψ i x w : Matrix2)) ∧
              ∀ M N : Matrix2, T i x (M * N) = T i x M * T i x N) ∧
          (∀ i n, MemLp (h i n) ⊤ (ν i) ∧
            ∀ k, MemLp (R i n k) ⊤ (ν i) ∧ overlapWeakDerivative (O i) (h i n) (R i n k) k) ∧
          ∀ s : ℕ → ℕ, StrictMono s →
            ∃ (r : ℕ → ℕ) (L : ∀ i, OverlapWindowLimit (K i)), StrictMono r ∧ StrictMono (φ ∘ s ∘ r) ∧
              let U₂ := fun i => U i ∘ s ∘ r
              let W₂ := fun i => U' i ∘ s ∘ r
              let h₂ := fun i => h i ∘ s ∘ r
              let D₂ := fun i => R i ∘ s ∘ r
              let H := fun i m n x => h₂ i m x * star (h₂ i n x)
              let J₂ := fun i m n k x => D₂ i m k x * star (h₂ i n x) + h₂ i m x * star (D₂ i n k x)
              let w := fun i m n (x : ↥(K i)) => (L i).rep m x * star ((L i).rep n x)
              let t₂ := fun i m n k (x : ↥(K i)) =>
                (L i).firstRep m k x * star ((L i).rep n x) + (L i).rep m x * star ((L i).firstRep n k x)
              (∀ i, OverlapWindowLimitOf (h i ∘ s ∘ r) (R i ∘ s ∘ r) (L i) ∧
                (∀ x ∈ interior (K i), onAmbient (L i).value x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
                (∀ n k x, (L i).firstRep n k x =
                  (L i).rep n x * matrixRead (τ i x (∑ j : Fin 4, P i k j x • v i (s (r n)) j (Z i x)) + b₀ i k x) -
                    matrixRead (u i (s (r n)) k (X i x)) * (L i).rep n x) ∧
                ∀ k x, (L i).firstValue k x =
                  (L i).value x * matrixRead (τ i x (∑ j : Fin 4, P i k j x • q i j (Z i x)) + b₀ i k x) -
                    matrixRead (p i k (X i x)) * (L i).value x) ∧
              (∀ i m n, (∀ x ∈ O i, H i m n x = (U₂ i m x : Matrix2) *
                  T i x (star (W₂ i m (F i x) : Matrix2) * (W₂ i n (F i x) : Matrix2)) * star (U₂ i n x : Matrix2)) ∧
                MemLp (H i m n) ⊤ (ν i) ∧
                (∀ k, MemLp (J₂ i m n k) 6 (ν i) ∧ overlapWeakDerivative (O i) (H i m n) (J₂ i m n k) k) ∧
                Continuous (w i m n) ∧ (∀ k, Continuous (t₂ i m n k)) ∧
                ∀ᵐ x ∂(volume : Measure E4).restrict (K i), ∀ hx : x ∈ K i,
                  w i m n ⟨x,hx⟩ = H i m n x ∧ ∀ k, t₂ i m n k ⟨x,hx⟩ = J₂ i m n k x) ∧
              (∀ S₀ : Finset J₀, ∃ E₀ : Finset I₁,
                (∀ e ∈ E₀, src e ∈ S₀ ∧ dst e ∈ S₀) ∧
                (∀ i ∈ S₀, ∀ j ∈ S₀, orient i j → ∀ z ∈ B₂,
                  q₀ i z ∈ closure (Ubase i) ∩ closure (Ubase j) →
                  ∃ e ∈ E₀, src e = i ∧ dst e = j ∧ z ∈ interior (K e) ∧
                    F e z ∈ B₂ ∧ q₀ i z = q₀ j (F e z)) ∧
                ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ i ∈ E₀,
                  ∀ x : ↥(K i), x.val ∈ interior (K i) →
                    ‖w i m n x - 1‖ < ε ∧ ∀ k, ‖t₂ i m n k x‖ < ε) ∧
              ∀ (i j k : I₁) (W : Set E4),
                src i = src k → dst i = src j → dst j = dst k →
                IsOpen W → W ⊆ K i → F i '' W ⊆ K j → W ⊆ K k →
                (∀ x ∈ W, F j (F i x) = F k x) →
                (∀ n x, x ∈ W → onAmbient ((L i).rep n) x * T i x (onAmbient ((L j).rep n) (F i x)) =
                  onAmbient ((L k).rep n) x) ∧
                ∀ x ∈ W, onAmbient (L i).value x * T i x (onAmbient (L j).value (F i x)) =
                  onAmbient (L k).value x

namespace KnotHolonomy.ProofExecution20261113.OriginalFinitePhysicalChartsHaveTheSameWeakAndUniformGaugeComparisons

universe u v

private theorem buffered_open_sets_lie_in_the_unit_ball
    {I : Type v}
    (O K : I → Set E4)
    (F : I → OpenPartialHomeomorph E4 E4)
    (hOpen : ∀ i, IsOpen (O i))
    (hInside : ∀ i, closure (O i) ⊆
      Metric.ball (0 : E4) (1 / 8 : ℝ) ∩ (F i).source)
    (hCompact : ∀ i, IsCompact (K i))
    (hKO : ∀ i, K i ⊆ O i) :
    ∀ i, IsOpen (O i) ∧ O i ⊆ Ball ∧ IsCompact (K i) ∧ K i ⊆ O i := by
  intro i
  refine ⟨hOpen i, ?_, hCompact i, hKO i⟩
  intro x hx
  have hxJ : x ∈ closure (O i) := subset_closure hx
  have hxSmall : x ∈ Metric.ball (0 : E4) (1 / 8 : ℝ) :=
    (hInside i hxJ).1
  have hdist : dist x (0 : E4) < 1 / 8 :=
    Metric.mem_ball.mp hxSmall
  show x ∈ Metric.ball (0 : E4) 1
  exact Metric.mem_ball.mpr (hdist.trans (by norm_num))

private theorem simultaneous_weak_rows_in_the_selected_frames
    {I : Type v}
    (O : I → Set E4)
    (F : I → OpenPartialHomeomorph E4 E4)
    (U W : I → ℕ → E4 → SU2)
    (Ψ : I → E4 → SU2 → SU2)
    (R : I → ℕ → Fin 4 → E4 → Matrix2)
    (s r : ℕ → ℕ)
    (hweak :
      let μ₀ := fun i => (volume : Measure E4).restrict (O i)
      let h := fun i n => overlapGaugeValue (U i n)
        (fun x => Ψ i x (W i n (F i x)))
      ∀ i n, MemLp (h i n) ⊤ (μ₀ i) ∧
        ∀ k, MemLp (R i n k) ⊤ (μ₀ i) ∧
          overlapWeakDerivative (O i) (h i n) (R i n k) k) :
    let μ₀ := fun i => (volume : Measure E4).restrict (O i)
    let U₂ := fun i => U i ∘ s ∘ r
    let W₂ := fun i => W i ∘ s ∘ r
    let h₂ := fun i n => overlapGaugeValue (U₂ i n)
      (fun x => Ψ i x (W₂ i n (F i x)))
    let D₂ := fun i => R i ∘ s ∘ r
    ∀ i n, MemLp (h₂ i n) ⊤ (μ₀ i) ∧
      ∀ k, MemLp (D₂ i n k) ⊤ (μ₀ i) ∧
        overlapWeakDerivative (O i) (h₂ i n) (D₂ i n k) k := by
  intro μ₀ U₂ W₂ h₂ D₂ i n
  have hsample := hweak i (s (r n))
  refine ⟨hsample.1, ?_⟩
  intro k
  exact hsample.2 k

private theorem first_value_in_the_two_limiting_frames
    {I : Type v}
    (K J D : I → Set E4)
    (X : ∀ i, ↥(K i) → ↥(J i))
    (Z : ∀ i, ↥(K i) → ↥(D i))
    (τ : I → E4 → V ≃ₗᵢ[ℝ] V)
    (P : I → Fin 4 → Fin 4 → E4 → ℝ)
    (b₀ : I → Fin 4 → E4 → V)
    (p : ∀ i, Fin 4 → (↥(J i) →ᵇ V))
    (q : ∀ i, Fin 4 → (↥(D i) →ᵇ V))
    (L : ∀ i, OverlapWindowLimit (K i))
    (hfirst : ∀ i k x, (L i).firstValue k x =
      (L i).value x * matrixRead
        (τ i x (∑ j : Fin 4, P i k j x • q i j (Z i x)) + b₀ i k x) -
        matrixRead (p i k (X i x)) * (L i).value x) :
    ∀ i k x, ∃ a b : V, (L i).firstValue k x =
      (L i).value x * matrixRead b - matrixRead a * (L i).value x := by
  intro i k x
  let a : V := p i k (X i x)
  let pulled : V := ∑ j : Fin 4, P i k j x • q i j (Z i x)
  let b : V := τ i x pulled + b₀ i k x
  exact ⟨a, b, hfirst i k x⟩

private theorem one_cutoff_on_the_original_finite_cover
    {I : Type v} {J₀ : Type u}
    (src dst : I → J₀)
    (K : I → Set E4)
    (w : ∀ i, ℕ → ℕ → ↥(K i) → Matrix2)
    (t₂ : ∀ i, ℕ → ℕ → Fin 4 → ↥(K i) → Matrix2)
    (S₀ : Finset J₀)
    (covers : Finset I → Prop)
    (hcover : ∃ E₀ : Finset I,
      (∀ e ∈ E₀, src e ∈ S₀ ∧ dst e ∈ S₀) ∧ covers E₀)
    (hlate : ∀ (E : Finset I) (ε : ℝ), 0 < ε →
      ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ i ∈ E,
        ∀ x : ↥(K i), x.val ∈ interior (K i) →
          ‖w i m n x - 1‖ < ε ∧ ∀ k, ‖t₂ i m n k x‖ < ε) :
    ∃ E₀ : Finset I,
      (∀ e ∈ E₀, src e ∈ S₀ ∧ dst e ∈ S₀) ∧
      covers E₀ ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ i ∈ E₀,
          ∀ x : ↥(K i), x.val ∈ interior (K i) →
            ‖w i m n x - 1‖ < ε ∧ ∀ k, ‖t₂ i m n k x‖ < ε := by
  obtain ⟨E₀, hends, hcovered⟩ := hcover
  refine ⟨E₀, hends, hcovered, ?_⟩
  intro ε hε
  exact hlate E₀ ε hε

private theorem two_original_gauges_along_one_selection
    {I : Type v}
    (O K : I → Set E4)
    (F : I → OpenPartialHomeomorph E4 E4)
    (U W : I → ℕ → E4 → SU2)
    (T : I → E4 → Matrix2 →L[ℝ] Matrix2)
    (Ψ : I → E4 → SU2 → SU2)
    (R : I → ℕ → Fin 4 → E4 → Matrix2)
    (s r : ℕ → ℕ)
    (L : ∀ i, OverlapWindowLimit (K i))
    (hDomains : ∀ i, IsOpen (O i) ∧ O i ⊆ Ball ∧ IsCompact (K i) ∧ K i ⊆ O i)
    (hMul : ∀ i, ∀ x ∈ O i,
      (∀ g : SU2, T i x (g : Matrix2) = (Ψ i x g : Matrix2)) ∧
      ∀ A B : Matrix2, T i x (A * B) = T i x A * T i x B) :
    let η := fun i => (volume : Measure E4).restrict (O i)
    let h := fun i n =>
      overlapGaugeValue (U i n) (fun x => Ψ i x (W i n (F i x)))
    let U₂ := fun i => U i ∘ s ∘ r
    let W₂ := fun i => W i ∘ s ∘ r
    let h₂ := fun i => h i ∘ s ∘ r
    let D₂ := fun i => R i ∘ s ∘ r
    let H := fun i m n x => h₂ i m x * star (h₂ i n x)
    let J₂ := fun i m n k x =>
      D₂ i m k x * star (h₂ i n x) + h₂ i m x * star (D₂ i n k x)
    let w := fun i m n (x : ↥(K i)) => (L i).rep m x * star ((L i).rep n x)
    let t₂ := fun i m n k (x : ↥(K i)) =>
      (L i).firstRep m k x * star ((L i).rep n x) +
        (L i).rep m x * star ((L i).firstRep n k x)
    (∀ i n, MemLp (h i n) ⊤ (η i) ∧
      ∀ k, MemLp (R i n k) ⊤ (η i) ∧
        overlapWeakDerivative (O i) (h i n) (R i n k) k) →
    (∀ i, OverlapWindowLimitOf (h₂ i) (D₂ i) (L i)) →
    (∀ i, ∀ x ∈ interior (K i),
      onAmbient (L i).value x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    (∀ i k x, ∃ a b : V, (L i).firstValue k x =
      (L i).value x * matrixRead b - matrixRead a * (L i).value x) →
    (∀ i m n,
      (∀ x ∈ O i, H i m n x = (U₂ i m x : Matrix2) *
        T i x (star (W₂ i m (F i x) : Matrix2) * (W₂ i n (F i x) : Matrix2)) *
          star (U₂ i n x : Matrix2)) ∧
      MemLp (H i m n) ⊤ (η i) ∧
      (∀ k, MemLp (J₂ i m n k) 6 (η i) ∧
        overlapWeakDerivative (O i) (H i m n) (J₂ i m n k) k) ∧
      Continuous (w i m n) ∧
      (∀ k, Continuous (t₂ i m n k)) ∧
      ∀ᵐ x ∂(volume : Measure E4).restrict (K i), ∀ hx : x ∈ K i,
        w i m n ⟨x,hx⟩ = H i m n x ∧
        ∀ k, t₂ i m n k ⟨x,hx⟩ = J₂ i m n k x) ∧
    ∀ (E : Finset I) (ε : ℝ), 0 < ε →
      ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
        ∀ i ∈ E, ∀ x : ↥(K i), x.val ∈ interior (K i) →
          ‖w i m n x - 1‖ < ε ∧ ∀ k, ‖t₂ i m n k x‖ < ε := by
  intro η h U₂ W₂ h₂ D₂ H J₂ w t₂ hWeak hConvergence hSU hFirst
  have hSelectedWeak :=
    simultaneous_weak_rows_in_the_selected_frames O F U W Ψ R s r hWeak
  have hSelectedLimit : ∀ i,
      OverlapWindowLimitOf (h₂ i) (D₂ i) (L i) ∧
      (∀ x ∈ interior (K i),
        onAmbient (L i).value x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      ∀ k x, ∃ a b : V, (L i).firstValue k x =
        (L i).value x * matrixRead b - matrixRead a * (L i).value x := by
    intro i
    exact ⟨hConvergence i, hSU i, hFirst i⟩
  exact one_cutoff_works_for_the_two_actual_sample_frames_on_every_finite_family_of_buffered_changes
    O K F U₂ W₂ T Ψ D₂ L hDomains hMul hSelectedWeak hSelectedLimit

theorem each_finite_part_of_the_actual_atlas_has_one_family_of_late_comparisons_in_its_true_transported_frames :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    {J₀ : Type v} (ζ : J₀ → ASDGeometry.Complement S.completion ⊕ Completion.Surface disk)
    (A : J₀ → ℕ → Fin 4 → E4 → V)
    (M : J₀ → E4 ≃L[ℝ] E4) (t : J₀ → ℝ) (α : J₀ → E4 ≃ₜ E4)
    (a₁ : J₀ → ℕ → Fin 4 → E4 → V) (U₁ : J₀ → ℕ → E4 → SU2)
    (φ : ℕ → ℕ) (Ubase : J₀ → Set (Completion.Ambient disk)),
    SameFinitePhysicalAtlas S ζ A M t α a₁ U₁ φ Ubase →
    SameCompactFrameComparisons S ζ A M t α a₁ U₁ φ Ubase := by
  intro Knot disk ν omega S J₀ ζ A M t α a₁ U₁ φ Ubase hAtlas
  refine Exists.elim hAtlas (fun Λ atlas => ?_)
  refine ⟨Λ, ?_⟩
  intro I₁ src dst F τ b₀ O K U U' a b J D μ₀ P y L₀ e

  -- The first four clauses describe all oriented transitions.  Keep the
  -- finite-family cover separately so that we can use it again after r.
  have hCount := atlas.1
  have hOriented := atlas.2.1
  have hPoint := atlas.2.2.1
  have hCompactCover := atlas.2.2.2.1
  have finiteAndFrames := atlas.2.2.2.2
  have hFinite := finiteAndFrames.1
  have hObs := finiteAndFrames.2.1
  have hGeom := finiteAndFrames.2.2.1
  have frameRows := finiteAndFrames.2.2.2
  have hUnitary := frameRows.1
  have hBracket := frameRows.2.1
  have hAffine := frameRows.2.2.1
  refine ⟨hCount, hOriented, hPoint, hCompactCover, hFinite,
    hObs, hGeom, hUnitary, hBracket, hAffine, ?_⟩

  refine Exists.elim frameRows.2.2.2 (fun hKO fields => ?_)
  have hDomains := buffered_open_sets_lie_in_the_unit_ball O K F
    (fun i => (hGeom i).2.2.1)
    (fun i => (hGeom i).2.2.2.1)
    (fun i => (hGeom i).2.2.2.2.2.2.2)
    hKO

  -- Both compact restrictions use the original inclusion K ⊆ O.
  refine Exists.elim fields (fun u₀ dstFields => ?_)
  refine Exists.elim dstFields (fun v₀ srcLimits => ?_)
  refine Exists.elim srcLimits (fun p dstLimits => ?_)
  refine Exists.elim dstLimits (fun q values => ?_)
  refine ⟨hKO, u₀, v₀, p, q, ?_⟩
  intro X Z
  have hu := values.1
  have hv := values.2.1
  have hp := values.2.2.1
  have hq := values.2.2.2.1
  refine ⟨hu, hv, hp, hq, ?_⟩

  refine Exists.elim values.2.2.2.2 (fun T lifts => ?_)
  refine Exists.elim lifts (fun Ψ gauged => ?_)
  refine ⟨T, Ψ, ?_⟩
  intro h R
  have hTransport := gauged.1
  have hWeak := gauged.2.1
  have hSelections := gauged.2.2
  refine ⟨hTransport, hWeak, ?_⟩
  have hMul : ∀ i, ∀ x ∈ O i,
      (∀ g : SU2, T i x (g : Matrix2) = (Ψ i x g : Matrix2)) ∧
      ∀ A B : Matrix2, T i x (A * B) = T i x A * T i x B := by
    intro i x hx
    exact (hTransport i).2.2 x hx

  intro s hs
  refine Exists.elim (hSelections s hs) (fun r limits => ?_)
  refine Exists.elim limits (fun L selected => ?_)
  have hr : StrictMono r := selected.1
  have hφsr : StrictMono (φ ∘ s ∘ r) := selected.2.1
  have hLimit := selected.2.2.1
  have hTriple := selected.2.2.2
  refine ⟨r, L, hr, hφsr, ?_⟩
  intro U₂ W₂ h₂ D₂ H J₂ w t₂
  have hFirst :=
    first_value_in_the_two_limiting_frames K J D X Z τ P b₀ p q L
      (fun i => (hLimit i).2.2.2)
  have comparisons := two_original_gauges_along_one_selection
    O K F U U' T Ψ R s r L hDomains hMul hWeak
    (fun i => (hLimit i).1)
    (fun i => (hLimit i).2.1)
    hFirst
  refine ⟨hLimit, comparisons.1, ?_, hTriple⟩
  intro S₀
  exact one_cutoff_on_the_original_finite_cover src dst K w t₂ S₀ _
    (hFinite S₀) comparisons.2

end KnotHolonomy.ProofExecution20261113.OriginalFinitePhysicalChartsHaveTheSameWeakAndUniformGaugeComparisons
