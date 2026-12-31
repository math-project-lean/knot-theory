import KnotHolonomy.ProofExecution20261113.OriginalNormalizedAnchorsAreOnePointwiseComparisonOnTheActualComplexBundle
import KnotHolonomy.ProofExecution20261113.OriginalSmallAnchorRowsControlTheActualPhysicalGaugeEquationInEveryDirection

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
def KnotHolonomy.ProofExecution20261113.OriginalCompactAnchorComparisonsHaveTheirActualSmallWeakGaugeEquation.SameWeakAnchorErrors.{u}
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (D₀ : Set (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk))
    (α : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → E4 ≃ₜ E4)
    (O : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → Set (Completion.Ambient disk))
    (U₁ : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → ℕ → E4 → SU2)
    (ψ : ℕ → ℕ)
    (A₀ : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) →
      ℕ → Fin 4 → E4 → V) : Prop :=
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
        ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ m ≥ N₀, ∀ n ≥ N₀,
          ∃ g : ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p,
            (∀ p v w, E.Hermitian p (g p v) (g p w) = E.Hermitian p v w) ∧
            (∀ p v w, E.Determinant p (g p v) (g p w) = E.Determinant p v w) ∧
            ∀ W : ↥C₀,
              let i := (τ W).val
              let X := V₀ i ∩ q i ⁻¹' W.val
              ∃ H : E4 → Matrix2,
                ContDiffOn ℝ 1 H X ∧
                (∀ z ∈ X, H z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
                  ‖H z - 1‖ < ε ∧ ∀ k, ‖fderiv ℝ H z (e k)‖ < ε) ∧
                (let ν₀ := (volume : Measure E4).restrict X
                 let Y := fun z => star (U i m z : Matrix2) * H z * (U i n z : Matrix2)
                 MemLp Y ⊤ ν₀ ∧
                 ∃ D : Fin 4 → E4 → Matrix2,
                   (∀ k, MemLp (D k) 2 ν₀ ∧ overlapWeakDerivative X Y (D k) k) ∧
                   ∀ᵐ z ∂ν₀, ∀ k,
                     ‖D k z + matrixRead (A₀ i (ψ m) k z) * Y z -
                       Y z * matrixRead (A₀ i (ψ n) k z)‖ < ε) ∧
                ∀ᵐ z ∂(volume : Measure E4).restrict X,
                  ∃ p : P, q i z = p.val ∧
                    (∃ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α i z) p A) ∧
                    ∀ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α i z) p A →
                      ∀ v, op (star (U i m z : Matrix2) * H z * (U i n z : Matrix2)) (A v) =
                        A (g p v)

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactAnchorComparisonsHaveTheirActualSmallWeakGaugeEquation

universe u

private theorem one_bound_for_selected_rows
    {ι : Type*} [Fintype ι] {B : Set E4}
    (F : ι → ℕ → Fin 4 → (↥B →ᵇ V))
    (h : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ n k x, ‖F i n k x‖ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i n k x, ‖F i n k x‖ ≤ C := by
  choose c hc using h
  have hpos : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ c i := by
    intro i _
    exact (hc i).1
  refine ⟨∑ i, c i, Finset.sum_nonneg hpos, ?_⟩
  intro i n k x
  have hrow : ‖F i n k x‖ ≤ c i :=
    (hc i).2 n k x
  have hi : c i ≤ ∑ j, c j :=
    Finset.single_le_sum hpos (Finset.mem_univ i)
  exact hrow.trans hi

private theorem simultaneous_row_differences
    {ι : Type*} [Fintype ι] {B : Set E4}
    (F : ι → ℕ → Fin 4 → (↥B →ᵇ V))
    (P : ι → Fin 4 → (↥B →ᵇ V))
    (h : ∀ i k, Tendsto (fun n => F i n k) atTop (𝓝 (P i k)))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ∀ i k x, ‖F i m k x - F i n k x‖ < δ := by
  have hhalf : 0 < δ / 2 := half_pos hδ
  have hnear : ∀ᶠ n : ℕ in atTop, ∀ i k,
      dist (F i n k) (P i k) < δ / 2 := by
    refine Filter.eventually_all.mpr fun i => ?_
    refine Filter.eventually_all.mpr fun k => ?_
    exact Metric.tendsto_nhds.mp (h i k) (δ / 2) hhalf
  obtain ⟨N, hN⟩ := eventually_atTop.1 hnear
  refine ⟨N, ?_⟩
  intro m hm n hn i k x
  have hm' : dist (F i m k) (P i k) < δ / 2 :=
    hN m hm i k
  have hn' : dist (P i k) (F i n k) < δ / 2 := by
    rw [dist_comm]
    exact hN n hn i k
  have hpair : dist (F i m k) (F i n k) < δ := by
    calc
      dist (F i m k) (F i n k)
          ≤ dist (F i m k) (P i k) + dist (P i k) (F i n k) :=
        dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add hm' hn'
      _ = δ := add_halves δ
  have heval : dist (F i m k x) (F i n k x) ≤ dist (F i m k) (F i n k) :=
    BoundedContinuousFunction.dist_coe_le_dist x
  rw [← dist_eq_norm]
  exact heval.trans_lt hpair

private theorem actual_rows_on_the_restricted_window
    {B X : Set E4}
    (hX : MeasurableSet X) (hXB : X ⊆ B)
    (F : ℕ → Fin 4 → (↥B →ᵇ V))
    (b : ℕ → Fin 4 → E4 → V)
    (hread : ∀ n k, ∀ᵐ z ∂(volume : Measure E4).restrict B,
      ∀ hz : z ∈ B, F n k ⟨z,hz⟩ = b n k z)
    (C : ℝ) (hbound : ∀ n k x, ‖F n k x‖ ≤ C)
    (m n : ℕ) (δ : ℝ)
    (hdiff : ∀ k x, ‖F m k x - F n k x‖ < δ) :
    ∀ᵐ z ∂(volume : Measure E4).restrict X, ∀ k,
      ‖b m k z‖ ≤ C ∧ ‖b n k z‖ ≤ C ∧ ‖b m k z - b n k z‖ < δ := by
  have hlocal : ∀ l, ∀ᵐ z ∂(volume : Measure E4).restrict X,
      ∀ k, ∀ hz : z ∈ B, F l k ⟨z,hz⟩ = b l k z := by
    intro l
    apply Filter.eventually_all.mpr
    intro k
    exact ae_restrict_of_ae_restrict_of_subset hXB (hread l k)
  filter_upwards [ae_restrict_mem hX, hlocal m, hlocal n] with z hz hm hn
  intro k
  have hzB : z ∈ B := hXB hz
  let x : ↥B := ⟨z,hzB⟩
  have hleft : F m k x = b m k z := hm k hzB
  have hright : F n k x = b n k z := hn k hzB
  rw [← hleft, ← hright]
  exact ⟨hbound m k x, hbound n k x, hdiff k x⟩

private theorem both_anchor_tolerances
    (X : Set E4) (H : E4 → Matrix2) (δ ε : ℝ)
    (h : ∀ z ∈ X, H z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      ‖H z - 1‖ < min δ ε ∧
      ∀ k, ‖fderiv ℝ H z (S4StereographicMetric.basis k)‖ < min δ ε) :
    (∀ z ∈ X, H z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      ‖H z - 1‖ < ε ∧
      ∀ k, ‖fderiv ℝ H z (S4StereographicMetric.basis k)‖ < ε) ∧
    (∀ z ∈ X, ‖H z - 1‖ < δ ∧
      ∀ k, ‖fderiv ℝ H z (S4StereographicMetric.basis k)‖ < δ) := by
  constructor
  · intro z hz
    obtain ⟨hsu, hvalue, hderiv⟩ := h z hz
    have he : min δ ε ≤ ε := min_le_right _ _
    refine ⟨hsu, hvalue.trans_le he, ?_⟩
    intro k
    exact (hderiv k).trans_le he
  · intro z hz
    obtain ⟨_, hvalue, hderiv⟩ := h z hz
    have hd : min δ ε ≤ δ := min_le_left _ _
    refine ⟨hvalue.trans_le hd, ?_⟩
    intro k
    exact (hderiv k).trans_le hd

private theorem weak_estimate_for_a_pair_of_physical_indices
    (C : ℝ) (hC : 0 ≤ C) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (v : ℕ → GaugeSecondJet)
        (U : ℕ → E4 → SU2)
        (A a : ℕ → Fin 4 → E4 → V),
      (∀ l, weakMatrixSecond (v l) ∧
        ((fun z => (v l).1 z) =ᵐ[μ] fun z => (U l z : Matrix2)) ∧
        ∀ᵐ z ∂μ, ∀ k,
          (v l).2.1 k z =
            (U l z : Matrix2) * matrixRead (A l k z) -
              matrixRead (a l k z) * (U l z : Matrix2)) →
      ∀ (m n : ℕ) (X : Set E4) (H : E4 → Matrix2),
      let ν := (volume : Measure E4).restrict X
      let Y := fun z => star (U m z : Matrix2) * H z * (U n z : Matrix2)
      IsOpen X →
      X ⊆ Metric.ball (0 : E4) (1 / 8 : ℝ) →
      ContDiffOn ℝ 1 H X →
      (∀ z ∈ X, ‖H z - 1‖ < δ ∧
        ∀ k, ‖fderiv ℝ H z (S4StereographicMetric.basis k)‖ < δ) →
      (∀ᵐ z ∂ν, ∀ k,
        ‖a m k z‖ ≤ C ∧ ‖a n k z‖ ≤ C ∧
          ‖a m k z - a n k z‖ < δ) →
      MemLp Y ⊤ ν ∧
      ∃ D : Fin 4 → E4 → Matrix2,
        (∀ k, MemLp (D k) 2 ν ∧ overlapWeakDerivative X Y (D k) k) ∧
        ∀ᵐ z ∂ν, ∀ k,
          ‖D k z + matrixRead (A m k z) * Y z -
            Y z * matrixRead (A n k z)‖ < ε := by
  obtain ⟨δ, hδ, hweak⟩ :=
    a_single_tolerance_for_the_changed_rows_and_the_anchor_gives_the_full_small_weak_intertwining_error
      C hC ε hε
  refine ⟨δ, hδ, ?_⟩
  intro v U A a hjet m n X H ν Y hopen hsmall hH hsize hcoeff
  have hunit : X ⊆ Ball := by
    apply hsmall.trans
    exact Metric.ball_subset_ball (by norm_num : (1 / 8 : ℝ) ≤ 1)
  obtain ⟨hG, hU, hleft⟩ := hjet m
  obtain ⟨hF, hW, hright⟩ := hjet n
  have herror :=
    hweak X (v m) (v n) (U m) (U n)
      (A m) (A n) (a m) (a n) H
      hopen hunit hG hF hU hW hleft hright hH hsize hcoeff
  obtain ⟨hY, D, hD, hresidual⟩ := herror
  exact ⟨hY, D, hD, hresidual⟩

theorem the_same_unweighted_physical_comparison_has_small_weak_error_rows_on_all_anchors_of_one_compact_core :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (D₀ : Set (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk))
    (α : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → E4 ≃ₜ E4)
    (O : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → Set (Completion.Ambient disk))
    (U₁ : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → ℕ → E4 → SU2)
    (ψ : ℕ → ℕ)
    (A₀ : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) →
      ℕ → Fin 4 → E4 → V),
    let I := ASDGeometry.Complement S.completion ⊕ Completion.Surface disk
    let B := Metric.closedBall (0 : E4) (1 / 8 : ℝ)
    ∀ (v : I → ℕ → GaugeSecondJet) (a : I → ℕ → Fin 4 → E4 → V)
      (W : ↥D₀ → ℕ → Fin 4 → (↥B →ᵇ V)) (p : ↥D₀ → Fin 4 → (↥B →ᵇ V)),
      (∀ i n, weakMatrixSecond (v i n) ∧
        ((fun z => (v i n).1 z) =ᵐ[μ] fun z => (U₁ i n z : Matrix2)) ∧
        ∀ᵐ z ∂μ, ∀ k, (v i n).2.1 k z = (U₁ i n z : Matrix2) * matrixRead (A₀ i n k z) -
          matrixRead (a i n k z) * (U₁ i n z : Matrix2)) →
      (∀ i n j, ∀ᵐ z ∂(volume : Measure E4).restrict B,
        ∀ hz : z ∈ B, W i n j ⟨z,hz⟩ = a i.val (ψ n) j z) →
      (∀ i j, Tendsto (fun n => W i n j) atTop (𝓝 (p i j))) →
      (∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ n j x, ‖W i n j x‖ ≤ C) →
      SamePointwiseAnchorComparisons S D₀ α O U₁ ψ →
      SameWeakAnchorErrors S D₀ α O U₁ ψ A₀ := by
  intro Knot disk ν omega S D₀ α O U₁ ψ A₀
  intro I B v a W p hjet hread hlim hbound hpoint
  unfold SameWeakAnchorErrors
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
  intro I₀ C χ T ctr proj obs valid M B₂ Frame V₀ q U e op
  intro Z hZ
  unfold SamePointwiseAnchorComparisons at hpoint
  obtain ⟨C₀, τ, hcover, hwindows, hcomparisons⟩ := hpoint Z hZ
  refine ⟨C₀, τ, hcover, hwindows, ?_⟩
  let rows : ↥C₀ → ℕ → Fin 4 → (↥B →ᵇ V) :=
    fun L => W (τ L)
  let limits : ↥C₀ → Fin 4 → (↥B →ᵇ V) :=
    fun L => p (τ L)
  have hselected : ∀ L, ∃ c : ℝ, 0 ≤ c ∧
      ∀ n k x, ‖rows L n k x‖ ≤ c := by
    intro L
    exact hbound (τ L)
  obtain ⟨R, hR, hrows⟩ :=
    one_bound_for_selected_rows rows hselected
  have hconverge : ∀ L k,
      Tendsto (fun n => rows L n k) atTop (𝓝 (limits L k)) := by
    intro L k
    exact hlim (τ L) k
  intro ε hε
  obtain ⟨δ, hδ, hweak⟩ :=
    weak_estimate_for_a_pair_of_physical_indices R hR ε hε
  obtain ⟨N₁, hN₁⟩ :=
    simultaneous_row_differences rows limits hconverge δ hδ
  obtain ⟨N₂, hN₂⟩ :=
    hcomparisons (min δ ε) (lt_min hδ hε)
  refine ⟨max N₁ N₂, ?_⟩
  intro m hm n hn
  have hm₁ : N₁ ≤ m := (le_max_left _ _).trans hm
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hm₂ : N₂ ≤ m := (le_max_right _ _).trans hm
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans hn
  have hpair := hN₁ m hm₁ n hn₁
  obtain ⟨g, hHerm, hdet, hlocal⟩ := hN₂ m hm₂ n hn₂
  refine ⟨g, hHerm, hdet, ?_⟩
  intro L
  let i : I := (τ L).val
  let X : Set E4 := V₀ i ∩ q i ⁻¹' L.val
  have hopen : IsOpen X :=
    (hwindows L).2.2.2.1
  have hsmall : X ⊆ Metric.ball (0 : E4) (1 / 8 : ℝ) :=
    (hwindows L).2.2.2.2
  have hXB : X ⊆ B :=
    hsmall.trans Metric.ball_subset_closedBall
  obtain ⟨H, hH, hsize, hframe⟩ := hlocal L
  obtain ⟨hclassical, htolerance⟩ :=
    both_anchor_tolerances X H δ ε hsize
  refine ⟨H, hH, hclassical, ?_, hframe⟩
  let b : ℕ → Fin 4 → E4 → V :=
    fun l => a i (ψ l)
  have hactual : ∀ l k, ∀ᵐ z ∂(volume : Measure E4).restrict B,
      ∀ hz : z ∈ B, rows L l k ⟨z,hz⟩ = b l k z := by
    intro l k
    exact hread (τ L) l k
  have hcoeff : ∀ᵐ z ∂(volume : Measure E4).restrict X, ∀ k,
      ‖b m k z‖ ≤ R ∧ ‖b n k z‖ ≤ R ∧
        ‖b m k z - b n k z‖ < δ :=
    actual_rows_on_the_restricted_window
      hopen.measurableSet hXB (rows L) b hactual R (hrows L)
      m n δ (hpair L)
  exact hweak (v i) (U₁ i) (A₀ i) (a i) (hjet i)
    (ψ m) (ψ n) X H hopen hsmall hH htolerance hcoeff

end KnotHolonomy.ProofExecution20261113.OriginalCompactAnchorComparisonsHaveTheirActualSmallWeakGaugeEquation
