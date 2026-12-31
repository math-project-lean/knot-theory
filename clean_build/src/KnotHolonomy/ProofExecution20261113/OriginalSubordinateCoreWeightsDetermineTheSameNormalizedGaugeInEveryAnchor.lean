import KnotHolonomy.ProofExecution20261113.OriginalClassicalCoverComparisonsNormalizeOnEveryActivePhysicalSubwindow
import KnotHolonomy.ProofExecution20261113.OriginalCompactWeightSupportsHaveActualOrientedAnchorNeighborhoods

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
def KnotHolonomy.ProofExecution20261113.OriginalSubordinateCoreWeightsDetermineTheSameNormalizedGaugeInEveryAnchor.SameNormalizedAnchorReadings.{u}
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (D₀ : Set (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk))
    (α : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → E4 ≃ₜ E4)
    (O : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → Set (Completion.Ambient disk))
    (U₁ : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → ℕ → E4 → SU2)
    (ψ : ℕ → ℕ) : Prop :=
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
          ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ m ≥ N₀, ∀ n ≥ N₀, ∀ W : ↥C₀,
            let i := (σ (τ W)).val
            let X := V₀ i ∩ q i ⁻¹' W.val
            let w := fun k : ↥J₀ => η k.val ∘ q i
            let L := U i m
            let R := fun z => (U i n z)⁻¹
            let P := fun k : ↥J₀ => Reads i (σ k).val m n
            let μ₀ := (volume : Measure E4).restrict X
            let N := fun M : Matrix2 => (Real.sqrt M.det.re)⁻¹ • M
            ∃ (Q H : E4 → Matrix2),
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
                N (Q x) = star (L x : Matrix2) * N (H x) * star (R x : Matrix2)

namespace KnotHolonomy.ProofExecution20261113.OriginalSubordinateCoreWeightsDetermineTheSameNormalizedGaugeInEveryAnchor

universe u

private theorem choose_window_labels
    {M : Type u} [TopologicalSpace M] {ι : Type}
    (C₀ : Finset (Set M)) (Y : Set M)
    (O : ι → Set M) (η : ι → M → ℝ) (orient : ι → ι → Prop)
    (hw : ∀ W ∈ C₀, IsOpen W ∧ IsCompact (closure W) ∧ closure W ⊆ Y ∧
      ∃ j : ι, closure W ⊆ O j ∧
        ∀ k : ι, Disjoint (closure W) (tsupport (η k)) ∨
          (closure W ⊆ O k ∧ orient j k)) :
    ∃ τ : ↥C₀ → ι, ∀ W : ↥C₀,
      IsOpen W.val ∧ IsCompact (closure W.val) ∧ closure W.val ⊆ Y ∧
      closure W.val ⊆ O (τ W) ∧
        ∀ k : ι, Disjoint (closure W.val) (tsupport (η k)) ∨
          (closure W.val ⊆ O k ∧ orient (τ W) k) := by
  have candidates :
      ∀ W : ↥C₀, ∃ j : ι, closure W.val ⊆ O j ∧
        ∀ k : ι, Disjoint (closure W.val) (tsupport (η k)) ∨
          (closure W.val ⊆ O k ∧ orient j k) := by
    intro W
    exact (hw W.val W.property).2.2.2
  choose τ hτ using candidates
  refine ⟨τ, ?_⟩
  intro W
  obtain ⟨hopen, hcompact, hY, _⟩ := hw W.val W.property
  exact ⟨hopen, hcompact, hY, hτ W⟩

private theorem lifted_window_in_anchor
    {M : Type u} [TopologicalSpace M]
    (q : E4 → M) (V₀ B : Set E4) (W Y O : Set M)
    (hv : IsOpen V₀)
    (hq : ContinuousOn q V₀)
    (hw : IsOpen W)
    (hy : closure W ⊆ Y)
    (ho : closure W ⊆ O)
    (hb : V₀ ∩ q ⁻¹' closure O ⊆ B) :
    let X := V₀ ∩ q ⁻¹' W
    IsOpen X ∧ X ⊆ B ∧ X ⊆ V₀ ∩ q ⁻¹' Y ∧ X ⊆ V₀ ∩ q ⁻¹' closure O := by
  intro X
  have range : ∀ x ∈ X, q x ∈ closure W := by
    intro x hx
    exact subset_closure (show q x ∈ W from hx.2)
  have hA : X ⊆ V₀ ∩ q ⁻¹' closure O := by
    intro x hx
    have hxO : q x ∈ O := ho (range x hx)
    exact ⟨hx.1, subset_closure hxO⟩
  have hY : X ⊆ V₀ ∩ q ⁻¹' Y := by
    intro x hx
    exact ⟨hx.1, hy (range x hx)⟩
  exact ⟨hq.isOpen_inter_preimage hv hw, hA.trans hb, hY, hA⟩

private theorem selected_derivatives_have_one_bound
    {ι : Type} [Fintype ι]
    (A : ι → Set E4) (w : ι → ι → E4 → ℝ)
    (h : ∀ j, ∃ c : ℝ, 0 ≤ c ∧
      ∀ k, ∀ x ∈ A j, ‖fderiv ℝ (w j k) x‖ ≤ c) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ j k, ∀ x ∈ A j, ‖fderiv ℝ (w j k) x‖ ≤ C := by
  choose c hc using h
  have hnonneg : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ c j := by
    intro j _
    exact (hc j).1
  refine ⟨∑ j, c j, Finset.sum_nonneg hnonneg, ?_⟩
  intro j k x hx
  have hlocal : ‖fderiv ℝ (w j k) x‖ ≤ c j :=
    (hc j).2 k x hx
  have hglobal : c j ≤ ∑ j, c j :=
    Finset.single_le_sum hnonneg (Finset.mem_univ j)
  exact hlocal.trans hglobal

private theorem restrict_anchor_partition
    {ι : Type} [Fintype ι]
    (w : ι → E4 → ℝ) (C : ℝ)
    (V₀ A Y X : Set E4)
    (hV : X ⊆ V₀)
    (hA : X ⊆ A)
    (hY : X ⊆ Y)
    (hsmooth : ∀ k, ContDiffOn ℝ ∞ (w k) V₀)
    (hunit : ∀ k x, 0 ≤ w k x ∧ w k x ≤ 1)
    (hbound : ∀ k, ∀ x ∈ A, ‖fderiv ℝ (w k) x‖ ≤ C)
    (hsum : ∀ x ∈ Y, (∑ k, w k x) = 1 ∧ (∑ k, fderiv ℝ (w k) x) = 0) :
    (∀ k, ContDiffOn ℝ ∞ (w k) X ∧
      ∀ x ∈ X, 0 ≤ w k x ∧ w k x ≤ 1 ∧ ‖fderiv ℝ (w k) x‖ ≤ C) ∧
    (∀ x ∈ X, (∑ k, w k x) = 1 ∧ (∑ k, fderiv ℝ (w k) x) = 0) := by
  constructor
  · intro k
    refine ⟨(hsmooth k).mono hV, ?_⟩
    intro x hx
    obtain ⟨hlo, hhi⟩ := hunit k x
    exact ⟨hlo, hhi, hbound k x (hA hx)⟩
  · intro x hx
    exact hsum x (hY hx)

private theorem weight_vanishes_or_window_lies_in_pair
    {M : Type u} [TopologicalSpace M]
    (q : E4 → M) (W O O' : Set M)
    (X B : Set E4) (η : M → ℝ) (orient : Prop)
    (hx : X ⊆ B)
    (hq : ∀ x ∈ X, q x ∈ W)
    (ho : closure W ⊆ O)
    (h : Disjoint (closure W) (tsupport η) ∨
      (closure W ⊆ O' ∧ orient)) :
    (∀ x ∈ X, (η ∘ q) x = 0) ∨
      (orient ∧ X ⊆ B ∩ q ⁻¹' (closure O ∩ closure O')) := by
  have hcl : ∀ x ∈ X, q x ∈ closure W := by
    intro x hmem
    exact subset_closure (hq x hmem)
  rcases h with hdisj | ⟨ho', horient⟩
  · left
    intro x hmem
    change η (q x) = 0
    by_contra hn
    have hs : q x ∈ Function.support η := hn
    have ht : q x ∈ tsupport η := subset_tsupport η hs
    exact Set.disjoint_left.mp hdisj (hcl x hmem) ht
  · right
    refine ⟨horient, ?_⟩
    intro x hmem
    have hp := hcl x hmem
    have hleft : q x ∈ closure O := subset_closure (ho hp)
    have hright : q x ∈ closure O' := subset_closure (ho' hp)
    exact ⟨hx hmem, hleft, hright⟩

theorem each_compact_core_has_one_fixed_partition_and_finite_system_of_anchors_with_the_same_normalized_gauge_readings :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (D₀ : Set (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk))
    (α : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → E4 ≃ₜ E4)
    (O : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → Set (Completion.Ambient disk))
    (U₁ : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → ℕ → E4 → SU2)
    (ψ : ℕ → ℕ),
    SameAnchoredCoreWeights S D₀ α O →
    SameClassicalCoreComparisons S (fun i : ↥D₀ => i.val)
      (fun i => α i.val) (fun i => U₁ i.val) ψ (fun i => O i.val) →
    SameNormalizedAnchorReadings S D₀ α O U₁ ψ := by
  intro Knot disk ν omega S D₀ α O U₁ ψ hweights hcomparisons
  unfold SameNormalizedAnchorReadings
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
  refine ⟨N₀, ?_⟩
  intro m hm n hn W
  obtain ⟨hsmooth, hpartition⟩ := restricted W
  exact hN₀ m hm n hn (τ W) (X W) (w (τ W))
    (lifted W).1 hsmooth hpartition (branches W)

end KnotHolonomy.ProofExecution20261113.OriginalSubordinateCoreWeightsDetermineTheSameNormalizedGaugeInEveryAnchor
