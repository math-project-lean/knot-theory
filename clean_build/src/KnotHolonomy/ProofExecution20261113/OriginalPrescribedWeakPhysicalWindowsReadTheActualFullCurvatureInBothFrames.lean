import KnotHolonomy.ProofExecution20261113.OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint
import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryPhysicalNullSetsAndMomentsSurviveTheChart
import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryFrameRecoversItsActualReferenceOneForm
import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryWeakPartialRowsReadTheSameNativeCurvature
import KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows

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
open KnotHolonomy.ProofExecution20261113.OriginalOrdinaryPhysicalNullSetsAndMomentsSurviveTheChart
open KnotHolonomy.ProofExecution20261113.OriginalOrdinaryFrameRecoversItsActualReferenceOneForm
open KnotHolonomy.ProofExecution20261113.OriginalOrdinaryWeakPartialRowsReadTheSameNativeCurvature

namespace KnotHolonomy.ProofExecution20261113.OriginalPrescribedWeakPhysicalWindowsReadTheActualFullCurvatureInBothFrames

universe u

private theorem equal_of_adjoint_coordinates
    (v w : ASDAdjoint.AdjointModel)
    (h : ∀ m l : Fin ASDDomains.coefficientDimension,
      ASDDomains.coefficientBasis.repr
        (originalModelCommutatorBilinear v (ASDDomains.coefficientBasis l)) m =
      ASDDomains.coefficientBasis.repr
        (originalModelCommutatorBilinear w (ASDDomains.coefficientBasis l)) m) :
    v = w := by
  let b := ASDDomains.coefficientBasis
  obtain ⟨_, hLeft, _⟩ :=
    ReferenceSupport.the_actual_skew_cover_operator_recovers_its_unique_adjoint_coefficient
  apply hLeft.injective
  have he :
      (originalModelCommutatorBilinear v).toLinearMap =
        (originalModelCommutatorBilinear w).toLinearMap := by
    apply b.ext
    intro l
    apply b.repr.injective
    exact Finsupp.ext (fun m => h m l)
  exact ContinuousLinearMap.ext (fun y => LinearMap.congr_fun he y)

private theorem retained_reference_cartan :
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
    ∀ a : ASDGeometry.Complement G,
      let χ := extChartAt (𝓡 4) a
      let T := trivializationAt V (ASDAdjoint.Fiber E) a
      let U := χ.target ∩ (χ.symm ⁻¹' T.baseSet)
      let b := ASDDomains.coefficientBasis
      let e := S4StereographicMetric.basis
      ∀ r : Fin 4 → Model 4 → V,
        (∀ z ∈ U, ∀ i (m l : Fin ASDDomains.coefficientDimension),
          b.repr (originalModelCommutatorBilinear (r i z) (b l)) m =
            CovariantWeakSobolev.connectionCoefficient V S.nativeAdjoint.val b a i m l z) →
        ∀ Fref : ASDClosedGraph.TwoForm E,
          ASDClosedGraph.CurvatureRepresents E S.reference.val.val Fref →
          ∀ z ∈ U, ∀ i j,
            curvatureRow (fun i => r i z) (fun i j => fderiv ℝ (r j) z (e i)) i j =
              T.continuousLinearMapAt ℝ (χ.symm z)
                (Fref (χ.symm z) ![chartFrame a z i, chartFrame a z j]) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro a χ T U b e r hcoeff Fref href z hz
  obtain ⟨r', _, hcoeff', hcartan⟩ :=
    the_actual_ordinary_reference_has_the_same_coefficients_and_cartan_rows_on_the_whole_chart S a
  have agree (i : Fin 4) (y : Model 4) (hy : y ∈ U) : r i y = r' i y := by
    apply equal_of_adjoint_coordinates
    intro m l
    exact (hcoeff y hy i m l).trans (hcoeff' y hy i m l).symm
  have hU : IsOpen U :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) a).isOpen_inter_preimage
      (isOpen_extChartAt_target a) T.open_baseSet
  have hpartial (j : Fin 4) : fderiv ℝ (r j) z = fderiv ℝ (r' j) z := by
    have hlocal : r j =ᶠ[𝓝 z] r' j :=
      Filter.eventually_of_mem (hU.mem_nhds hz) (fun y hy => agree j y hy)
    exact hlocal.fderiv_eq
  have hr : (fun i => r i z) = (fun i => r' i z) :=
    funext (fun i => agree i z hz)
  have hd : (fun i j => fderiv ℝ (r j) z (e i)) =
      (fun i j => fderiv ℝ (r' j) z (e i)) := by
    funext i j
    rw [hpartial j]
  rw [hr, hd]
  exact hcartan Fref href z hz

private theorem ordinary_full_rows :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm S.bundle)
    (hG : S.GeometryConditions) (a : ASDGeometry.Complement S.completion)
    (R σ₀ : ℝ) (g : MetricField) (A : ℕ → Fin 4 → Model 4 → V)
    (D : ℕ → Fin 4 → Fin 4 → Model 4 → V),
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
    let χ := extChartAt (𝓡 4) a
    let T := trivializationAt V (ASDAdjoint.Fiber E) a
    let U := χ.target ∩ (χ.symm ⁻¹' T.baseSet)
    SameFullPhysicalInput S x F hG (.inl a) R σ₀ g A D →
    ∀ n, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict (Metric.closedBall (χ a) R),
      z ∈ U ∧ ∀ i j, curvatureRow (fun k => A n k z) (fun k l => D n k l z) i j =
        T.continuousLinearMapAt ℝ (χ.symm z)
          (F n (χ.symm z) ![chartFrame a z i, chartFrame a z j]) := by
  intro Knot disk ν omega S x F hG a R σ₀ g A D G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro χ T U window n
  refine Exists.elim window (fun ρ tail₀ => ?_)
  refine Exists.elim tail₀ (fun sgn tail₁ => ?_)
  refine Exists.elim tail₁ (fun gram tail₂ => ?_)
  refine Exists.elim tail₂ (fun r tail₃ => ?_)
  refine Exists.elim tail₃ (fun h tail₄ => ?_)
  refine Exists.elim tail₄ (fun k tail₅ => ?_)
  refine Exists.elim tail₅ (fun Fref ordinary => ?_)
  let K := Metric.closedBall (χ a) ρ
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKU : K ⊆ U := ordinary.2.1
  have metric := ordinary.2.2.2
  have reference := metric.2.2.2.2
  have hconn := reference.2.1
  have realization := reference.2.2
  obtain ⟨_, _, href, hcurv⟩ := realization.1 n
  have hcartan := retained_reference_cartan S a r hconn (Fref n) href
  have htransfer :=
    (the_same_physical_ordinary_chart_transfers_all_null_sets_and_compact_moments
      S hG a K hK (fun _ hz => (hKU hz).1)).1
  unfold ASDClosedGraph.WeakCurvatureIdentity at hcurv
  have hchart := htransfer _ hcurv
  have hparams := realization.2
  rw [hparams.1, hparams.2.2.2.1, hparams.2.2.2.2]
  filter_upwards [ae_restrict_mem hK.measurableSet, hchart] with z hz hpoint
  have hu := hKU hz
  refine ⟨hu, ?_⟩
  exact the_actual_ordinary_weak_partials_preserve_the_original_curvature_row_in_the_given_frame
    S a (h n) (k n) r (Fref n) (F n) z hu (hconn z hu) (hcartan z hu) hpoint

private theorem retained_inverse_recovers_skew
    (L : (ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel) →L[ℝ] ASDAdjoint.AdjointModel)
    (hLeft : Function.LeftInverse L originalModelCommutatorBilinear)
    (B : ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (hB : ∀ v w, inner ℝ (B v) w + inner ℝ v (B w) = 0) :
    originalModelCommutatorBilinear (L B) = B := by
  obtain ⟨L', _, hSkew⟩ :=
    ReferenceSupport.the_actual_skew_cover_operator_recovers_its_unique_adjoint_coefficient
  have hrecover : originalModelCommutatorBilinear (L' B) = B := hSkew B hB
  have heq : L B = L' B := (congrArg L hrecover).symm.trans (hLeft (L' B))
  rw [heq]
  exact hrecover

private theorem centered_full_rows :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm S.bundle)
    (hG : S.GeometryConditions) (s : Completion.Surface disk)
    (R σ₀ : ℝ) (g : MetricField) (A : ℕ → Fin 4 → Model 4 → V)
    (D : ℕ → Fin 4 → Fin 4 → Model 4 → V),
    let C := S.atlas.charts s
    let c := C.chart.chart.symm (Completion.surfaceMap disk s)
    (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
    SameFullPhysicalInput S x F hG (.inr s) R σ₀ g A D →
    ∀ n, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict (Metric.closedBall c R),
      z ∈ atCover S s ∧ ∀ i j,
        curvatureRow (fun k => A n k z) (fun k l => D n k l z) i j =
          if hz : z ∈ atCover S s then actualOrdered S s (F n) ⟨z,hz⟩ i j else 0 := by
  intro Knot disk ν omega S x F hG s R σ₀ g A D C c hF window n
  refine Exists.elim window (fun ρ radius => ?_)
  have hρ : 0 < ρ := radius.1
  have hc : ASDGeometry.normalProjection c = 0 := radius.2.2.1
  let U := ASDGeometry.uniformizingSource S.completion ν C.chart
  have hclosed : Metric.closedBall c ρ ⊆ U := radius.2.2.2.1
  let K := Metric.closedBall c (ρ / 2)
  let O := Metric.ball c (ρ / 2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKΩ : K ⊆ Metric.ball c ρ :=
    Metric.closedBall_subset_ball (half_lt_self hρ)
  have hO : IsOpen O := Metric.isOpen_ball
  have hOK : O ⊆ K := Metric.ball_subset_closedBall
  refine Exists.elim radius.2.2.2.2 (fun sgn tail₀ => ?_)
  refine Exists.elim tail₀ (fun A' tail₁ => ?_)
  refine Exists.elim tail₁ (fun D' cover => ?_)
  have hparams := cover.2.2
  rw [hparams.1, hparams.2.2.2.1, hparams.2.2.2.2]
  refine Exists.elim (cover.2.1 n) (fun a ha => ?_)
  refine Exists.elim ha (fun da hda => ?_)
  refine Exists.elim hda (fun Fref href => ?_)
  refine Exists.elim href (fun BC hbc => ?_)
  refine Exists.elim hbc (fun L jets => ?_)
  have hRef := jets.2.2.1
  have hFact := jets.2.2.2.1
  have connection := jets.2.2.2.2
  have hBC := connection.1
  have hLeft := connection.2.1
  have hRec (z : Model 4) (hz : z ∈ U) (w : Model 4) :
      originalModelCommutatorBilinear (L (BC z w)) = BC z w :=
    retained_inverse_recovers_skew L hLeft _ (hBC.2.1 z hz w)
  have hread :=
    the_same_original_native_coefficient_rows_read_the_actual_intrinsic_curvature
      S hG (x n) (F n) (hF n) s c ρ hc hρ hclosed
      K O O (fun _ => 1) hK hKΩ hO hOK (Subset.refl O)
      continuous_const (fun _ _ => ⟨zero_le_one, le_rfl⟩) (fun _ _ => rfl)
      a da Fref BC L hRef hFact hBC hLeft hRec
  have rows := connection.2.2.2
  rw [rows.1, rows.2]
  filter_upwards [hread] with z hz
  obtain ⟨hmem, hpair⟩ := hz
  have hy : z ∈ atCover S s := hmem
  refine ⟨hy, ?_⟩
  intro i j
  rw [dite_eq_left hy]
  exact hpair i j

theorem the_exact_prescribed_weak_jets_recover_the_same_original_curvature_almost_everywhere_on_each_whole_ball :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm S.bundle) (hG : S.GeometryConditions)
    (i : ASDGeometry.Complement S.completion ⊕ Completion.Surface disk)
    (R σ₀ : ℝ) (g : MetricField) (A : ℕ → Fin 4 → Model 4 → V)
    (D : ℕ → Fin 4 → Fin 4 → Model 4 → V),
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
    (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
    SameFullPhysicalInput S x F hG i R σ₀ g A D →
    ∀ n, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict (Metric.closedBall ctr R),
      z ∈ dom ∧ ∀ k l, curvatureRow (fun a => A n a z) (fun a b => D n a b z) k l =
        read (F n) z k l := by
  intro Knot disk ν omega S x F hG i R σ₀ g A D
  cases i with
  | inl a =>
    intro G
    let _ := G.ambientT2
    let _ := G.ambientCharts
    let _ := G.ambientManifold
    intro E J V
    let _ := J.fiberBundle
    let _ := J.vectorBundle
    let _ := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    intro ctr dom read _ window
    exact ordinary_full_rows S x F hG a R σ₀ g A D window
  | inr s =>
    exact centered_full_rows S x F hG s R σ₀ g A D

end KnotHolonomy.ProofExecution20261113.OriginalPrescribedWeakPhysicalWindowsReadTheActualFullCurvatureInBothFrames
