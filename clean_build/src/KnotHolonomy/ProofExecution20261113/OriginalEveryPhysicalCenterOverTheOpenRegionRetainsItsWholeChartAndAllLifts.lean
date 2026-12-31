import KnotHolonomy.ProofExecution20261113.OriginalLocalCurvatureChoosesOnePhysicalFamilyOverEveryOpenRegion
import KnotHolonomy.ProofExecution20261113.OriginalAxisCenteredWindowsKeepTheirActualPhysicalCoverMeasure

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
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
open OriginalOrdinaryAndCenteredCoverGaugesReadOneActualPhysicalSequence
open OriginalNormalizedPhysicalGaugesFitEveryPrescribedOpenNeighborhood
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry hiding E4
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
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open KnotHolonomy.Dots.Development.ManifoldConnections
open OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows
open OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows.MeasureSupport
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalOrdinaryAndAxisGaugesFitAllTheActualPrescribedNeighborhoods OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
open OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint
open OriginalPerturbedPhysicalZeroSuppliesItsActualOrientedCurvedProjection (atCover actualOrdered)
open scoped Classical
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (forcingRead)
open scoped BoundedContinuousFunction

open OriginalLocalCurvatureChoosesOnePhysicalFamilyOverEveryOpenRegion
open OriginalAxisCenteredWindowsKeepTheirActualPhysicalCoverMeasure

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalCenterOverTheOpenRegionRetainsItsWholeChartAndAllLifts

universe u

-- In the branched case the inverse chart recovers the normal
-- uniformizing coordinates of the lift. Their radius is unchanged,
-- even when the two normal coordinates themselves have turned.
set_option maxHeartbeats 4000000 in
private theorem axis_point_inside
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions)
    (Ω : Set (Completion.Ambient disk)) (s : Completion.Surface disk)
    (c : Model 4) (R : ℝ) :
    let G := S.completion
    let ψ := (S.atlas.charts s).chart.chart
    let P := ASDGeometry.Complement G
    let Ω₀ := {q : P | q.val ∈ Ω}
    ASDGeometry.normalProjection c = 0 →
    (∃ ρ : ℝ, 0 < ρ ∧ ρ < Real.pi ∧ R = ρ / 2 ∧
      Metric.closedBall c ρ ⊆ ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart ∧
      {p : P | p.val ∈ ψ.target ∧ dist (ψ.symm p.val) c < ρ} ⊆ Ω₀) →
    ∀ z ∈ Metric.closedBall c R, ∀ q : P,
      (∃ hz : z ∈ atCover S s,
        ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨z,hz⟩ = q) →
      q ∈ Ω₀ := by
  intro G ψ P Ω₀ hc hins z hz q hq
  obtain ⟨ρ, hρ, _hπ, hR, hchart, hregion⟩ := hins
  obtain ⟨hzoff, hpoint⟩ := hq
  have hsmall : dist z c < ρ := by
    have hzR := Metric.mem_closedBall.mp hz
    rw [hR] at hzR
    exact hzR.trans_lt (half_lt_self hρ)
  let f := ASDGeometry.normalUniformizingCoordinates ν
  have hsource : f z ∈ ψ.source :=
    hchart (Metric.mem_closedBall.mpr hsmall.le)
  have hbase : ψ (f z) = q.val :=
    congrArg (fun p : P => p.val) hpoint
  have htarget : q.val ∈ ψ.target := by
    rw [← hbase]
    exact ψ.map_source hsource
  have hinverse : ψ.symm q.val = f z := by
    rw [← hbase]
    exact ψ.left_inv hsource
  have hradius : ∀ w, dist (f w) c = dist w c :=
    (the_original_axis_centered_windows_keep_their_actual_physical_cover_measure
      S hG s c hc).1
  apply hregion
  refine ⟨htarget, ?_⟩
  rw [hinverse, hradius]
  exact hsmall

-- Keep the universal quantifier over points above the chart. In
-- particular, this asserts no existence of an off-axis lift at the axis.
set_option maxHeartbeats 4000000 in
private theorem entire_chart_inside
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions)
    (Ω : Set (Completion.Ambient disk)) :
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let Ω₀ := {q : P | q.val ∈ Ω}
    let I₀ := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let ctr := fun i : I₀ => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let inside := fun (i : I₀) (r : ℝ) => Sum.elim
      (fun a : P => MapsTo (χ a).symm (Metric.closedBall (χ a a) r) Ω₀)
      (fun s : Completion.Surface disk =>
        let ψ := (C s).chart.chart
        let c := ψ.symm (Completion.surfaceMap disk s)
        ∃ ρ : ℝ, 0 < ρ ∧ ρ < Real.pi ∧ r = ρ / 2 ∧
          Metric.closedBall c ρ ⊆ ASDGeometry.uniformizingSource G ν (C s).chart ∧
          {p : P | p.val ∈ ψ.target ∧ dist (ψ.symm p.val) c < ρ} ⊆ Ω₀) i
    ∀ (i : I₀) (R : ℝ),
    let above := fun (z : Model 4) (q : ASDGeometry.Complement G) =>
      Sum.elim
        (fun a : ASDGeometry.Complement G => (extChartAt (𝓡 4) a).symm z = q)
        (fun s => ∃ hz : z ∈ atCover S s,
          ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨z,hz⟩ = q) i
    inside i R →
    (∀ s, i = .inr s → ASDGeometry.normalProjection (ctr i) = 0) →
    ∀ z ∈ Metric.closedBall (ctr i) R, ∀ q, above z q → q ∈ Ω₀ := by
  intro G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P Ω₀ I₀ C χ ctr inside i R
  cases i with
  | inl a =>
    intro above hins _haxis z hz q hq
    have hmap : MapsTo (χ a).symm (Metric.closedBall (χ a a) R) Ω₀ := hins
    have heq : (χ a).symm z = q := hq
    rw [← heq]
    exact hmap hz
  | inr s =>
    intro above hins haxis
    exact axis_point_inside S hG Ω s (ctr (.inr s)) R (haxis s rfl) hins


private theorem smaller_chart_images
    {P : Type u} (Ω₀ : Set P) (above : E4 → P → Prop)
    (c : E4) (R : ℝ) (valid domain : Set E4)
    (hvalid : Metric.closedBall c R ⊆ valid)
    (hdomain : Metric.closedBall c R ⊆ domain)
    (hinside : ∀ y ∈ Metric.closedBall c R, ∀ q, above y q → q ∈ Ω₀)
    (α : E4 ≃ₜ E4) (himage : α '' ClosedBall ⊆ Metric.ball c R) :
    α '' ClosedBall ⊆ valid ∧
    α '' Metric.ball 0 (1 / 8 : ℝ) ⊆ domain ∧
    (∀ z ∈ ClosedBall, ∀ q, above (α z) q → q ∈ Ω₀) := by
  have hclosed : α '' ClosedBall ⊆ Metric.closedBall c R :=
    himage.trans Metric.ball_subset_closedBall
  have hsmall : Metric.ball (0 : E4) (1 / 8 : ℝ) ⊆ ClosedBall :=
    Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by norm_num : (1 / 8 : ℝ) ≤ 1))
  refine ⟨hclosed.trans hvalid, (Set.image_mono hsmall).trans (hclosed.trans hdomain), ?_⟩
  intro z hz
  exact hinside (α z) (hclosed ⟨z, hz, rfl⟩)

set_option maxHeartbeats 45000000 in
theorem every_physical_center_over_the_open_region_retains_its_whole_chart_and_all_lifts :
  ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V),
    letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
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
    let P := ASDGeometry.Complement G
    let μ₀ := S.measure
    let plus := ASDClosedGraph.selfDualPart E S.metricData.metric
    ∀ (hG : S.GeometryConditions), 0 < ν →
    ∀ Ω : Set (Completion.Ambient disk), IsOpen Ω →
      let Ω₀ := {q : P | q.val ∈ Ω}
      ∀ (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm E)
        (f : ℕ → Lp ActualReadVector 2 μ₀) (E₀ : ℝ),
        0 ≤ E₀ → E₀ < 4 * Real.pi^2 →
        (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
        (∀ n, (fun q => f n q) =ᵐ[μ₀] readOriginalFullCurvature S (F n)) →
        (∀ n, ∀ Q ⊆ Ω₀, (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ₀) ≤ E₀) →
        (∀ n, ∀ᵐ q ∂μ₀, q ∈ Ω₀ → readOriginalFullCurvature S (plus (F n)) q = 0) →
        (∀ n, ∀ Q ⊆ Ω₀, (ν : ℝ) * (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ₀) ≤ E₀) →
      let I₀ := P ⊕ Completion.Surface disk
      let charts := fun s => S.atlas.charts s
      let χ := fun a : P => extChartAt (𝓡 4) a
      let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
      let ctr := fun i : I₀ => Sum.elim (fun a : P => χ a a)
        (fun s => (charts s).chart.chart.symm (Completion.surfaceMap disk s)) i
      let valid := fun i : I₀ => Sum.elim
        (fun a : P => (χ a).target ∩ ((χ a).symm ⁻¹' (T a).baseSet))
        (fun s => ASDGeometry.uniformizingSource G ν (charts s).chart) i
      let ord := fun i : I₀ => Sum.elim (fun _ => 1) (fun _ => ν) i
      let ell := fun i : I₀ => Sum.elim (fun _ => 0) (fun s => (charts s).ell) i
      let base := fun i : I₀ => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
      let I := {i : I₀ // base i ∈ Ω}
      let inside := fun (i : I₀) (r : ℝ) => Sum.elim
        (fun a : P => MapsTo (χ a).symm (Metric.closedBall (χ a a) r) Ω₀)
        (fun s : Completion.Surface disk =>
          let ψ := (charts s).chart.chart
          let c := ψ.symm (Completion.surfaceMap disk s)
          ∃ ρ : ℝ, 0 < ρ ∧ ρ < Real.pi ∧ r = ρ / 2 ∧
            Metric.closedBall c ρ ⊆ ASDGeometry.uniformizingSource G ν (charts s).chart ∧
            {p : P | p.val ∈ ψ.target ∧ dist (ψ.symm p.val) c < ρ} ⊆ Ω₀) i
      let domain := fun i : I₀ => Sum.elim (fun a : P => (χ a).target)
        (fun s => ASDGeometry.uniformizingSource G ν (charts s).chart) i
      let chart := fun i : I => i.val
      let above := fun (i : I) (z : Model 4) (q : P) =>
        Sum.elim (fun a : P => (χ a).symm z = q)
          (fun s => ∃ hz : z ∈ atCover S s,
            ASDAdjoint.coverPoint ν (charts s).chart ⟨z,hz⟩ = q) (chart i)
      ∃ (R sgn₀ : I → ℝ) (g : I → MetricField)
        (A : I → ℕ → Fin 4 → Model 4 → V) (D₀ : I → ℕ → Fin 4 → Fin 4 → Model 4 → V),
      let K := fun i : I => Metric.closedBall (ctr i.val) (R i)
      let U := fun i : I => Metric.ball (ctr i.val) (R i)
      (∀ i : I,
        SameFullPhysicalInput S x F hG i.val (R i) (sgn₀ i) (g i) (A i) (D₀ i) ∧
        SameOriginalChartRows S x i.val (R i) (A i) ∧
        0 < R i ∧ K i ⊆ valid i.val ∧ inside i.val (R i) ∧
        (∀ s, i.val = .inr s → ASDGeometry.normalProjection (ctr i.val) = 0) ∧
        SameArbitrarilySmallPhysicalWindows m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec
          (ord i.val) (ell i.val) (sgn₀ i) (ctr i.val) (K i) (U i) (g i) (A i) (D₀ i)) ∧
      (∀ s, base (.inr s) ∈ Ω → ASDGeometry.normalProjection (ctr (.inr s)) = 0) ∧
      (∀ i, K i ⊆ domain i.val ∧
        (∀ z ∈ K i, ∀ q, above i z q → q ∈ Ω₀) ∧
        (∀ z ∈ U i, ∀ q, above i z q → q ∈ Ω₀)) ∧
      ∀ (i : I) (α : E4 ≃ₜ E4), α '' ClosedBall ⊆ U i →
        α '' ClosedBall ⊆ valid i.val ∧
        α '' Metric.ball 0 (1 / 8 : ℝ) ⊆ domain i.val ∧
        (∀ z ∈ ClosedBall, ∀ q, above i (α z) q → q ∈ Ω₀) := by
  intro m basisColor
  have witnesses :=
    local_curvature_supplies_one_physical_family_over_all_centers_in_the_open_region.{u}
      m basisColor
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
  intro P μ₀ plus hG hν Ω hΩ Ω₀ x F f E₀ hE hsmall hx hf hmass hself hweighted
  have both :=
    bounds.2.2.2 (Knot := Knot) (disk := disk) (ν := ν) (omega := omega)
      S hG hν Ω hΩ x F f E₀ hE hsmall hx hf hmass hself hweighted
  intro I₀ charts χ T ctr valid ord ell base I inside domain chart above

  refine Exists.elim both (fun R hR => ?_)
  refine Exists.elim hR (fun sgn₀ hsgn => ?_)
  refine Exists.elim hsgn (fun g hg => ?_)
  refine Exists.elim hg (fun A hA => ?_)
  refine Exists.elim hA (fun D₀ rows => ?_)
  let K := fun i : I => Metric.closedBall (ctr i.val) (R i)
  let U := fun i : I => Metric.ball (ctr i.val) (R i)
  have forgetFrame (j : I₀) : valid j ⊆ domain j := by
    cases j with
    | inl a => exact Set.inter_subset_left
    | inr s => exact Subset.rfl
  have hdomain (i : I) : K i ⊆ domain i.val :=
    ((rows i).2.2.2.1).trans (forgetFrame i.val)
  have hclosed (i : I) : ∀ z ∈ K i, ∀ q, above i z q → q ∈ Ω₀ := by
    have localized := (rows i).2.2.2.2
    exact entire_chart_inside S hG Ω i.val (R i) localized.1 localized.2.1
  refine ⟨R, sgn₀, g, A, D₀, rows, ?_, ?_, ?_⟩
  · intro s hs
    let i : I := ⟨.inr s, hs⟩
    exact (rows i).2.2.2.2.2.1 s rfl
  · intro i
    refine ⟨hdomain i, hclosed i, ?_⟩
    intro z hz
    exact hclosed i z (Metric.ball_subset_closedBall hz)
  · intro i α himage
    exact smaller_chart_images Ω₀ (above i) (ctr i.val) (R i) (valid i.val)
      (domain i.val) (rows i).2.2.2.1 (hdomain i) (hclosed i) α himage

end KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalCenterOverTheOpenRegionRetainsItsWholeChartAndAllLifts
