import KnotHolonomy.ProofExecution20261113.OriginalOneActualRawReferenceDeterminesEveryChosenPhysicalOneFormOnEachOrdinaryOrBranchedWindow
import KnotHolonomy.ProofExecution20261113.OriginalPrescribedWeakPhysicalWindowsReadTheActualFullCurvatureInBothFrames

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical

set_option maxHeartbeats 1070000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket curvatureRow)
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
open KnotHolonomy.Dots.Development.ManifoldConnections
open OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows
open OriginalOrdinaryFrameRecoversItsActualReferenceOneForm
open OriginalOneActualRawReferenceDeterminesEveryChosenPhysicalOneFormOnEachOrdinaryOrBranchedWindow
open private equal_of_adjoint_coordinates from
  KnotHolonomy.ProofExecution20261113.OriginalPrescribedWeakPhysicalWindowsReadTheActualFullCurvatureInBothFrames
open private cover_curvature_action_is_adjoint_curvature from
  KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature

namespace KnotHolonomy.ProofExecution20261113.OriginalOneAndTheSameReferenceLawReadsItsActualCurvatureOnBothPhysicalCharts

universe u

private theorem curvature_eq_on_open_window
    (W : Set (Model 4)) (hW : IsOpen W)
    (r r' : Fin 4 → Model 4 → ASDAdjoint.AdjointModel)
    (agree : ∀ j z, z ∈ W → r j z = r' j z)
    (z : Model 4) (hz : z ∈ W) :
    let e := S4StereographicMetric.basis
    curvatureRow (fun i => r i z) (fun i j => fderiv ℝ (r j) z (e i)) =
      curvatureRow (fun i => r' i z) (fun i j => fderiv ℝ (r' j) z (e i)) := by
  intro e
  have partialEq (j : Fin 4) : fderiv ℝ (r j) z = fderiv ℝ (r' j) z := by
    have hlocal : r j =ᶠ[𝓝 z] r' j :=
      Filter.eventually_of_mem (hW.mem_nhds hz) (fun y hy => agree j y hy)
    exact hlocal.fderiv_eq
  have values : (fun i => r i z) = (fun i => r' i z) :=
    funext (fun i => agree i z hz)
  have derivatives : (fun i j => fderiv ℝ (r j) z (e i)) =
      (fun i j => fderiv ℝ (r' j) z (e i)) := by
    funext i j
    rw [partialEq j]
  rw [values, derivatives]

private theorem ordinary_window_curvature :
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
      ∀ W : Set (Model 4), IsOpen W → W ⊆ U →
      ∀ r : Fin 4 → Model 4 → V,
        (∀ z ∈ W, ∀ i (m l : Fin ASDDomains.coefficientDimension),
          b.repr (bracket (r i z) (b l)) m =
            CovariantWeakSobolev.connectionCoefficient V S.nativeAdjoint.val b a i m l z) →
        ∀ Fref : ASDClosedGraph.TwoForm E,
          ASDClosedGraph.CurvatureRepresents E S.reference.val.val Fref →
          ∀ z ∈ W, ∀ i j,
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
  intro a χ T U b e W hW hWU r hcoeff Fref href z hz
  obtain ⟨r', _, hcoeff', hcartan⟩ :=
    the_actual_ordinary_reference_has_the_same_coefficients_and_cartan_rows_on_the_whole_chart S a
  have agree (i : Fin 4) (y : Model 4) (hy : y ∈ W) : r i y = r' i y := by
    apply equal_of_adjoint_coordinates
    intro m l
    exact (hcoeff y hy i m l).trans (hcoeff' y (hWU hy) i m l).symm
  rw [curvature_eq_on_open_window W hW r r' agree z hz]
  exact hcartan Fref href z (hWU hz)

private theorem cover_window_curvature :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let V := ASDAdjoint.AdjointModel
    let X := Model 4
    let _g := S.metricData.metric
    let D₀ := S.nativeAdjoint
    let e := S4StereographicMetric.basis
    S.GeometryConditions →
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s
      let U := ASDGeometry.uniformizingSource G ν C.chart
      let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart
      ∀ W : Set X, IsOpen W → W ⊆ U →
      ∀ (r : Fin 4 → X → V) (BC : X → X →L[ℝ] V →L[ℝ] V),
        ASDAdjoint.CoverConnectionCondition E C J S.reference.val.val D₀ BC →
        (∀ j z, z ∈ W → bracket (r j z) = BC z (e j)) →
        ∀ Fref : ASDClosedGraph.TwoForm E,
          ASDClosedGraph.CurvatureRepresents E S.reference.val.val Fref →
          ∀ z ∈ W, ∀ hz : z ∈ U₀,
            let y : U₀ := ⟨z, hz⟩
            let p := ASDAdjoint.coverPoint ν C.chart y
            ∀ j k,
              curvatureRow (fun i => r i z) (fun i j => fderiv ℝ (r j) z (e i)) j k =
                C.fiberIsometry y (Fref p ![ASDAdjoint.coverTangent ν C.chart y (e j),
                  ASDAdjoint.coverTangent ν C.chart y (e k)]) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro V X g D₀ e hG s C U U₀ W hW hWU r BC hBC hr Fref hRef
  obtain ⟨L, hLeft, hRec⟩ :=
    ReferenceSupport.the_actual_skew_cover_operator_recovers_its_unique_adjoint_coefficient
  let r' : Fin 4 → X → V := fun j z => L (BC z (e j))
  have agree (j : Fin 4) (z : X) (hz : z ∈ W) : r j z = r' j z := by
    exact (hLeft (r j z)).symm.trans (congrArg L (hr j z hz))
  have recover (z : X) (hz : z ∈ W) (v : X) :
      bracket (L (BC z v)) = BC z v :=
    hRec _ (hBC.2.1 z (hWU hz) v)
  have cartan :=
    ReferenceCartanSupport.the_recovered_actual_reference_rows_have_their_same_cartan_coefficient
      W hW BC (hBC.1.mono hWU) L recover
  let α := S.metricData.normalConnections s
  let B := S.metricData.surfaceMetrics s
  let gC := actualCoverSmoothMetric ν B α (hG.metric.2.1.2.1 s)
  have hGMetric (z : U₀) (v w : Model 4) :
      gC.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm w) =
        g.tensor (ASDAdjoint.coverPoint ν C.chart z)
          (ASDAdjoint.coverTangent ν C.chart z v) (ASDAdjoint.coverTangent ν C.chart z w) :=
    (actual_raw_original_metric_is_same_bundled_cover_pullback S hG s z v w).symm
  intro z hz hoff y p j k
  rw [curvature_eq_on_open_window W hW r r' agree z hz]
  apply hLeft.injective
  exact (cartan z hz j k).trans
    (cover_curvature_action_is_adjoint_curvature E J g gC S.reference D₀ Fref hRef
      C BC hBC hGMetric y (e j) (e k))

theorem one_and_the_same_reference_law_reads_its_actual_curvature_on_both_physical_charts :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let g := S.metricData.metric
    let b := ASDDomains.coefficientBasis
    let A₀ := S.reference.val.val
    let D₀ := S.nativeAdjoint
    let k := S.order - 1
    let V := ASDAdjoint.AdjointModel
    let X := Model 4
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let valid := fun i : I => Sum.elim (fun a => AdjointTensorChartReadout.chartDomain E J a)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let e := S4StereographicMetric.basis
    let H := ASDAdjoint.CovariantTensor E 1
    let Phys := fun (x : S.Configuration) (h : H) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) x h
    let read := fun (i : I) (h : H) (z : X) => Sum.elim
      (fun a : P => (continuousMultilinearCurryFin1 ℝ X V).symm (anchoredHomRead V a h z))
      (fun s => originalActualOffAxisCoverTensor E J (C s) 1 h z) i
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (i : I) (R : ℝ) (A : ℕ → Fin 4 → X → V),
      let c := ctr i
      let W := Metric.ball c R
      SameOriginalChartRows S x i R A →
      0 < R ∧ Metric.closedBall c R ⊆ valid i ∧
      ∃ r : Fin 4 → X → V, (∀ j, ContDiffOn ℝ ∞ (r j) W) ∧
        Sum.elim (fun a : P => ∀ z ∈ W, ∀ j (o l : Fin ASDDomains.coefficientDimension),
          b.repr (bracket (r j z) (b l)) o =
            CovariantWeakSobolev.connectionCoefficient V D₀.val b a j o l z)
          (fun s => ASDGeometry.normalProjection c = 0 ∧
            ∃ Y : X → X →L[ℝ] V →L[ℝ] V,
              ASDAdjoint.CoverConnectionCondition E (C s) J A₀ D₀ Y ∧
              ∀ j z, z ∈ W → bracket (r j z) = Y z (e j)) i ∧
        (∀ n, ∃ h : H, Phys (x n) h ∧ ∀ z ∈ W, ∀ j,
          A n j z = r j z + read i h z (fun _ => e j)) ∧
        ∀ Fref : ASDClosedGraph.TwoForm E,
          ASDClosedGraph.CurvatureRepresents E S.reference.val.val Fref →
          ∀ z ∈ W,
            let Kr := curvatureRow (fun j => r j z) (fun j k => fderiv ℝ (r k) z (e j))
            Sum.elim (fun a : P => ∀ j k,
              Kr j k = (trivializationAt V (ASDAdjoint.Fiber E) a).continuousLinearMapAt ℝ
                ((χ a).symm z)
                (Fref ((χ a).symm z) ![chartFrame a z j, chartFrame a z k]))
              (fun s => ∀ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart,
                let y : ASDAdjoint.OffAxisSource (G := G) ν (C s).chart := ⟨z, hz⟩
                let p := ASDAdjoint.coverPoint ν (C s).chart y
                ∀ j k, Kr j k = (C s).fiberIsometry y
                  (Fref p ![ASDAdjoint.coverTangent ν (C s).chart y (e j),
                    ASDAdjoint.coverTangent ν (C s).chart y (e k)])) i := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro P
  let : MeasurableSpace P := borel _
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro μ g b A₀ D₀ k V X I C χ ctr valid e H Phys read hG x i R A c W hrows
  obtain ⟨hR, hvalid, r, hsmooth, hconn, hphys⟩ :=
    the_same_original_chart_rows_have_one_fixed_smooth_reference_with_its_connection_law_and_all_physical_values
      S hG x i R A hrows
  refine ⟨hR, hvalid, r, hsmooth, hconn, hphys, ?_⟩
  have hW : IsOpen W := Metric.isOpen_ball
  have hsub : W ⊆ valid i := Metric.ball_subset_closedBall.trans hvalid
  intro Fref hFref z hz Kr
  cases i with
  | inl a =>
    exact ordinary_window_curvature S a W hW hsub r hconn Fref hFref z hz
  | inr s =>
    obtain ⟨_, BC, hBC, hr⟩ := hconn
    exact cover_window_curvature S hG s W hW hsub r BC hBC hr Fref hFref z hz

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let g := S.metricData.metric
    let b := ASDDomains.coefficientBasis
    let A₀ := S.reference.val.val
    let D₀ := S.nativeAdjoint
    let k := S.order - 1
    let V := ASDAdjoint.AdjointModel
    let X := Model 4
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let valid := fun i : I => Sum.elim (fun a => AdjointTensorChartReadout.chartDomain E J a)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let e := S4StereographicMetric.basis
    let H := ASDAdjoint.CovariantTensor E 1
    let Phys := fun (x : S.Configuration) (h : H) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) x h
    let read := fun (i : I) (h : H) (z : X) => Sum.elim
      (fun a : P => (continuousMultilinearCurryFin1 ℝ X V).symm (anchoredHomRead V a h z))
      (fun s => originalActualOffAxisCoverTensor E J (C s) 1 h z) i
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (i : I) (R : ℝ) (A : ℕ → Fin 4 → X → V),
      let c := ctr i
      let W := Metric.ball c R
      SameOriginalChartRows S x i R A →
      0 < R ∧ Metric.closedBall c R ⊆ valid i ∧
      ∃ r : Fin 4 → X → V, (∀ j, ContDiffOn ℝ ∞ (r j) W) ∧
        Sum.elim (fun a : P => ∀ z ∈ W, ∀ j (o l : Fin ASDDomains.coefficientDimension),
          b.repr (bracket (r j z) (b l)) o =
            CovariantWeakSobolev.connectionCoefficient V D₀.val b a j o l z)
          (fun s => ASDGeometry.normalProjection c = 0 ∧
            ∃ Y : X → X →L[ℝ] V →L[ℝ] V,
              ASDAdjoint.CoverConnectionCondition E (C s) J A₀ D₀ Y ∧
              ∀ j z, z ∈ W → bracket (r j z) = Y z (e j)) i ∧
        (∀ n, ∃ h : H, Phys (x n) h ∧ ∀ z ∈ W, ∀ j,
          A n j z = r j z + read i h z (fun _ => e j)) ∧
        ∀ Fref : ASDClosedGraph.TwoForm E,
          ASDClosedGraph.CurvatureRepresents E S.reference.val.val Fref →
          ∀ z ∈ W,
            let Kr := curvatureRow (fun j => r j z) (fun j k => fderiv ℝ (r k) z (e j))
            Sum.elim (fun a : P => ∀ j k,
              Kr j k = (trivializationAt V (ASDAdjoint.Fiber E) a).continuousLinearMapAt ℝ
                ((χ a).symm z)
                (Fref ((χ a).symm z) ![chartFrame a z j, chartFrame a z k]))
              (fun s => ∀ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart,
                let y : ASDAdjoint.OffAxisSource (G := G) ν (C s).chart := ⟨z, hz⟩
                let p := ASDAdjoint.coverPoint ν (C s).chart y
                ∀ j k, Kr j k = (C s).fiberIsometry y
                  (Fref p ![ASDAdjoint.coverTangent ν (C s).chart y (e j),
                    ASDAdjoint.coverTangent ν (C s).chart y (e k)])) i := one_and_the_same_reference_law_reads_its_actual_curvature_on_both_physical_charts.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneAndTheSameReferenceLawReadsItsActualCurvatureOnBothPhysicalCharts
