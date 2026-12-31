import KnotHolonomy.ProofExecution20261113.OriginalLocalAlmostEverywhereRowsGiveTheSameRegularAndAxisRepresentatives
import KnotHolonomy.ProofExecution20261113.OriginalOnlyTheScalarPrimitiveOfTheActualClosedChartRowsRemains

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 160000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.GaugeGeometry CovariantSobolev InnerProductSpace
open OriginalASDNativeAdjointConnectionPreservesItsActualInnerProduct OriginalASDCompactChartDivergenceHasItsActualMetricVolumeCancellation
open PhysicalTangentMetric.PhysicalTangent
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalTheChosenUnitRepresentativeSuppliesAllSixClosedChartRows
open OriginalOneActualPrimitiveSufficesForTheEntireSelectedFixedKernel

namespace KnotHolonomy.ProofExecution20261113.OriginalTheCartanKernelReducesToActualLocalFourRowRegularity

universe u

theorem the_cartan_kernel_reduces_to_actual_local_four_row_regularity :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), 0 < ν → S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let m := S.order
    let φ := S.weight
    let Dref := S.nativeAdjoint
    let Aref := S.reference
    let ad := ASDAdjoint.AdjointModel
    let Adj := ASDAdjoint.Fiber E
    let Tan := TangentSpace (𝓡 4) (M := P)
    let TanMap := Model 4 →L[ℝ] Model 4
    let fixedTan := fun a q : P =>
      ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q)
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
    let AdjMap := ad →L[ℝ] ad
    (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
      (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad Adj a).symmL ℝ q))) →
    (let H := S.endGeometry
     letI := H.fiberBundle
     letI := H.vectorBundle
     let F := ASDWeightedGauge.EndModel
     let V := ASDWeightedGauge.EndFiber E
     ∀ a : P, @Measurable P (F →L[ℝ] F) (borel P) (borel (F →L[ℝ] F))
       (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
         ((trivializationAt F V a).symmL ℝ q))) →
    (∀ side : Bool,
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (S.boundary side) ∧
      ∀ p v, ∃ t : ℝ, (S.boundary side).val p v = t • BoundaryModel.generator) →
    S.EndWeightConditions (fun _ => True) →
    ∀ (a : S.Solution) (U : ASDConfiguration.SmoothSU2Connection E)
      (n : ASDSectors.IntegerClass disk)
      (Line : ASDSectors.LineSector.{u} disk G (fun p => -n p))
      (e : ASDSectors.SplitBundleIso G Line.toFramedLine E),
    let pr := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
      e.val q (((e.val q).symm w).1, 0)
    (∀ q : S.normalReduction.neighborhood, ∀ w : E.AmbientFiber q.val,
      pr q.val w = S.normalReduction.projection q w) →
    (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ∀ (q : P) (v : Tan q),
        U.val.val (fun p => pr p.val (s p)) q v = pr q.val (U.val.val s q v)) →
    ∀ b : ASDAdjoint.CovariantTensor E 1,
    ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m a.val b →
    U.val.val = ASDAdjoint.addToConnection E Aref.val.val b →
    ∀ J : ASDAdjoint.CovariantTensor E 0,
    (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) →
    ∀ Ah : Submodule ℝ (ASDLinearization.SourceSpace μ m),
    ∀ hX : (Ah : Set _) = ASDLinearization.SourceSet E S.adjoint S.atlas g μ Aref Dref m,
    let encAh : Ah ≃ₜ ASDDomains.Sobolev E S.adjoint S.atlas g μ Aref.val.val Dref 1 m :=
      Homeomorph.setCongr hX
    let PhysOne := fun (x : Ah) (T : ASDAdjoint.CovariantTensor E 1) =>
      ASDDomains.PhysicalRealization E S.adjoint S.atlas g μ Aref.val.val Dref 1 m
        (fun _ => 1) (encAh x) T
    ∀ incl : Ah → S.Configuration,
    (∀ x T, PhysOne x T → ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ
      Aref Dref m (incl x) (fun q => b q + φ q • T q)) →
    ∀ (Y : Submodule ℝ (ASDLinearization.TargetSpace μ m)) (L₀ : Ah →L[ℝ] Y),
    ASDLinearization.Realizes E S.adjoint S.atlas g μ Aref Dref m φ b Ah Y L₀ →
    ActualSourceFrameReads S →
    ∀ c₀ : ASDLinearization.ScalarCore E S.adjoint S.atlas g μ Aref Dref m,
    (∀ q, ‖J q 0‖ = 1) →
    c₀.val.val = (fun q => φ q • J q) →
    (∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => J p 0) q v) s =
      ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (ASDAdjoint.AdjointFiber.toEnd _ (b q ![v]) s) -
      ASDAdjoint.AdjointFiber.toEnd _ (b q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)) →
    let Comm := fun (T : ASDAdjoint.CovariantTensor E 1) (q : P) =>
      ∀ (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (ASDAdjoint.AdjointFiber.toEnd _ (T q ![v]) s) =
        ASDAdjoint.AdjointFiber.toEnd _ (T q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)
    ∀ P₁ : Ah →L[ℝ] Ah,
    (∀ x D, PhysOne x D → (P₁ x = 0 ↔ ∀ᵐ q ∂μ, Comm D q)) →
    (∀ D : ASDAdjoint.CovariantTensor E 1,
      let β := fun (q : P) (v : Tan q) => φ q * ⟪D q ![v], J q 0⟫_ℝ
      let frame := metricFrame g
      let α := fun (q : P) (i : Fin 4) => β q (frame q i)
      Integrable (fun q => ∑ i : Fin 4, α q i ^ 2) μ →
      (∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → HasCompactSupport χ →
          let test := fun q => ∑ i : Fin 4, mvfderiv (𝓡 4) χ q (frame q i) * α q i
          Integrable test μ ∧ (∫ q, test q ∂μ) = 0) →
      (∀ a₀ : P,
        let c := extChartAt (𝓡 4) a₀
        let row := fun (i : Fin 4) (z : Model 4) =>
          β (c.symm z) (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame a₀ z i)
        let e₀ := EuclideanSpace.basisFun (Fin 4) ℝ
        (∀ K₀ : Set (Model 4), IsCompact K₀ → K₀ ⊆ c.target →
          ∀ i, MemLp (row i) 2 (volume.restrict K₀)) ∧
        ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ c.target →
          ∀ i j : Fin 4, Integrable (fun z => row j z * fderiv ℝ ψ z (e₀ i)) ∧
            (∫ z, row j z * fderiv ℝ ψ z (e₀ i)) = (∫ z, row i z * fderiv ℝ ψ z (e₀ j))) →
      let c := fun p : P => extChartAt (𝓡 4) p;
      (∀ p : P, ∀ x ∈ (c p).target, ∃ O : Set (Model 4),
        IsOpen O ∧ x ∈ O ∧ O ⊆ (c p).target ∧
        ∃ H : Model 4 → Fin 4 → ℝ,
          (∀ i, ContDiffOn ℝ ∞ (fun w => H w i) O) ∧
          (∀ᵐ w ∂volume.restrict O, ∀ i, H w i = β ((c p).symm w)
            (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p w i))) ∧
      (∀ s : Completion.Surface disk,
          let C := (S.atlas.charts s).chart
          let D := ASDAdjoint.OffAxisSource (G := G) ν C
          let φ : D → P := ASDAdjoint.coverPoint ν C
          let j := ASDAdjoint.coverTangent ν C
          let E := Model 4
          let x₀ := C.chart.symm (Completion.surfaceMap disk s)
          ∃ r₁ : ℝ, 0 < r₁ ∧
          let W := Metric.ball x₀ r₁
          Metric.closedBall x₀ r₁ ⊆ ASDGeometry.uniformizingSource G ν C ∧
          ∃ H : E → Fin 4 → ℝ, (∀ i, ContDiffOn ℝ ∞ (fun x => H x i) W) ∧
            (∀ᵐ x ∂volume.restrict W, ∀ h : x ∈ D, ∀ i : Fin 4,
              H x i = β (φ ⟨x,h⟩) (j ⟨x,h⟩ (EuclideanSpace.basisFun (Fin 4) ℝ i))))) →
    ∀ x, P₁ x = 0 → L₀ x = 0 → x = 0 := by
  classical
  intro K disk ν omega S hν hGeom G P μ E g m φ Dref Aref ad Adj Tan TanMap
    fixedTan hTan AdjMap hAdj hEnd hAb hWeight a U n Line e pr hN hpar b hrep hA
    J hAct Ah hX encAh PhysOne incl hIncl Y L₀ hr hFrame c₀ hJ hJc hJpar Comm P₁ haxis hlocal
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  refine OriginalOnlyTheScalarPrimitiveOfTheActualClosedChartRowsRemains.only_the_scalar_primitive_of_the_actual_closed_chart_rows_remains.{u}
    S hν hGeom hTan hAdj hEnd hAb hWeight a U n Line e hN hpar b hrep hA J hAct
    Ah hX incl hIncl Y L₀ hr hFrame c₀ hJ hJc hJpar P₁ haxis ?_
  intro D β frame α hsq htest hrows
  obtain ⟨hreg,hax⟩ := hlocal D hsq htest hrows
  let A : ∀ q : P, Tan q →L[ℝ] Adj q :=
    fun q => (ContinuousMultilinearMap.ofSubsingleton ℝ (Tan q) (Adj q) (0 : Fin 1)).symm (D q)
  have hA₁ (q : P) (v : Tan q) : A q v = D q ![v] := by
    have htuple : ![v] = (fun _ : Fin 1 => v) := by
      funext i
      exact congrArg (![v] : Fin 1 → Tan q) (Subsingleton.elim i (0 : Fin 1))
    rw [htuple]
    rfl
  let B : ∀ q : P, Tan q →L[ℝ] ℝ :=
    fun q => φ q • ((innerSL ℝ (J q 0)).comp (A q))
  have hB (q : P) (v : Tan q) : B q v = β q v := by
    change φ q * ⟪J q 0, A q v⟫_ℝ = φ q * ⟪D q ![v], J q 0⟫_ℝ
    rw [hA₁, real_inner_comm]
  have supply := OriginalLocalAlmostEverywhereRowsGiveTheSameRegularAndAxisRepresentatives.local_almost_everywhere_rows_give_the_same_regular_and_axis_representatives.{u}
    S hGeom hFrame B
  let c := fun p : P => extChartAt (𝓡 4) p
  let R : (∀ q : P, Tan q → ℝ) → Prop := fun f =>
    (∀ p : P, ∀ x ∈ (c p).target, ∃ O : Set (Model 4),
      IsOpen O ∧ x ∈ O ∧ O ⊆ (c p).target ∧
      ∃ H : Model 4 → Fin 4 → ℝ,
        (∀ i, ContDiffOn ℝ ∞ (fun w => H w i) O) ∧
        (∀ᵐ w ∂volume.restrict O, ∀ i, H w i = f ((c p).symm w)
          (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p w i))) →
    0 < ν →
    (∀ a₀ : P,
      let c := extChartAt (𝓡 4) a₀
      let row := fun (i : Fin 4) (z : Model 4) =>
        f (c.symm z) (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame a₀ z i)
      let e₀ := EuclideanSpace.basisFun (Fin 4) ℝ
      ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ c.target →
        ∀ i j : Fin 4,
          (∫ z, row j z * fderiv ℝ ψ z (e₀ i)) = (∫ z, row i z * fderiv ℝ ψ z (e₀ j))) →
    (∀ s : Completion.Surface disk,
        let C := (S.atlas.charts s).chart
        let D := ASDAdjoint.OffAxisSource (G := G) ν C
        let φ : D → P := ASDAdjoint.coverPoint ν C
        let j := ASDAdjoint.coverTangent ν C
        let E := Model 4
        let x₀ := C.chart.symm (Completion.surfaceMap disk s)
        ∃ r₁ : ℝ, 0 < r₁ ∧
        let W := Metric.ball x₀ r₁
        Metric.closedBall x₀ r₁ ⊆ ASDGeometry.uniformizingSource G ν C ∧
        ∃ H : E → Fin 4 → ℝ, (∀ i, ContDiffOn ℝ ∞ (fun x => H x i) W) ∧
          (∀ᵐ x ∂volume.restrict W, ∀ h : x ∈ D, ∀ i : Fin 4,
            H x i = f (φ ⟨x,h⟩) (j ⟨x,h⟩ (EuclideanSpace.basisFun (Fin 4) ℝ i)))) →
    let r := fun (q : P) (i : Fin 4) => f q (metricFrame S.metricData.metric q i)
    ∃ Φ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Φ ∧
      (∀ᵐ q ∂S.measure, ∀ i, mvfderiv (𝓡 4) Φ q (metricFrame S.metricData.metric q i) = r q i)
  have hfun : (fun (q : P) (v : Tan q) => B q v) = β := by
    funext q v
    exact hB q v
  have hscalar : R β := Eq.mp (congrArg R hfun) supply
  refine hscalar hreg hν ?_ hax
  exact fun a₀ ψ hψ hc ht i j => ((hrows a₀).2 ψ hψ hc ht i j).2

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), 0 < ν → S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let m := S.order
    let φ := S.weight
    let Dref := S.nativeAdjoint
    let Aref := S.reference
    let ad := ASDAdjoint.AdjointModel
    let Adj := ASDAdjoint.Fiber E
    let Tan := TangentSpace (𝓡 4) (M := P)
    let TanMap := Model 4 →L[ℝ] Model 4
    let fixedTan := fun a q : P =>
      ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q)
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
    let AdjMap := ad →L[ℝ] ad
    (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
      (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad Adj a).symmL ℝ q))) →
    (let H := S.endGeometry
     letI := H.fiberBundle
     letI := H.vectorBundle
     let F := ASDWeightedGauge.EndModel
     let V := ASDWeightedGauge.EndFiber E
     ∀ a : P, @Measurable P (F →L[ℝ] F) (borel P) (borel (F →L[ℝ] F))
       (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
         ((trivializationAt F V a).symmL ℝ q))) →
    (∀ side : Bool,
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (S.boundary side) ∧
      ∀ p v, ∃ t : ℝ, (S.boundary side).val p v = t • BoundaryModel.generator) →
    S.EndWeightConditions (fun _ => True) →
    ∀ (a : S.Solution) (U : ASDConfiguration.SmoothSU2Connection E)
      (n : ASDSectors.IntegerClass disk)
      (Line : ASDSectors.LineSector.{u} disk G (fun p => -n p))
      (e : ASDSectors.SplitBundleIso G Line.toFramedLine E),
    let pr := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
      e.val q (((e.val q).symm w).1, 0)
    (∀ q : S.normalReduction.neighborhood, ∀ w : E.AmbientFiber q.val,
      pr q.val w = S.normalReduction.projection q w) →
    (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ∀ (q : P) (v : Tan q),
        U.val.val (fun p => pr p.val (s p)) q v = pr q.val (U.val.val s q v)) →
    ∀ b : ASDAdjoint.CovariantTensor E 1,
    ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m a.val b →
    U.val.val = ASDAdjoint.addToConnection E Aref.val.val b →
    ∀ J : ASDAdjoint.CovariantTensor E 0,
    (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) →
    ∀ Ah : Submodule ℝ (ASDLinearization.SourceSpace μ m),
    ∀ hX : (Ah : Set _) = ASDLinearization.SourceSet E S.adjoint S.atlas g μ Aref Dref m,
    let encAh : Ah ≃ₜ ASDDomains.Sobolev E S.adjoint S.atlas g μ Aref.val.val Dref 1 m :=
      Homeomorph.setCongr hX
    let PhysOne := fun (x : Ah) (T : ASDAdjoint.CovariantTensor E 1) =>
      ASDDomains.PhysicalRealization E S.adjoint S.atlas g μ Aref.val.val Dref 1 m
        (fun _ => 1) (encAh x) T
    ∀ incl : Ah → S.Configuration,
    (∀ x T, PhysOne x T → ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ
      Aref Dref m (incl x) (fun q => b q + φ q • T q)) →
    ∀ (Y : Submodule ℝ (ASDLinearization.TargetSpace μ m)) (L₀ : Ah →L[ℝ] Y),
    ASDLinearization.Realizes E S.adjoint S.atlas g μ Aref Dref m φ b Ah Y L₀ →
    ActualSourceFrameReads S →
    ∀ c₀ : ASDLinearization.ScalarCore E S.adjoint S.atlas g μ Aref Dref m,
    (∀ q, ‖J q 0‖ = 1) →
    c₀.val.val = (fun q => φ q • J q) →
    (∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => J p 0) q v) s =
      ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (ASDAdjoint.AdjointFiber.toEnd _ (b q ![v]) s) -
      ASDAdjoint.AdjointFiber.toEnd _ (b q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)) →
    let Comm := fun (T : ASDAdjoint.CovariantTensor E 1) (q : P) =>
      ∀ (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (ASDAdjoint.AdjointFiber.toEnd _ (T q ![v]) s) =
        ASDAdjoint.AdjointFiber.toEnd _ (T q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)
    ∀ P₁ : Ah →L[ℝ] Ah,
    (∀ x D, PhysOne x D → (P₁ x = 0 ↔ ∀ᵐ q ∂μ, Comm D q)) →
    (∀ D : ASDAdjoint.CovariantTensor E 1,
      let β := fun (q : P) (v : Tan q) => φ q * ⟪D q ![v], J q 0⟫_ℝ
      let frame := metricFrame g
      let α := fun (q : P) (i : Fin 4) => β q (frame q i)
      Integrable (fun q => ∑ i : Fin 4, α q i ^ 2) μ →
      (∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → HasCompactSupport χ →
          let test := fun q => ∑ i : Fin 4, mvfderiv (𝓡 4) χ q (frame q i) * α q i
          Integrable test μ ∧ (∫ q, test q ∂μ) = 0) →
      (∀ a₀ : P,
        let c := extChartAt (𝓡 4) a₀
        let row := fun (i : Fin 4) (z : Model 4) =>
          β (c.symm z) (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame a₀ z i)
        let e₀ := EuclideanSpace.basisFun (Fin 4) ℝ
        (∀ K₀ : Set (Model 4), IsCompact K₀ → K₀ ⊆ c.target →
          ∀ i, MemLp (row i) 2 (volume.restrict K₀)) ∧
        ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ c.target →
          ∀ i j : Fin 4, Integrable (fun z => row j z * fderiv ℝ ψ z (e₀ i)) ∧
            (∫ z, row j z * fderiv ℝ ψ z (e₀ i)) = (∫ z, row i z * fderiv ℝ ψ z (e₀ j))) →
      let c := fun p : P => extChartAt (𝓡 4) p;
      (∀ p : P, ∀ x ∈ (c p).target, ∃ O : Set (Model 4),
        IsOpen O ∧ x ∈ O ∧ O ⊆ (c p).target ∧
        ∃ H : Model 4 → Fin 4 → ℝ,
          (∀ i, ContDiffOn ℝ ∞ (fun w => H w i) O) ∧
          (∀ᵐ w ∂volume.restrict O, ∀ i, H w i = β ((c p).symm w)
            (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p w i))) ∧
      (∀ s : Completion.Surface disk,
          let C := (S.atlas.charts s).chart
          let D := ASDAdjoint.OffAxisSource (G := G) ν C
          let φ : D → P := ASDAdjoint.coverPoint ν C
          let j := ASDAdjoint.coverTangent ν C
          let E := Model 4
          let x₀ := C.chart.symm (Completion.surfaceMap disk s)
          ∃ r₁ : ℝ, 0 < r₁ ∧
          let W := Metric.ball x₀ r₁
          Metric.closedBall x₀ r₁ ⊆ ASDGeometry.uniformizingSource G ν C ∧
          ∃ H : E → Fin 4 → ℝ, (∀ i, ContDiffOn ℝ ∞ (fun x => H x i) W) ∧
            (∀ᵐ x ∂volume.restrict W, ∀ h : x ∈ D, ∀ i : Fin 4,
              H x i = β (φ ⟨x,h⟩) (j ⟨x,h⟩ (EuclideanSpace.basisFun (Fin 4) ℝ i))))) →
    ∀ x, P₁ x = 0 → L₀ x = 0 → x = 0 := the_cartan_kernel_reduces_to_actual_local_four_row_regularity.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheCartanKernelReducesToActualLocalFourRowRegularity
