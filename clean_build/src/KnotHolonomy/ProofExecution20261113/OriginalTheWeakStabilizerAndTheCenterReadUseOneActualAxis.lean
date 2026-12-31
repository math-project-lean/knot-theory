import KnotHolonomy.ProofExecution20261113.OriginalSmoothParallelismReadsTheSameTwoCenterSigns
import KnotHolonomy.ProofExecution20261113.OriginalTheSameWeakReducibleSolutionHasOneSmoothUnitAxis

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 45000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Bundle

open KnotHolonomy.ProofExecution20261113.OriginalSmoothParallelismReadsTheSameTwoCenterSigns
open KnotHolonomy.ProofExecution20261113.OriginalTheSameWeakReducibleSolutionHasOneSmoothUnitAxis

namespace KnotHolonomy.ProofExecution20261113.OriginalTheWeakStabilizerAndTheCenterReadUseOneActualAxis

universe u

theorem the_weak_stabilizer_and_the_center_read_use_one_actual_axis :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let _Dref := S.nativeAdjoint;
  let μ := S.measure;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let F := ASDWeightedGauge.EndModel;
  let V := ASDWeightedGauge.EndFiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  let EndMap := F →L[ℝ] F;
  S.GeometryConditions →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P EndMap (borel P) (borel EndMap)
    (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt F V a).symmL ℝ q))) →
  let m := S.order;
  let Config := ASDClosedGraph.Configuration E J S.atlas g μ S.reference S.nativeAdjoint m;
  let SmoothRep := fun (a : Config) (aa : ASDAdjoint.CovariantTensor E 1) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref S.nativeAdjoint 1 (m-1) (fun _ => 1) a aa ∧
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel aa;
  ∀ (A : ASDConfiguration.SmoothSU2Connection E) (a : Config) (aa : ASDAdjoint.CovariantTensor E 1),
    SmoothRep a aa → A.val.val = ASDAdjoint.addToConnection E Aref aa →
    0 < omega → omega < 1 / 2 →
    (∀ s : Completion.Surface disk,
      let C := S.atlas.charts s
      let x := C.chart.chart.symm (Completion.surfaceMap disk s)
      (∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ z in 𝓝 x,
        ∀ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart, ∀ v : Model 4,
          ‖aa (ASDAdjoint.coverPoint ν C.chart ⟨z, hz⟩) ![ASDAdjoint.coverTangent ν C.chart ⟨z, hz⟩ v]‖ ≤
            L * ‖v‖)) →
    ASDWeightedGauge.Reducible E H S.atlas g μ m J S.reference S.nativeAdjoint S.nativeEnd a →
    let ad := ASDAdjoint.AdjointModel
    let par := fun (r : ASDAdjoint.CovariantTensor E 0)
        (B : ASDConfiguration.SmoothSU2Connection E) =>
      let R := fun (s : ASDAdjoint.OriginalSection E) (p : P) =>
        ASDAdjoint.AdjointFiber.toEnd _ (r p 0) (s p)
      ∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ASDAdjoint.SmoothOriginalSection E (R s) ∧
        ∀ (q : P) (d : Tan q),
          B.val.val (R s) q d =
            ASDAdjoint.AdjointFiber.toEnd _ (r q 0) (B.val.val s q d)
    let nonscalar := fun (r : ASDAdjoint.CovariantTensor E 0) =>
      ∀ q : P, Module.finrank ℂ (E.Fiber q) = 2 ∧
        ¬ ∃ z : ℂ, ∀ a : E.Fiber q, ASDAdjoint.AdjointFiber.toEnd _ (r q 0) a = z • a
    ∃ n : ASDAdjoint.CovariantTensor E 0,
      CovariantSobolev.SmoothTensor ad n ∧ par n A ∧ nonscalar n ∧
      (∀ q : P, ‖n q 0‖ = 1 ∧ ∀ v : E.Fiber q,
        ASDAdjoint.AdjointFiber.toEnd _ (n q 0)
          (ASDAdjoint.AdjointFiber.toEnd _ (n q 0) v) = -v) ∧
      ∀ j : ASDAdjoint.CovariantTensor E 0,
        (∀ q, ‖j q 0‖ = 1) →
        ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
        ∀ s : Completion.Surface disk,
          let C := (S.atlas.charts s).chart
          let x := C.chart.symm (Completion.surfaceMap disk s)
          ∃ f : Model 4 → ℝ, ContinuousAt f x ∧ (f x = 1 ∨ f x = -1) ∧
            ∀ᶠ z in 𝓝 x, ∀ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C,
              let p := ASDAdjoint.coverPoint ν C ⟨z, hz⟩
              f z = ⟪n p 0, j p 0⟫_ℝ := by
  intro K disk ν omega S G P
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
  intro E J g Aref _Dref μ H
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  intro F V Tan TanMap EndMap hGeom hTan hEnd m Config SmoothRep A a aa hRep hA
    hpos hsmall hb hred ad par nonscalar
  obtain ⟨n, hn, hp, hns, hu, _⟩ :=
    ((the_same_weak_reducible_solution_has_one_smooth_unit_axis
      S hGeom hTan hEnd A a aa hRep hA).2 hred).2
  refine ⟨n, hn, hp, hns, hu, ?_⟩
  intro j hj hOrb
  exact (smooth_parallelism_reads_the_same_two_center_signs S hGeom hpos hsmall
    A aa n j hA hn hp (fun q => ⟨(hu q).1, hj q⟩) hOrb hb).2.2

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let _Dref := S.nativeAdjoint;
  let μ := S.measure;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let F := ASDWeightedGauge.EndModel;
  let V := ASDWeightedGauge.EndFiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  let EndMap := F →L[ℝ] F;
  S.GeometryConditions →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P EndMap (borel P) (borel EndMap)
    (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt F V a).symmL ℝ q))) →
  let m := S.order;
  let Config := ASDClosedGraph.Configuration E J S.atlas g μ S.reference S.nativeAdjoint m;
  let SmoothRep := fun (a : Config) (aa : ASDAdjoint.CovariantTensor E 1) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref S.nativeAdjoint 1 (m-1) (fun _ => 1) a aa ∧
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel aa;
  ∀ (A : ASDConfiguration.SmoothSU2Connection E) (a : Config) (aa : ASDAdjoint.CovariantTensor E 1),
    SmoothRep a aa → A.val.val = ASDAdjoint.addToConnection E Aref aa →
    0 < omega → omega < 1 / 2 →
    (∀ s : Completion.Surface disk,
      let C := S.atlas.charts s
      let x := C.chart.chart.symm (Completion.surfaceMap disk s)
      (∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ z in 𝓝 x,
        ∀ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart, ∀ v : Model 4,
          ‖aa (ASDAdjoint.coverPoint ν C.chart ⟨z, hz⟩) ![ASDAdjoint.coverTangent ν C.chart ⟨z, hz⟩ v]‖ ≤
            L * ‖v‖)) →
    ASDWeightedGauge.Reducible E H S.atlas g μ m J S.reference S.nativeAdjoint S.nativeEnd a →
    let ad := ASDAdjoint.AdjointModel
    let par := fun (r : ASDAdjoint.CovariantTensor E 0)
        (B : ASDConfiguration.SmoothSU2Connection E) =>
      let R := fun (s : ASDAdjoint.OriginalSection E) (p : P) =>
        ASDAdjoint.AdjointFiber.toEnd _ (r p 0) (s p)
      ∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ASDAdjoint.SmoothOriginalSection E (R s) ∧
        ∀ (q : P) (d : Tan q),
          B.val.val (R s) q d =
            ASDAdjoint.AdjointFiber.toEnd _ (r q 0) (B.val.val s q d)
    let nonscalar := fun (r : ASDAdjoint.CovariantTensor E 0) =>
      ∀ q : P, Module.finrank ℂ (E.Fiber q) = 2 ∧
        ¬ ∃ z : ℂ, ∀ a : E.Fiber q, ASDAdjoint.AdjointFiber.toEnd _ (r q 0) a = z • a
    ∃ n : ASDAdjoint.CovariantTensor E 0,
      CovariantSobolev.SmoothTensor ad n ∧ par n A ∧ nonscalar n ∧
      (∀ q : P, ‖n q 0‖ = 1 ∧ ∀ v : E.Fiber q,
        ASDAdjoint.AdjointFiber.toEnd _ (n q 0)
          (ASDAdjoint.AdjointFiber.toEnd _ (n q 0) v) = -v) ∧
      ∀ j : ASDAdjoint.CovariantTensor E 0,
        (∀ q, ‖j q 0‖ = 1) →
        ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
        ∀ s : Completion.Surface disk,
          let C := (S.atlas.charts s).chart
          let x := C.chart.symm (Completion.surfaceMap disk s)
          ∃ f : Model 4 → ℝ, ContinuousAt f x ∧ (f x = 1 ∨ f x = -1) ∧
            ∀ᶠ z in 𝓝 x, ∀ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C,
              let p := ASDAdjoint.coverPoint ν C ⟨z, hz⟩
              f z = ⟪n p 0, j p 0⟫_ℝ := the_weak_stabilizer_and_the_center_read_use_one_actual_axis.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheWeakStabilizerAndTheCenterReadUseOneActualAxis
