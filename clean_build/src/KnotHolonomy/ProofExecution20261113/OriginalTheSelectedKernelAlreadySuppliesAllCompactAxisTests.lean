import KnotHolonomy.ProofExecution20261113.OriginalEveryActualCorePairVanishesAgainstTheWeightedAxisTest
import KnotHolonomy.ProofExecution20261113.OriginalEveryCompactScalarTestHasItsTwoActualHilbertRepresentatives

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
open OriginalEveryActualCorePairVanishesAgainstTheWeightedAxisTest
open OriginalEveryCompactScalarTestHasItsTwoActualHilbertRepresentatives

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSelectedKernelAlreadySuppliesAllCompactAxisTests

universe u

theorem the_selected_kernel_already_supplies_all_compact_axis_tests :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions → ActualSourceFrameReads S →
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
    let b := ASDDomains.coefficientBasis
    let Adj := ASDAdjoint.Fiber E
    let Read := fun (p : ℕ) (q : P) => CFCMetricReadout.originalTensorReadout (p := p) (V := Adj) ad g q b
    let Tan := TangentSpace (𝓡 4) (M := P)
    let TanMap := Model 4 →L[ℝ] Model 4
    let fixedTan := fun a q : P =>
      ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q)
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
    S.EndWeightConditions (fun _ => True) →
    ∀ (A : S.Configuration) (a : ASDAdjoint.CovariantTensor E 1),
      ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m A a →
    ∀ (J : ASDAdjoint.CovariantTensor E 0)
      (c₀ : ASDLinearization.ScalarCore E S.adjoint S.atlas g μ Aref Dref m),
    (∀ q, ‖J q 0‖ = 1) →
    c₀.val.val = (fun q => φ q • J q) →
    (∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => J p 0) q v) s =
      ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (ASDAdjoint.AdjointFiber.toEnd _ (a q ![v]) s) -
      ASDAdjoint.AdjointFiber.toEnd _ (a q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)) →
    let X := ASDLinearization.SourceSpace μ m
    let Y := ASDLinearization.TargetSpace μ m
    ∀ (Xhi : Submodule ℝ X) (Yhi : Submodule ℝ Y) (T : Xhi →L[ℝ] Yhi),
    ASDLinearization.Realizes E S.adjoint S.atlas g μ Aref Dref m φ a Xhi Yhi T →
    ∀ x : Xhi, T x = 0 →
    let e := metricFrame g
    ∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → HasCompactSupport χ →
      ∃ W : ASDAdjoint.CovariantTensor E 1,
        (∀ᵐ q ∂μ, ∀ i, W q ![e q i] = mvfderiv (𝓡 4) χ q (e q i) • (φ q • J q 0)) ∧
        Integrable (fun q => ⟪Read 1 q (W q), (x.val 0) q⟫_ℝ) μ ∧
        (∫ q, ⟪Read 1 q (W q), (x.val 0) q⟫_ℝ ∂μ) = 0 := by
  classical
  intro K disk ν omega S hGeom hFrame G P μ E g m φ Dref Aref ad b Adj Read Tan TanMap fixedTan
    hTan hWeight A a hback J c₀ hJ hJc hpar X Y Xhi Yhi T hReal x hx e χ hχ hc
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
  obtain ⟨W,u₁,u₀,hW,_hu,hpair⟩ :=
    every_compact_scalar_test_has_its_two_actual_hilbert_representatives
      S hGeom hFrame J c₀ hJc χ hχ hc
  refine ⟨W, Eventually.of_forall (fun q i => hW q (e q i)), ?_⟩
  let V₀ := fun i : Fin (m-1+1) =>
    ↥(Lp (JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 i.val) 2 μ)
  let V₁ := fun i : Fin (m+1) =>
    ↥(Lp (JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 i.val) 2 μ)
  let p : Y →L[ℝ] ASDDomains.JetSpace μ 0 (m-1) := WithLp.fstL 2 ℝ _ _
  let p₀ : Y →L[ℝ] V₀ 0 := (PiLp.proj (𝕜 := ℝ) (p := 2) (β := V₀) 0).comp p
  let p₁ : X →L[ℝ] V₁ 0 := PiLp.proj (𝕜 := ℝ) (p := 2) (β := V₁) 0
  let Λ := fun w : X × Y => ⟪u₀, (WithLp.ofLp w.2).1 0⟫_ℝ + ⟪u₁, w.1 0⟫_ℝ
  have hclosed : IsClosed {w : X × Y | Λ w = 0} := by
    have hcont : Continuous Λ :=
      (((innerSL ℝ u₀).comp p₀).continuous.comp continuous_snd).add
        (((innerSL ℝ u₁).comp p₁).continuous.comp continuous_fst)
    exact isClosed_eq hcont continuous_const
  have hcore : ASDLinearization.CoreGraph E S.adjoint S.atlas g μ Aref Dref m φ a ⊆
      {w : X × Y | Λ w = 0} := by
    intro w hw
    have htest := every_actual_core_pair_vanishes_against_the_weighted_axis_test
      S hGeom hTan hWeight A a hback J c₀ hJ hJc hpar χ hχ hc W hW w hw
    exact (hpair w.1 w.2).2.symm.trans htest.2
  have hmem : (x.val, (0 : Y)) ∈
      ASDLinearization.ClosedGraph E S.adjoint S.atlas g μ Aref Dref m φ a := by
    rw [← hReal.2.2.2.2]
    refine ⟨x, ?_⟩
    change (x.val, (T x).val) = (x.val, (0 : Y))
    exact congrArg (fun z : Yhi => (x.val, z.val)) hx
  have hzero : Λ (x.val, (0 : Y)) = 0 := closure_minimal hcore hclosed hmem
  let f := fun q : P =>
    ⟪χ q • Read 0 q (φ q • J q), ((WithLp.ofLp (0 : Y)).1 0) q⟫_ℝ +
    ⟪Read 1 q (W q), (x.val 0) q⟫_ℝ
  have hpair₀ : Integrable f μ ∧ (∫ q, f q ∂μ) = Λ (x.val, (0 : Y)) :=
    hpair x.val 0
  have heq : f =ᵐ[μ] fun q => ⟪Read 1 q (W q), (x.val 0) q⟫_ℝ := by
    have hz : ∀ᵐ q ∂μ, ((WithLp.ofLp (0 : Y)).1 0) q = 0 :=
      Lp.coeFn_zero (JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0) 2 μ
    filter_upwards [hz] with q hq
    change ((WithLp.ofLp (0 : Y)).1 0) q = 0 at hq
    dsimp only [f]
    rw [hq, inner_zero_right, zero_add]
  exact ⟨hpair₀.1.congr heq, (integral_congr_ae heq.symm).trans (hpair₀.2.trans hzero)⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions → ActualSourceFrameReads S →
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
    let b := ASDDomains.coefficientBasis
    let Adj := ASDAdjoint.Fiber E
    let Read := fun (p : ℕ) (q : P) => CFCMetricReadout.originalTensorReadout (p := p) (V := Adj) ad g q b
    let Tan := TangentSpace (𝓡 4) (M := P)
    let TanMap := Model 4 →L[ℝ] Model 4
    let fixedTan := fun a q : P =>
      ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q)
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
    S.EndWeightConditions (fun _ => True) →
    ∀ (A : S.Configuration) (a : ASDAdjoint.CovariantTensor E 1),
      ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m A a →
    ∀ (J : ASDAdjoint.CovariantTensor E 0)
      (c₀ : ASDLinearization.ScalarCore E S.adjoint S.atlas g μ Aref Dref m),
    (∀ q, ‖J q 0‖ = 1) →
    c₀.val.val = (fun q => φ q • J q) →
    (∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => J p 0) q v) s =
      ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (ASDAdjoint.AdjointFiber.toEnd _ (a q ![v]) s) -
      ASDAdjoint.AdjointFiber.toEnd _ (a q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)) →
    let X := ASDLinearization.SourceSpace μ m
    let Y := ASDLinearization.TargetSpace μ m
    ∀ (Xhi : Submodule ℝ X) (Yhi : Submodule ℝ Y) (T : Xhi →L[ℝ] Yhi),
    ASDLinearization.Realizes E S.adjoint S.atlas g μ Aref Dref m φ a Xhi Yhi T →
    ∀ x : Xhi, T x = 0 →
    let e := metricFrame g
    ∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → HasCompactSupport χ →
      ∃ W : ASDAdjoint.CovariantTensor E 1,
        (∀ᵐ q ∂μ, ∀ i, W q ![e q i] = mvfderiv (𝓡 4) χ q (e q i) • (φ q • J q 0)) ∧
        Integrable (fun q => ⟪Read 1 q (W q), (x.val 0) q⟫_ℝ) μ ∧
        (∫ q, ⟪Read 1 q (W q), (x.val 0) q⟫_ℝ ∂μ) = 0 := the_selected_kernel_already_supplies_all_compact_axis_tests.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSelectedKernelAlreadySuppliesAllCompactAxisTests
