import KnotHolonomy.ProofExecution20261113.OriginalTheFirstJetCommutatorProvidesTheExactCompactAxisTest

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDMeasuredPRO002JetMeasurabilityAndDensity
open KnotHolonomy.Dots.Development.GaugeGeometry CovariantSobolev
open PhysicalTangentMetric.PhysicalTangent
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix InnerProductSpace
open OriginalTheFirstJetCommutatorProvidesTheExactCompactAxisTest

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryCompactScalarTestHasItsTwoActualHilbertRepresentatives

universe u

theorem every_compact_scalar_test_has_its_two_actual_hilbert_representatives :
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
    let J := S.adjoint
    let g := S.metricData.metric
    let m := S.order
    let Dref := S.nativeAdjoint
    let ad := ASDAdjoint.AdjointModel
    let b := ASDDomains.coefficientBasis
    let Read := fun (p : ℕ) (q : P) =>
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := p) ad g q b
    ∀ (j : ASDAdjoint.CovariantTensor E 0)
      (c₀ : ASDLinearization.ScalarCore E J S.atlas g μ S.reference Dref m),
      c₀.val.val = (fun q : P => S.weight q • j q) →
    ∀ (χ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → HasCompactSupport χ →
    ∃ (W : ASDAdjoint.CovariantTensor E 1)
      (u₁ : Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 1 0) 2 μ)
      (u₀ : Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 0) 2 μ),
      (∀ (q : P) (v : TangentSpace (𝓡 4) q),
        W q ![v] = mvfderiv (𝓡 4) χ q v • (S.weight q • j q 0)) ∧
      (∀ᵐ q ∂μ, u₁ q = Read 1 q (W q) ∧
        u₀ q = χ q • Read 0 q (S.weight q • j q)) ∧
      ∀ (x : ASDLinearization.SourceSpace μ m) (z : ASDLinearization.TargetSpace μ m),
        let f := fun q : P =>
          ⟪χ q • Read 0 q (S.weight q • j q), ((WithLp.ofLp z).1 0) q⟫_ℝ +
          ⟪Read 1 q (W q), (x 0) q⟫_ℝ
        Integrable f μ ∧ (∫ q, f q ∂μ) =
          ⟪u₀, (WithLp.ofLp z).1 0⟫_ℝ + ⟪u₁, x 0⟫_ℝ := by
  classical
  intro K disk ν omega S hGeom hFrame G P μ E J g m Dref ad b Read j c₀ hc₀ χ hχ hc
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
  obtain ⟨W, hW, h₁, h₀⟩ :=
    the_first_jet_commutator_provides_the_exact_compact_axis_test S hGeom hFrame c₀ χ hχ hc
  let a₁ := fun q : P => Read 1 q (W q)
  let a₀ := fun q : P => χ q • Read 0 q (S.weight q • j q)
  have ha₁ : MemLp a₁ 2 μ := h₁
  have ha₀ : MemLp a₀ 2 μ := by
    rw [hc₀] at h₀
    exact h₀
  let u₁ := ha₁.toLp a₁
  let u₀ := ha₀.toLp a₀
  have hu : ∀ᵐ q ∂μ, u₁ q = a₁ q ∧ u₀ q = a₀ q := by
    filter_upwards [ha₁.coeFn_toLp, ha₀.coeFn_toLp] with q hq₁ hq₀
    exact ⟨hq₁, hq₀⟩
  refine ⟨W, u₁, u₀, ?_, hu, ?_⟩
  · intro q v
    exact (hW q v).trans (congrArg
      (fun B : ASDAdjoint.CovariantTensor E 0 => mvfderiv (𝓡 4) χ q v • B q 0) hc₀)
  intro x z f
  let y₀ := (WithLp.ofLp z).1 0
  let y₁ := x 0
  have h₀' := L2.integrable_inner (𝕜 := ℝ) u₀ y₀
  have h₁' := L2.integrable_inner (𝕜 := ℝ) u₁ y₁
  have he : (fun q : P => ⟪u₀ q, y₀ q⟫_ℝ + ⟪u₁ q, y₁ q⟫_ℝ) =ᵐ[μ] f := by
    filter_upwards [hu] with q hq
    obtain ⟨hq₁, hq₀⟩ := hq
    change ⟪u₀ q, y₀ q⟫_ℝ + ⟪u₁ q, y₁ q⟫_ℝ =
      ⟪a₀ q, y₀ q⟫_ℝ + ⟪a₁ q, y₁ q⟫_ℝ
    rw [hq₀, hq₁]
  constructor
  · exact (h₀'.add h₁').congr he
  · exact (integral_congr_ae he.symm).trans ((integral_add h₀' h₁').trans
      (congrArg₂ (· + ·) (L2.inner_def (𝕜 := ℝ) u₀ y₀).symm
        (L2.inner_def (𝕜 := ℝ) u₁ y₁).symm))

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
    let J := S.adjoint
    let g := S.metricData.metric
    let m := S.order
    let Dref := S.nativeAdjoint
    let ad := ASDAdjoint.AdjointModel
    let b := ASDDomains.coefficientBasis
    let Read := fun (p : ℕ) (q : P) =>
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := p) ad g q b
    ∀ (j : ASDAdjoint.CovariantTensor E 0)
      (c₀ : ASDLinearization.ScalarCore E J S.atlas g μ S.reference Dref m),
      c₀.val.val = (fun q : P => S.weight q • j q) →
    ∀ (χ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → HasCompactSupport χ →
    ∃ (W : ASDAdjoint.CovariantTensor E 1)
      (u₁ : Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 1 0) 2 μ)
      (u₀ : Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 0) 2 μ),
      (∀ (q : P) (v : TangentSpace (𝓡 4) q),
        W q ![v] = mvfderiv (𝓡 4) χ q v • (S.weight q • j q 0)) ∧
      (∀ᵐ q ∂μ, u₁ q = Read 1 q (W q) ∧
        u₀ q = χ q • Read 0 q (S.weight q • j q)) ∧
      ∀ (x : ASDLinearization.SourceSpace μ m) (z : ASDLinearization.TargetSpace μ m),
        let f := fun q : P =>
          ⟪χ q • Read 0 q (S.weight q • j q), ((WithLp.ofLp z).1 0) q⟫_ℝ +
          ⟪Read 1 q (W q), (x 0) q⟫_ℝ
        Integrable f μ ∧ (∫ q, f q ∂μ) =
          ⟪u₀, (WithLp.ofLp z).1 0⟫_ℝ + ⟪u₁, x 0⟫_ℝ := every_compact_scalar_test_has_its_two_actual_hilbert_representatives.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryCompactScalarTestHasItsTwoActualHilbertRepresentatives
