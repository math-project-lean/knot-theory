import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002CompactSmoothNativeReturn
import KnotHolonomy.ProofExecution20261113.OriginalCoulombScalarRowAnnihilatesItsSameParallelAxis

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheFirstJetCommutatorProvidesTheExactCompactAxisTest

universe u

/-- With no old slots, the connection on tensors only differentiates
the section obtained by evaluation at the unique empty input. -/
private theorem scalarFirstValue :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle 0)
      (hT : SmoothTensor ASDAdjoint.AdjointModel T)
      (q : P) (v : TangentSpace (𝓡 4) q),
      AdjointFirstCovariantTensor.firstTensor S.bundle S.adjoint S.metricData.metric
        S.nativeAdjoint.val T hT q ![v] =
        S.nativeAdjoint.val (fun p => T p 0) q v := by
  intro K disk ν omega S G P T hT q v
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let X : Fin (0 + 1) → CovariantSobolev.VectorField (n := 4) (M := P) :=
    fun _ => FiberBundle.extend (Model 4) v
  have hX (i : Fin (0 + 1)) :
      MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun y => (⟨y, X i y⟩ : TangentBundle (𝓡 4) P)) q :=
    FiberBundle.mdifferentiableAt_extend ..
  have hv (i : Fin (0 + 1)) : X i q = v := FiberBundle.extend_apply_self ..
  have hv' : (fun i => X i q) = ![v] := by
    funext i
    have hi : i = 0 := by omega
    rw [hi]
    exact hv 0
  have hStep := AdjointFirstCovariantTensor.covariantStep_eq_firstTensor
    S.bundle S.adjoint S.metricData.metric S.nativeAdjoint.val T hT q X hX
  rw [hv'] at hStep
  rw [← hStep]
  simp only [CovariantSobolev.covariantStep, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
  have he : (fun y => T y (fun j : Fin 0 => X j.succ y)) = (fun y => T y 0) := by
    funext y
    exact congrArg (T y) (Subsingleton.elim _ _)
  rw [he, hv 0]

theorem the_first_jet_commutator_provides_the_exact_compact_axis_test :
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
    ∀ (c₀ : ASDLinearization.ScalarCore E J S.atlas g μ S.reference Dref m)
      (χ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → HasCompactSupport χ →
    ∃ W : ASDAdjoint.CovariantTensor E 1,
      (∀ (q : P) (v : TangentSpace (𝓡 4) q),
        W q ![v] = mvfderiv (𝓡 4) χ q v • c₀.val.val q 0) ∧
      MemLp (fun q => Read 1 q (W q)) 2 μ ∧
      MemLp (fun q => χ q • Read 0 q (c₀.val.val q)) 2 μ := by
  classical
  intro K disk ν omega S hGeom hFrame G P μ E J g m Dref ad b Read c₀ χ hχ hc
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
  let _ : BorelSpace P := ⟨rfl⟩
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let T : ASDAdjoint.CovariantTensor E 0 := c₀.val.val
  let U : ASDAdjoint.CovariantTensor E 0 := fun q => χ q • T q
  have hT : SmoothTensor ad T := c₀.val.property.1
  have hU : SmoothTensor ad U :=
    original_smooth_scalar_mul_tensor E J χ hχ 0 T hT
  let F := fun (B : ASDAdjoint.CovariantTensor E 0) (hB : SmoothTensor ad B) =>
    AdjointFirstCovariantTensor.firstTensor E J g Dref.val B hB
  let W : ASDAdjoint.CovariantTensor E 1 :=
    fun q => F U hU q - χ q • F T hT q
  have hW (q : P) (v : TangentSpace (𝓡 4) q) :
      W q ![v] = mvfderiv (𝓡 4) χ q v • T q 0 := by
    have hs := original_smooth_scalar_tensor_has_smooth_native_section E J T hT
    have hD : Dref.val (fun p => U p 0) q =
        χ q • Dref.val (fun p => T p 0) q + (mvfderiv (𝓡 4) χ q).smulRight (T q 0) :=
      Dref.val.isCovariantDerivativeOnUniv.leibniz (σ := fun p => T p 0) (g := χ)
        ((hs q).mdifferentiableAt (by simp)) (hχ.mdifferentiableAt (by simp))
    change F U hU q ![v] - χ q • F T hT q ![v] = _
    have hu : F U hU q ![v] = Dref.val (fun p => U p 0) q v :=
      scalarFirstValue S U hU q v
    have ht : F T hT q ![v] = Dref.val (fun p => T p 0) q v :=
      scalarFirstValue S T hT q v
    rw [hu, ht, hD]
    change χ q • Dref.val (fun p => T p 0) q v + mvfderiv (𝓡 4) χ q v • T q 0 -
      χ q • Dref.val (fun p => T p 0) q v = _
    exact add_sub_cancel_left _ _
  refine ⟨W, hW, ?_⟩
  let jet := fun (B : ASDAdjoint.CovariantTensor E 0) (k : ℕ) =>
    CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) B k
  have hcompact (k : ℕ) : MemLp (jet U k) 2 μ := by
    refine actual_source_frames_admit_the_same_compact_smooth_jets
      S hFrame hGeom 0 k U hU (tsupport χ) hc ?_
    intro q hq
    change χ q • T q = 0
    rw [image_eq_zero_of_notMem_tsupport hq]
    apply ContinuousMultilinearMap.ext
    intro w
    change (0 : ℝ) • T q w = 0
    exact zero_smul ℝ (T q w)
  have hzero (q : P) : jet U 0 q = χ q • Read 0 q (T q) := by
    rw [← map_smul]
    change jet U 0 q = Read 0 q (U q)
    apply WithLp.ofLp_injective 2
    funext i
    change (1 : ℝ) * CovariantSobolev.metricFiberCoefficient ad b q
      (CovariantSobolev.jetAt ad g Dref.val U 0 q
        (fun l => CovariantSobolev.metricFrame g q (i.1 l))) i.2 =
      CovariantSobolev.metricFiberCoefficient ad b q
        (U q (fun l => CovariantSobolev.metricFrame g q (i.1 l))) i.2
    rw [one_mul]
    apply congrArg (fun x : ASDAdjoint.Fiber E q =>
      CovariantSobolev.metricFiberCoefficient ad b q x i.2)
    change U q _ = U q _
    exact congrArg (U q) (Subsingleton.elim _ _)
  have hfirst (B : ASDAdjoint.CovariantTensor E 0) (hB : SmoothTensor ad B) (q : P) :
      jet B 1 q = Read 1 q (F B hB q) := by
    apply WithLp.ofLp_injective 2
    funext i
    let v := fun l : Fin 1 => CovariantSobolev.metricFrame g q (i.1 l)
    have he : F B hB q v = CovariantSobolev.jetAt ad g Dref.val B 1 q v :=
      congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g Dref.val B hB q) v
    change (1 : ℝ) * CovariantSobolev.metricFiberCoefficient ad b q
      (CovariantSobolev.jetAt ad g Dref.val B 1 q v) i.2 =
      CovariantSobolev.metricFiberCoefficient ad b q (F B hB q v) i.2
    rw [one_mul, he]
  have hm : 4 ≤ m := hGeom.order_admissible
  have hjet : MemLp (jet T 1) 2 μ :=
    c₀.val.property.2 (⟨1, by omega⟩ : Fin (m - 1 + 1))
  have hcut : MemLp (fun q => χ q • jet T 1 q) 2 μ :=
    MemLp.smul (hχ.continuous.memLp_top_of_hasCompactSupport hc μ) hjet
  constructor
  · refine MemLp.ae_eq (Eventually.of_forall fun q => ?_) ((hcompact 1).sub hcut)
    change jet U 1 q - χ q • jet T 1 q = Read 1 q (F U hU q - χ q • F T hT q)
    rw [map_sub, map_smul, hfirst U hU q, hfirst T hT q]
  · exact MemLp.ae_eq (Eventually.of_forall hzero) (hcompact 0)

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
    ∀ (c₀ : ASDLinearization.ScalarCore E J S.atlas g μ S.reference Dref m)
      (χ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → HasCompactSupport χ →
    ∃ W : ASDAdjoint.CovariantTensor E 1,
      (∀ (q : P) (v : TangentSpace (𝓡 4) q),
        W q ![v] = mvfderiv (𝓡 4) χ q v • c₀.val.val q 0) ∧
      MemLp (fun q => Read 1 q (W q)) 2 μ ∧
      MemLp (fun q => χ q • Read 0 q (c₀.val.val q)) 2 μ := the_first_jet_commutator_provides_the_exact_compact_axis_test.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheFirstJetCommutatorProvidesTheExactCompactAxisTest
