import KnotHolonomy.ProofExecution20261113.OriginalCoulombScalarRowAnnihilatesItsSameParallelAxis

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 23000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.GaugeGeometry CovariantSobolev InnerProductSpace
open OriginalASDNativeAdjointConnectionPreservesItsActualInnerProduct
open PhysicalTangentMetric.PhysicalTangent
open private compactGreen from KnotHolonomy.ProofExecution20261113.OriginalCoulombScalarRowAnnihilatesItsSameParallelAxis

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalWeakGradientKillsTheFullCompactTracePairing

universe u

/-- Testing by a scalar tensor gives a scalar function supported where the
test is nonzero. Parallelism is used only on the given full-measure set. -/
private theorem parallelProbe :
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
  let E := S.bundle;
  letI : MeasurableSpace P := borel P;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let D := S.nativeAdjoint;
  let Tan := TangentSpace (𝓡 4) (M := P);
  ∀ (j W : ASDAdjoint.CovariantTensor E 0),
    SmoothTensor ad j → SmoothTensor ad W →
    (∀ᵐ q ∂μ, ∀ v : Tan q, D.val (fun p => j p 0) q v = 0) →
    let s := fun q : P => inner ℝ (j q 0) (W q 0);
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ s ∧
    Function.support s ⊆ {q : P | W q 0 ≠ 0} ∧
    ∀ᵐ q ∂μ, ∀ v : Tan q,
      mvfderiv (𝓡 4) s q v = inner ℝ (j q 0) (D.val (fun p => W p 0) q v)
:= by
  classical
  intro K disk ν omega S G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.ambientT2
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro E
  let : MeasurableSpace P := borel P
  intro μ ad D Tan j W hj hW hpar s
  have hj' := original_smooth_scalar_tensor_has_smooth_native_section E S.adjoint j hj
  have hW' := original_smooth_scalar_tensor_has_smooth_native_section E S.adjoint W hW
  obtain ⟨hsm, hder⟩ :=
    same_original_unitary_connection_derives_the_actual_adjoint_frobenius_pairing
      S S.reference D (fun p => j p 0) (fun p => W p 0) hj' hW'
  refine ⟨hsm, ?_, ?_⟩
  · intro q hq hz
    apply hq
    change inner ℝ (j q 0) (W q 0) = 0
    rw [hz, inner_zero_right]
  · filter_upwards [hpar] with q hq
    intro v
    change mvfderiv (𝓡 4) (fun y => inner ℝ (j y 0) (W y 0)) q v = _
    rw [hder, hq v, inner_zero_left, zero_add]

/-- The full signed diagonal pairs against the scalar derivative of the
probe, with the same metric frame and the same physical measure. -/
private theorem diagonalPairing :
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
  let E := S.bundle;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let D := S.nativeAdjoint;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let e := fun (q : P) (i : Fin 4) => metricFrame g q i;
  S.GeometryConditions →
  ∀ (j : ASDAdjoint.CovariantTensor E 0) (T : ASDAdjoint.CovariantTensor E 1)
    (α : ∀ q : P, Tan q →L[ℝ] ℝ),
    SmoothTensor ad j → SmoothTensor ad T →
    (∀ᵐ q ∂μ, ∀ v : Tan q, D.val (fun p => j p 0) q v = 0) →
    (∀ᵐ q ∂μ, ∀ i : Fin 4, T q ![e q i] = α q (e q i) • j q 0) →
    let h := fun q : P =>
      -(∑ i : Fin 4, CovariantSobolev.jetAt ad g D.val T 1 q ![e q i, e q i]);
    ∀ W : ASDAdjoint.CovariantTensor E 0, SmoothTensor ad W →
      IsCompact (closure {q : P | W q 0 ≠ 0}) →
      let s := fun q : P => inner ℝ (j q 0) (W q 0);
      let v := fun q : P => inner ℝ (h q) (W q 0);
      let t := fun q : P => ∑ i : Fin 4, α q (e q i) * mvfderiv (𝓡 4) s q (e q i);
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ s ∧
      Function.support s ⊆ {q : P | W q 0 ≠ 0} ∧
      Integrable v μ ∧ (∫ q, v q ∂μ) = ∫ q, t q ∂μ
:= by
  classical
  intro K disk ν omega S G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.ambientT2
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro E
  let : MeasurableSpace P := borel P
  intro g μ ad D Tan e hGeom j T α hj hT hpar hframe h W hW hK s v t
  obtain ⟨hsm, hsupp, hder⟩ := parallelProbe S j W hj hW hpar
  let X := fun q : P => (T q).toContinuousLinearMap 0 0
  have hX (q : P) (w : Tan q) : X q w = T q ![w] := by
    change T q (Function.update 0 (0 : Fin 1) w) = _
    apply congrArg (T q)
    funext i
    fin_cases i
    simp
  let energy := fun q : P => ∑ i : Fin 4, inner ℝ (X q (e q i))
    (D.val (fun p => W p 0) q (e q i))
  have hmatch : energy =ᵐ[μ] t := by
    filter_upwards [hframe, hder] with q hq hd
    apply Finset.sum_congr rfl
    intro i _
    change inner ℝ (X q (e q i)) (D.val (fun p => W p 0) q (e q i)) =
      α q (e q i) * mvfderiv (𝓡 4) (fun y => inner ℝ (j y 0) (W y 0)) q (e q i)
    rw [hX, hq, real_inner_smul_left, hd]
  obtain ⟨hv, _, he⟩ := compactGreen S hGeom S.reference D T W hT hW hK
  change (∫ q, v q ∂μ) = ∫ q, energy q ∂μ at he
  exact ⟨hsm, hsupp, hv, he.trans (integral_congr_ae hmatch)⟩

theorem the_same_physical_weak_gradient_kills_the_full_compact_trace_pairing :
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
  let E := S.bundle;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let D := S.nativeAdjoint;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let e := fun (q : P) (i : Fin 4) => metricFrame g q i;
  S.GeometryConditions →
  ∀ (j : ASDAdjoint.CovariantTensor E 0) (T : ASDAdjoint.CovariantTensor E 1)
    (α : ∀ q : P, Tan q →L[ℝ] ℝ),
    SmoothTensor ad j → SmoothTensor ad T →
    (∀ᵐ q ∂μ, ∀ v : Tan q, D.val (fun p => j p 0) q v = 0) →
    (∀ᵐ q ∂μ, ∀ i : Fin 4, T q ![e q i] = α q (e q i) • j q 0) →
    (∀ p : P, ∃ U : Set P, IsOpen U ∧ p ∈ U ∧ IsCompact (closure U) ∧
      ∀ s : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ s → Function.support s ⊆ U →
        let t := fun q : P => ∑ i : Fin 4, α q (e q i) * mvfderiv (𝓡 4) s q (e q i);
        Integrable t μ ∧ (∫ q, t q ∂μ) = 0) →
    let h := fun q : P =>
      -(∑ i : Fin 4, CovariantSobolev.jetAt ad g D.val T 1 q ![e q i, e q i]);
    ∀ p : P, ∃ U : Set P, IsOpen U ∧ p ∈ U ∧ IsCompact (closure U) ∧
      ∀ W : ASDAdjoint.CovariantTensor E 0, SmoothTensor ad W →
        {q : P | W q 0 ≠ 0} ⊆ U →
        let v := fun q : P => inner ℝ (h q) (W q 0);
        Integrable v μ ∧ (∫ q, v q ∂μ) = 0
:= by
  classical
  intro K disk ν omega S G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.ambientT2
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro E
  let : MeasurableSpace P := borel P
  intro g μ ad D Tan e hGeom j T α hj hT hpar hframe hweak h p
  obtain ⟨U, hopen, hp, hK, htest⟩ := hweak p
  refine ⟨U, hopen, hp, hK, ?_⟩
  intro W hW hsub v
  have hcompact : IsCompact (closure {q : P | W q 0 ≠ 0}) :=
    IsCompact.of_isClosed_subset hK isClosed_closure (closure_mono hsub)
  obtain ⟨hsm, hsupp, hv, he⟩ :=
    diagonalPairing S hGeom j T α hj hT hpar hframe W hW hcompact
  have hz := (htest _ hsm (hsupp.trans hsub)).2
  exact ⟨hv, he.trans hz⟩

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
  let E := S.bundle;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let D := S.nativeAdjoint;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let e := fun (q : P) (i : Fin 4) => metricFrame g q i;
  S.GeometryConditions →
  ∀ (j : ASDAdjoint.CovariantTensor E 0) (T : ASDAdjoint.CovariantTensor E 1)
    (α : ∀ q : P, Tan q →L[ℝ] ℝ),
    SmoothTensor ad j → SmoothTensor ad T →
    (∀ᵐ q ∂μ, ∀ v : Tan q, D.val (fun p => j p 0) q v = 0) →
    (∀ᵐ q ∂μ, ∀ i : Fin 4, T q ![e q i] = α q (e q i) • j q 0) →
    (∀ p : P, ∃ U : Set P, IsOpen U ∧ p ∈ U ∧ IsCompact (closure U) ∧
      ∀ s : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ s → Function.support s ⊆ U →
        let t := fun q : P => ∑ i : Fin 4, α q (e q i) * mvfderiv (𝓡 4) s q (e q i);
        Integrable t μ ∧ (∫ q, t q ∂μ) = 0) →
    let h := fun q : P =>
      -(∑ i : Fin 4, CovariantSobolev.jetAt ad g D.val T 1 q ![e q i, e q i]);
    ∀ p : P, ∃ U : Set P, IsOpen U ∧ p ∈ U ∧ IsCompact (closure U) ∧
      ∀ W : ASDAdjoint.CovariantTensor E 0, SmoothTensor ad W →
        {q : P | W q 0 ≠ 0} ⊆ U →
        let v := fun q : P => inner ℝ (h q) (W q 0);
        Integrable v μ ∧ (∫ q, v q ∂μ) = 0 := the_same_physical_weak_gradient_kills_the_full_compact_trace_pairing.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalWeakGradientKillsTheFullCompactTracePairing
