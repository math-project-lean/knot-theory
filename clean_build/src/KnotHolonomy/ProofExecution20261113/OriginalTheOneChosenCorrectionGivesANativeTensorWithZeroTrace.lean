import KnotHolonomy.ProofExecution20261113.OriginalOneChartSmoothScalarCorrectionGivesItsActualSmoothAdjointTensor
import KnotHolonomy.ProofExecution20261113.OriginalTheActualCorrectedOneFormHasZeroPhysicalDiagonalOnTheRegularSet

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
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency.types false
open PhysicalTangentMetric.PhysicalTangent OriginalASDLinearizationToNativeFredholm
open OriginalOneChartSmoothScalarCorrectionGivesItsActualSmoothAdjointTensor OriginalTheActualCorrectedOneFormHasZeroPhysicalDiagonalOnTheRegularSet

namespace KnotHolonomy.ProofExecution20261113.OriginalTheOneChosenCorrectionGivesANativeTensorWithZeroTrace

universe u

theorem the_one_chosen_correction_gives_a_native_tensor_with_zero_trace :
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
  ∀ (j : ASDAdjoint.CovariantTensor E 0) (α : ∀ q : P, Tan q →L[ℝ] ℝ),
    SmoothTensor ad j →
    let c := fun p : P => extChartAt (𝓡 4) p;
    let L : ∀ (p : P) (w : Model 4), Model 4 →L[ℝ] Tan ((c p).symm w) :=
      fun p w => mfderivWithin (𝓡 4) (𝓡 4) (c p).symm (c p).target w;
    (∀ p : P, ContDiffOn ℝ ∞ (fun w =>
      (α ((c p).symm w)).comp (L p w)) (c p).target) →
    (∀ᵐ q ∂μ, ∀ v : Tan q, D.val (fun p => j p 0) q v = 0) →
    (∀ p : P, ∃ U : Set P, IsOpen U ∧ p ∈ U ∧ IsCompact (closure U) ∧
      ∀ s : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ s → Function.support s ⊆ U →
        let t := fun q : P => ∑ i : Fin 4, α q (e q i) * mvfderiv (𝓡 4) s q (e q i);
        Integrable t μ ∧ (∫ q, t q ∂μ) = 0) →
    ∃ T : ASDAdjoint.CovariantTensor E 1, SmoothTensor ad T ∧
      (∀ q : P, ∀ v : Fin 1 → Tan q, T q v = α q (v 0) • j q 0) ∧
      (∀ q : P, -(∑ i : Fin 4, CovariantSobolev.jetAt ad g D.val T 1 q ![e q i, e q i]) = 0)
:= by
  classical
  intro K disk ν omega S G P
  let := G.ambientCharts
  let := G.ambientManifold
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
  intro g μ ad D Tan e hGeom j α hj c L hα hpar hweak
  obtain ⟨T, hT, hval⟩ :=
    one_chart_smooth_scalar_correction_gives_its_actual_smooth_adjoint_tensor S j α hj hα
  refine ⟨T, hT, hval, ?_⟩
  have hframe : ∀ᵐ q ∂μ, ∀ i : Fin 4, T q ![e q i] = α q (e q i) • j q 0 := by
    apply Filter.Eventually.of_forall
    intro q i
    exact hval q ![e q i]
  exact the_actual_corrected_one_form_has_zero_physical_diagonal_on_the_regular_set
    S hGeom j T α hj hT hpar hframe hweak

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
  ∀ (j : ASDAdjoint.CovariantTensor E 0) (α : ∀ q : P, Tan q →L[ℝ] ℝ),
    SmoothTensor ad j →
    let c := fun p : P => extChartAt (𝓡 4) p;
    let L : ∀ (p : P) (w : Model 4), Model 4 →L[ℝ] Tan ((c p).symm w) :=
      fun p w => mfderivWithin (𝓡 4) (𝓡 4) (c p).symm (c p).target w;
    (∀ p : P, ContDiffOn ℝ ∞ (fun w =>
      (α ((c p).symm w)).comp (L p w)) (c p).target) →
    (∀ᵐ q ∂μ, ∀ v : Tan q, D.val (fun p => j p 0) q v = 0) →
    (∀ p : P, ∃ U : Set P, IsOpen U ∧ p ∈ U ∧ IsCompact (closure U) ∧
      ∀ s : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ s → Function.support s ⊆ U →
        let t := fun q : P => ∑ i : Fin 4, α q (e q i) * mvfderiv (𝓡 4) s q (e q i);
        Integrable t μ ∧ (∫ q, t q ∂μ) = 0) →
    ∃ T : ASDAdjoint.CovariantTensor E 1, SmoothTensor ad T ∧
      (∀ q : P, ∀ v : Fin 1 → Tan q, T q v = α q (v 0) • j q 0) ∧
      (∀ q : P, -(∑ i : Fin 4, CovariantSobolev.jetAt ad g D.val T 1 q ![e q i, e q i]) = 0) := the_one_chosen_correction_gives_a_native_tensor_with_zero_trace.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheOneChosenCorrectionGivesANativeTensorWithZeroTrace
