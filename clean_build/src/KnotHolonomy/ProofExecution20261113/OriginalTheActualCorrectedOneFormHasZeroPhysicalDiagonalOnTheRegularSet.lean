import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalWeakGradientKillsTheFullCompactTracePairing
import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightDriftAndCartanColumnWithMetricTrace
import KnotHolonomy.ProofExecution20261113.OriginalTwoReducibleEndsHaveTrivialActualLowScalarKernel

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
open OriginalASDLinearizationToNativeFredholm
open OriginalTheSamePhysicalWeakGradientKillsTheFullCompactTracePairing
open private smooth_native_raw_trace from KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightDriftAndCartanColumnWithMetricTrace

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualCorrectedOneFormHasZeroPhysicalDiagonalOnTheRegularSet

universe u

theorem the_actual_corrected_one_form_has_zero_physical_diagonal_on_the_regular_set :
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
    ∀ q : P, h q = 0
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
  let := G.ambientSecondCountable
  let : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace (Model 4) P
  let : SigmaCompactSpace P := inferInstance
  let : BorelSpace P := ⟨rfl⟩
  let : Measure.IsOpenPosMeasure μ :=
    OriginalASDMetricVolumeHasFullSupport.the_same_original_metric_volume_is_positive_on_every_nonempty_open_set
      G g μ hGeom.volume
  let Z : ASDAdjoint.CovariantTensor E 2 :=
    AdjointHigherCovariantJets.smoothJetTensor E S.adjoint g S.reference.val.val D T hT 1
  have hZ : SmoothTensor ad Z :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth E S.adjoint g S.reference.val.val D T hT 1
  let H : ASDAdjoint.CovariantTensor E 0 := originalScalarMetricTrace E g Z
  have hH : SmoothTensor ad H := (smooth_native_raw_trace S hGeom Z hZ).1
  have hvalue (q : P) : H q 0 = h q := by
    change -(∑ i : Fin 4, Z q ![e q i, e q i]) =
      -(∑ i : Fin 4, jetAt ad g D.val T 1 q ![e q i, e q i])
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl
    intro i _
    exact congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value
      E S.adjoint g S.reference.val.val D T hT 1 q) ![e q i, e q i]
  obtain ⟨U, hopen, hp, _, htest⟩ :=
    the_same_physical_weak_gradient_kills_the_full_compact_trace_pairing
      S hGeom j T α hj hT hpar hframe hweak p
  obtain ⟨χ, hχU, hχ, hpos⟩ := hopen.exists_contMDiff_support_eq (𝓡 4) (n := (⊤ : ENat))
  have hne : χ p ≠ 0 := by
    change p ∈ Function.support χ
    rw [hχU]
    exact hp
  let W : ASDAdjoint.CovariantTensor E 0 := fun q => χ q • H q
  have hW : SmoothTensor ad W :=
    original_smooth_scalar_mul_tensor E S.adjoint χ hχ 0 H hH
  have hsub : {q : P | W q 0 ≠ 0} ⊆ U := by
    rw [← hχU]
    intro q hq hz
    apply hq
    change χ q • H q 0 = 0
    rw [hz, zero_smul]
  let v := fun q : P => inner ℝ (h q) (W q 0)
  obtain ⟨hint, hzero⟩ := htest W hW hsub
  change Integrable v μ at hint
  change (∫ q, v q ∂μ) = 0 at hzero
  have heval (q : P) : v q = χ q * ‖h q‖ ^ 2 := by
    change inner ℝ (h q) (χ q • H q 0) = _
    rw [hvalue, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hnonneg : 0 ≤ᵐ[μ] v := by
    filter_upwards with q
    change 0 ≤ v q
    rw [heval]
    exact mul_nonneg (hpos q) (sq_nonneg _)
  have hae : v =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp hzero
  have hc : Continuous v := by
    have hs := original_smooth_scalar_tensor_has_smooth_native_section E S.adjoint H hH
    have hw := original_smooth_scalar_tensor_has_smooth_native_section E S.adjoint W hW
    have hc' := (same_original_unitary_connection_derives_the_actual_adjoint_frobenius_pairing
      S S.reference D (fun q => H q 0) (fun q => W q 0) hs hw).1.continuous
    have he : v = fun q : P => inner ℝ (H q 0) (W q 0) := by
      funext q
      exact congrArg (fun z => inner ℝ z (W q 0)) (hvalue q).symm
    rw [he]
    exact hc'
  have hpzero : v p = 0 := congrFun (Measure.eq_of_ae_eq hae hc continuous_const) p
  rw [heval] at hpzero
  have hsq := (mul_eq_zero.mp hpzero).resolve_left hne
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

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
    ∀ q : P, h q = 0 := the_actual_corrected_one_form_has_zero_physical_diagonal_on_the_regular_set.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualCorrectedOneFormHasZeroPhysicalDiagonalOnTheRegularSet
