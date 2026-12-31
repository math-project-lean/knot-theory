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
open OriginalASDNativeAdjointConnectionPreservesItsActualInnerProduct
open PhysicalTangentMetric.PhysicalTangent
open OriginalASDLinearizationToNativeFredholm
namespace KnotHolonomy.ProofExecution20261113.OriginalTheVerySameSmoothAxisIsParallelAndOfConstantLengthEverywhere

universe u

-- Compare in a product chart. This only uses separation of the base and model fiber.
private theorem section_eq_of_ae
    {B F : Type*} {V : B → Type*} [TopologicalSpace B] [TopologicalSpace F]
    [T2Space B] [T2Space F] [∀ q, TopologicalSpace (V q)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
    [MeasurableSpace B] {μ : Measure B} [Measure.IsOpenPosMeasure μ]
    (s t : ∀ q, V q)
    (hs : Continuous (fun q => (⟨q, s q⟩ : TotalSpace F V)))
    (ht : Continuous (fun q => (⟨q, t q⟩ : TotalSpace F V)))
    (hae : ∀ᵐ q ∂μ, s q = t q) (p : B) : s p = t p := by
  let c := FiberBundle.trivializationAt F V p
  have hp : p ∈ c.baseSet := FiberBundle.mem_baseSet_trivializationAt F V p
  let a := fun q => (⟨q, s q⟩ : TotalSpace F V)
  let b := fun q => (⟨q, t q⟩ : TotalSpace F V)
  have ha : MapsTo a c.baseSet c.source := fun _ h => c.mem_source.mpr h
  have hb : MapsTo b c.baseSet c.source := fun _ h => c.mem_source.mpr h
  have hca : ContinuousOn (c ∘ a) c.baseSet :=
    c.toOpenPartialHomeomorph.continuousOn.comp hs.continuousOn ha
  have hcb : ContinuousOn (c ∘ b) c.baseSet :=
    c.toOpenPartialHomeomorph.continuousOn.comp ht.continuousOn hb
  have he : (c ∘ a) =ᵐ[μ] (c ∘ b) := by
    filter_upwards [hae] with q hq
    exact congrArg (fun z : V q => c (⟨q, z⟩ : TotalSpace F V)) hq
  have heq := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae he) c.open_baseSet hca hcb
  have hab : a p = b p :=
    c.toOpenPartialHomeomorph.injOn (ha hp) (hb hp) (heq hp)
  exact TotalSpace.mk_injective p hab

theorem the_very_same_smooth_axis_is_parallel_and_of_constant_length_everywhere :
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
  let _e := fun (q : P) (i : Fin 4) => metricFrame g q i;
  S.GeometryConditions →
  ∀ (j : ASDAdjoint.CovariantTensor E 0) (d : ℝ),
    SmoothTensor ad j →
    (∀ᵐ q ∂μ, ∀ v : Tan q, D.val (fun p => j p 0) q v = 0) →
    (∀ᵐ q ∂μ, ‖j q 0‖ = d) →
    (∀ q : P, ∀ v : Tan q, D.val (fun p => j p 0) q v = 0) ∧
    ∀ q : P, ‖j q 0‖ = d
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
  intro g μ ad D Tan _e hGeom j d hj hpar hlen
  let := G.ambientSecondCountable
  let : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace (Model 4) P
  let : SigmaCompactSpace P := inferInstance
  let : BorelSpace P := ⟨rfl⟩
  let : Measure.IsOpenPosMeasure μ :=
    OriginalASDMetricVolumeHasFullSupport.the_same_original_metric_volume_is_positive_on_every_nonempty_open_set
      G g μ hGeom.volume
  let σ : ASDAdjoint.Section E := fun q => j q 0
  have hs : ASDAdjoint.SmoothSection E S.adjoint σ :=
    original_smooth_scalar_tensor_has_smooth_native_section E S.adjoint j hj
  constructor
  · let V := fun q : P => Tan q →L[ℝ] ASDAdjoint.Fiber E q
    let F := Model 4 →L[ℝ] ad
    have hσ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ad)) ∞
        (fun q => (⟨q, σ q⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) := hs
    have hD := D.property.1.contMDiff.contMDiff (σ := σ) (by simpa using hσ.contMDiffOn)
    have hcont : Continuous (fun q => (⟨q, D.val σ q⟩ : TotalSpace F V)) :=
      continuousOn_univ.mp hD.continuousOn
    have hzero : Continuous (fun q => (⟨q, (0 : V q)⟩ : TotalSpace F V)) :=
      Bundle.Trivialization.continuous_zeroSection ℝ
    have hae : ∀ᵐ q ∂μ, D.val σ q = (0 : V q) := by
      filter_upwards [hpar] with q hq
      exact ContinuousLinearMap.ext hq
    intro q v
    have he := section_eq_of_ae (F := F) (V := V) (D.val σ) (fun q => 0)
      hcont hzero hae q
    exact DFunLike.congr_fun he v
  · have hc := (same_original_unitary_connection_derives_the_actual_adjoint_frobenius_pairing
      S S.reference D σ σ hs hs).1.continuous
    have hnorm : Continuous (fun q => ‖j q 0‖) := by
      have he : (fun q => ‖j q 0‖) = fun q => Real.sqrt (inner ℝ (σ q) (σ q)) := by
        funext q
        rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
      rw [he]
      exact hc.sqrt
    have hae : (fun q => ‖j q 0‖) =ᵐ[μ] (fun _ => d) := hlen
    exact congrFun (Measure.eq_of_ae_eq hae hnorm continuous_const)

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
  let _e := fun (q : P) (i : Fin 4) => metricFrame g q i;
  S.GeometryConditions →
  ∀ (j : ASDAdjoint.CovariantTensor E 0) (d : ℝ),
    SmoothTensor ad j →
    (∀ᵐ q ∂μ, ∀ v : Tan q, D.val (fun p => j p 0) q v = 0) →
    (∀ᵐ q ∂μ, ‖j q 0‖ = d) →
    (∀ q : P, ∀ v : Tan q, D.val (fun p => j p 0) q v = 0) ∧
    ∀ q : P, ‖j q 0‖ = d := the_very_same_smooth_axis_is_parallel_and_of_constant_length_everywhere.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheVerySameSmoothAxisIsParallelAndOfConstantLengthEverywhere
