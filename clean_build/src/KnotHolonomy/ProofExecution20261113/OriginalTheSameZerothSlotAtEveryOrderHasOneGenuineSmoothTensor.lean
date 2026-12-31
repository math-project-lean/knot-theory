import KnotHolonomy.ProofExecution20261113.OriginalAllHigherNativeJetsHaveTheSameActualPhysicalRepresentative
import KnotHolonomy.ProofExecution20261113.OriginalEveryOrdinaryChartReadsTheSamePhysicalLimitSmoothly
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryHomTensorFoundation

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

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
open OriginalASDRegularSourcePRO002RealizationDifferentialRows (NativeCoordinate)
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead (anchoredHomRead)
open OriginalASDRegularSourcePRO002OrdinaryRankOneTensorReturn
open OriginalAllHigherNativeJetsHaveTheSameActualPhysicalRepresentative
open OriginalEveryOrdinaryChartReadsTheSamePhysicalLimitSmoothly
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameZerothSlotAtEveryOrderHasOneGenuineSmoothTensor

universe u

/-- Pull a smooth centered read back to the base. The radius may depend on the point. -/
private theorem centered_pullback
    {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    [IsManifold (𝓡 4) ∞ P]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : P) (f : Model 4 → F) (s : ℝ) (hs : 0 < s)
    (hf : ContDiffOn ℝ ∞ f (Metric.ball 0 s)) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, F) ∞
      (fun q => f (extChartAt (𝓡 4) a q - extChartAt (𝓡 4) a a)) a := by
  let χ := extChartAt (𝓡 4) a
  let shift : Model 4 → Model 4 := fun z => z - χ a
  have ht : ContDiff ℝ ∞ shift := contDiff_id.sub contDiff_const
  have hc : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 4) ∞ χ a := contMDiffAt_extChartAt
  have h0 : shift (χ a) ∈ Metric.ball (0 : Model 4) s := by
    change χ a - χ a ∈ Metric.ball (0 : Model 4) s
    rw [sub_self]
    exact Metric.mem_ball_self hs
  have hf' := hf.contDiffAt (Metric.isOpen_ball.mem_nhds h0)
  exact hf'.contMDiffAt.comp a ((ht.contDiffAt (x := χ a)).contMDiffAt.comp a hc)

/-- No norm on the actual tangent fiber is needed. The inverse of the
singleton multilinear equivalence is the one used by anchoredHomRead. -/
private theorem smooth_from_exact_reads
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (E : ASDSectors.FramedSU2Bundle disk G)
    (J : ASDAdjoint.Geometry E) :
    let P := ASDGeometry.Complement G
    letI := ASDGeometry.complementCharts G
    letI := ASDGeometry.complementManifold G
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ H : ASDAdjoint.CovariantTensor E 1,
    (∀ a : P, ∃ s : ℝ, 0 < s ∧ ContDiffOn ℝ ∞
      (fun z => anchoredHomRead ASDAdjoint.AdjointModel a H (extChartAt (𝓡 4) a a + z))
      (Metric.ball 0 s)) →
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel H := by
  intro P
  let := ASDGeometry.complementCharts G
  let := ASDGeometry.complementManifold G
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro H hread
  let : ∀ q : P, ContinuousSMul ℝ (ASDAdjoint.Fiber E q) :=
    fun _ => IsBoundedSMul.continuousSMul
  let T : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ASDAdjoint.Fiber E q :=
    fun q => (ContinuousMultilinearMap.ofSubsingleton ℝ
      (TangentSpace (𝓡 4) q) (ASDAdjoint.Fiber E q) (0 : Fin 1)).symm (H q)
  have hsame : tensorOfActualHom G E T = H := by
    funext q
    exact (ContinuousMultilinearMap.ofSubsingleton ℝ
      (TangentSpace (𝓡 4) q) (ASDAdjoint.Fiber E q) (0 : Fin 1)).apply_symm_apply (H q)
  suffices ht : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel
      (tensorOfActualHom G E T) by
    rw [hsame] at ht
    exact ht
  apply actual_smooth_hom_section_is_original_rank_one_smooth_tensor G E J T
  intro a
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  let χ := extChartAt (𝓡 4) a
  let L := fun q : P => ContinuousLinearMap.inCoordinates
    (Model 4) (TangentSpace (𝓡 4)) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)
    a q a q (T q)
  change ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 4 →L[ℝ] ASDAdjoint.AdjointModel) ∞ L a
  obtain ⟨s, hs, hf⟩ := hread a
  let f := fun z => anchoredHomRead ASDAdjoint.AdjointModel a H (χ a + z)
  apply (centered_pullback a f s hs hf).congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 4) a] with q hq
  change L q = L (χ.symm (χ a + (χ q - χ a)))
  rw [add_comm (χ a), sub_add_cancel, χ.left_inv hq]

theorem the_same_zeroth_slot_at_every_order_has_one_genuine_smooth_tensor :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let _M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;

  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let D := S.nativeAdjoint;
  let μ := S.measure;
  let X := OriginalASDRegularSourcePRO002RealizationNativeSubmodules.originalNativeSobolevSubmodule S;
  let Core := fun k => ASDDomains.OrbifoldCore E J S.atlas g μ A D 1 k;
  let _jet := fun k (b : Core k) => ASDDomains.jetMap E J S.atlas g μ A D 1 k b;
  let _row := fun k (b : Core k) (j : ℕ) => CovariantSobolev.weightedJet
    ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val j;
  0 < ν → S.GeometryConditions →
  (∀ a : P, Measurable fun q : P =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a) q) →
  (∀ a : P, Measurable fun q : P =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q) q) →
  ∀ (_q₀ : P) (m : ℕ) (_hm : 4 ≤ m) (x : X 1 m),
    (∀ k : ℕ, m ≤ k → ∃ y : ASDDomains.Sobolev E J S.atlas g μ A D 1 k,
      y.val 0 = x.val 0) →
    let C (T : ASDAdjoint.CovariantTensor E 1) (q : P) : NativeCoordinate 1 :=
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q);
    ∃ H : ASDAdjoint.CovariantTensor E 1,
      (C H =ᵐ[μ] ⇑(x.val 0)) ∧
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel H ∧
      (∀ k : ℕ, ∀ y : ASDDomains.Sobolev E J S.atlas g μ A D 1 k,
        y.val 0 = x.val 0 →
        ASDDomains.PhysicalRealization E J S.atlas g μ A D 1 k (fun _ => 1) y H) ∧
      ∀ k : ℕ, m ≤ k → ∃ y : ASDDomains.Sobolev E J S.atlas g μ A D 1 k,
        ASDDomains.PhysicalRealization E J S.atlas g μ A D 1 k (fun _ => 1) y H := by
  classical
  intro K disk ν omega S G P _M
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : MeasurableSpace P := borel P
  intro E J g A D μ X Core _jet _row hν hGeom hAdj hTan q₀ m hm x htower C
  obtain ⟨H, heq, ⟨B, herr⟩, _, hphys⟩ :=
    all_higher_native_jets_have_the_same_actual_physical_representative
      S hGeom hAdj hTan q₀ m hm x
  have hhigh : ∀ k : ℕ, m ≤ k → ∃ y : ASDDomains.Sobolev E J S.atlas g μ A D 1 k,
      ASDDomains.PhysicalRealization E J S.atlas g μ A D 1 k (fun _ => 1) y H := by
    intro k hk
    obtain ⟨y, hy⟩ := htower k hk
    exact ⟨y, hphys k y hy⟩
  refine ⟨H, heq, ?_, hphys, hhigh⟩
  apply smooth_from_exact_reads G E J H
  exact every_ordinary_chart_reads_the_same_physical_limit_smoothly
    S hGeom hν m hm H hhigh (fun i => (B i).val.val)
      (fun i => (B i).val.property.1) herr

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let _M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;

  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let D := S.nativeAdjoint;
  let μ := S.measure;
  let X := OriginalASDRegularSourcePRO002RealizationNativeSubmodules.originalNativeSobolevSubmodule S;
  let Core := fun k => ASDDomains.OrbifoldCore E J S.atlas g μ A D 1 k;
  let _jet := fun k (b : Core k) => ASDDomains.jetMap E J S.atlas g μ A D 1 k b;
  let _row := fun k (b : Core k) (j : ℕ) => CovariantSobolev.weightedJet
    ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val j;
  0 < ν → S.GeometryConditions →
  (∀ a : P, Measurable fun q : P =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a) q) →
  (∀ a : P, Measurable fun q : P =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q) q) →
  ∀ (_q₀ : P) (m : ℕ) (_hm : 4 ≤ m) (x : X 1 m),
    (∀ k : ℕ, m ≤ k → ∃ y : ASDDomains.Sobolev E J S.atlas g μ A D 1 k,
      y.val 0 = x.val 0) →
    let C (T : ASDAdjoint.CovariantTensor E 1) (q : P) : NativeCoordinate 1 :=
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q);
    ∃ H : ASDAdjoint.CovariantTensor E 1,
      (C H =ᵐ[μ] ⇑(x.val 0)) ∧
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel H ∧
      (∀ k : ℕ, ∀ y : ASDDomains.Sobolev E J S.atlas g μ A D 1 k,
        y.val 0 = x.val 0 →
        ASDDomains.PhysicalRealization E J S.atlas g μ A D 1 k (fun _ => 1) y H) ∧
      ∀ k : ℕ, m ≤ k → ∃ y : ASDDomains.Sobolev E J S.atlas g μ A D 1 k,
        ASDDomains.PhysicalRealization E J S.atlas g μ A D 1 k (fun _ => 1) y H := the_same_zeroth_slot_at_every_order_has_one_genuine_smooth_tensor.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameZerothSlotAtEveryOrderHasOneGenuineSmoothTensor
