import KnotHolonomy.ProofExecution20261113.OriginalOneUniformLimitFixesThePhysicalValueAtEveryRegularPoint

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 30000000

open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open private pointTensorOfReadout readout_pointTensor from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration

namespace KnotHolonomy.ProofExecution20261113.OriginalAllHigherNativeJetsHaveTheSameActualPhysicalRepresentative

universe u

theorem all_higher_native_jets_have_the_same_actual_physical_representative :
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
  S.GeometryConditions →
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
    let C (T : ASDAdjoint.CovariantTensor E 1) (q : P) : NativeCoordinate 1 :=
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q);
    let ε := fun i : ℕ => 1 / ((i : ℝ) + 1);
    ∃ H : ASDAdjoint.CovariantTensor E 1,
      (C H =ᵐ[μ] ⇑(x.val 0)) ∧
      (∃ B : ℕ → Core m, ∀ i q, ‖C (B i).val.val q - C H q‖ ≤ ε i) ∧
      (∀ T : ASDAdjoint.CovariantTensor E 1,
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
        Continuous (fun q => ‖C T q - C H q‖)) ∧
      ∀ k : ℕ, ∀ y : ASDDomains.Sobolev E J S.atlas g μ A D 1 k,
        y.val 0 = x.val 0 →
        ASDDomains.PhysicalRealization E J S.atlas g μ A D 1 k (fun _ => 1) y H := by
  classical
  intro K disk ν omega S G P _M
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro E J g A D μ X Core _jet _row hGeom hAdj hTan q₀ m hm x C ε
  obtain ⟨B, h, hid, herr, _, hcont⟩ :=
    OriginalOneUniformLimitFixesThePhysicalValueAtEveryRegularPoint.one_uniform_limit_fixes_the_physical_value_at_every_regular_point
      S hGeom hAdj hTan q₀ m hm x
  let H : ASDAdjoint.CovariantTensor E 1 :=
    fun q => pointTensorOfReadout E J g q 1 (h q)
  have hread : C H = h := by
    funext q
    exact readout_pointTensor E J g q 1 (h q)
  have hclass : C H =ᵐ[μ] ⇑(x.val 0) := by
    rw [hread]
    exact hid
  refine ⟨H, hclass, ⟨B, ?_⟩, ?_, ?_⟩
  · rw [hread]
    exact herr
  · rw [hread]
    exact hcont
  · intro k y hy
    change (fun q => CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
      g ASDDomains.coefficientBasis (fun _ => 1) H q) =ᵐ[μ]
        (fun q => (1 : ℝ) • y.val 0 q)
    rw [hy]
    filter_upwards [hclass] with q hq
    change CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
      g ASDDomains.coefficientBasis (fun _ => 1) H q = (1 : ℝ) • x.val 0 q
    rw [one_smul, ← hq]
    change CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
      g ASDDomains.coefficientBasis (fun _ => 1) H q =
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1)
          ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (H q)
    apply PiLp.ext
    intro idx
    simp [CovariantWeakSobolev.weightedTensor, CFCMetricReadout.originalTensorReadout]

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
  S.GeometryConditions →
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
    let C (T : ASDAdjoint.CovariantTensor E 1) (q : P) : NativeCoordinate 1 :=
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q);
    let ε := fun i : ℕ => 1 / ((i : ℝ) + 1);
    ∃ H : ASDAdjoint.CovariantTensor E 1,
      (C H =ᵐ[μ] ⇑(x.val 0)) ∧
      (∃ B : ℕ → Core m, ∀ i q, ‖C (B i).val.val q - C H q‖ ≤ ε i) ∧
      (∀ T : ASDAdjoint.CovariantTensor E 1,
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
        Continuous (fun q => ‖C T q - C H q‖)) ∧
      ∀ k : ℕ, ∀ y : ASDDomains.Sobolev E J S.atlas g μ A D 1 k,
        y.val 0 = x.val 0 →
        ASDDomains.PhysicalRealization E J S.atlas g μ A D 1 k (fun _ => 1) y H := all_higher_native_jets_have_the_same_actual_physical_representative.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAllHigherNativeJetsHaveTheSameActualPhysicalRepresentative
