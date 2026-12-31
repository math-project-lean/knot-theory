import KnotHolonomy.ProofExecution20261113.OriginalCompactSmoothOneFormsActCompactlyOnTheActualScalarGauge
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactSmoothCoefficientsAreDenseInTheirActualNativeSpace
import KnotHolonomy.ProofExecution20261113.OriginalASDUnweightedEndpointBracketKeepsItsActualHighestBackgroundJet

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 82000
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 130000000
set_option linter.style.haveILetI false

open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalCompactSmoothOneFormsActCompactlyOnTheActualScalarGauge
open OriginalASDCompactSmoothCoefficientsAreDenseInTheirActualNativeSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalAllNativeOneFormsActCompactlyOnTheHigherGaugeSlot

universe u

theorem all_native_one_forms_act_compactly_on_the_higher_gauge_slot :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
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
  let m := S.order;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let X := OriginalASDRegularSourcePRO002RealizationNativeSubmodules.originalNativeSobolevSubmodule S;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ A D p k :=
    ⟨x.val, (Set.ext_iff.mp
      (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k) x.val).mp x.property⟩;
  let Phys := fun (p k : ℕ) (x : X p k) (a : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ A D p k (fun _ => 1) (enc p k x) a;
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
  ∃ (B : X 1 m →L[ℝ] X 0 (m+1) →L[ℝ] X 1 m)
      (block : Tensor 1 → Tensor 0 → Tensor 1),
    (∀ (a : Tensor 1) (b : Tensor 0) (q : P) (e : Fin 1 → Tan q) (f : Fin 0 → Tan q),
      block a b q (Fin.append e f) =
        OriginalASDDataToCoulombQuotient.originalAdjointCommutator (E.Fiber q) (a q e) (b q f)) ∧
    (∀ x : X 1 m, IsCompactOperator (B x : X 0 (m+1) → X 1 m)) ∧
    ∀ (x : X 1 m) (y : X 0 (m+1)) (a : Tensor 1) (b : Tensor 0),
      Phys 1 m x a → Phys 0 (m+1) y b → Phys 1 m (B x y) (block a b) := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro E J g A D μ m Tensor Tan X enc Phys hGeom hAdj hTan
  have hP : Nonempty P := by
    obtain ⟨p⟩ := KnotHolonomy.Family.KnotComplement.complement_nonempty
      (ASDGeometry.endKnot (K := K) false)
    let z : UnitS3 × Completion.PositiveTime := ⟨p.val, ⟨2, by change (0 : ℝ) < 2; norm_num⟩⟩
    refine ⟨⟨Completion.innerOpenEnd disk z, ?_⟩⟩
    change Completion.innerOpenEnd disk z ∉ Set.range (Completion.surfaceMap disk)
    intro hz
    change z ∈ Completion.innerOpenEnd disk ⁻¹' Set.range (Completion.surfaceMap disk) at hz
    rw [G.innerOpenEnd_surface_preimage] at hz
    exact p.property hz
  have hNative (p k : ℕ) :
      (X p k : Set (ASDDomains.JetSpace μ p k)) =
        ASDDomains.SobolevJetSet E J S.atlas g μ A D p k :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k
  have hm : 4 ≤ m := hGeom.order_admissible
  obtain ⟨B, block, hBlock, hCore, hPhysical⟩ :=
    OriginalASDUnweightedEndpointBracketKeepsItsActualHighestBackgroundJet.the_same_original_unweighted_endpoint_bracket_has_its_core_and_physical_values
      S hGeom (Classical.choice hP) X hNative 1 0 m (m+1) m le_rfl (Nat.lt_succ_self m) (by omega)
  refine ⟨B, block, hBlock, ?_, hPhysical⟩
  intro d
  have hClosed : IsClosed (X 1 m : Set (ASDDomains.JetSpace μ 1 m)) := by
    change IsClosed ((originalNativeSobolevSubmodule S 1 m :
      Submodule ℝ (ASDDomains.JetSpace μ 1 m)) : Set (ASDDomains.JetSpace μ 1 m))
    rw [originalNativeSobolevSubmodule_has_exactly_the_original_carrier]
    exact isClosed_closure
  let _ : CompleteSpace (X 1 m) := hClosed.completeSpace_coe
  have hDense := the_same_original_compact_smooth_coefficients_are_dense_in_their_actual_native_space S hGeom hAdj hTan m
  obtain ⟨x, hx, ht⟩ := (mem_closure_iff_seq_limit (a := d)).mp (hDense d)
  have hLimit : Tendsto (fun n : ℕ => B (x n)) atTop (𝓝 (B d)) :=
    (B.continuous.tendsto d).comp ht
  refine isCompactOperator_of_tendsto hLimit (Eventually.of_forall fun n => ?_)
  obtain ⟨a, Q, C, ha, hQ, hC, hRows⟩ := hx n
  exact compact_smooth_one_forms_act_compactly_on_the_actual_scalar_gauge S hGeom B block hBlock hCore a (x n) ha Q hQ C hC hRows

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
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
  let m := S.order;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let X := OriginalASDRegularSourcePRO002RealizationNativeSubmodules.originalNativeSobolevSubmodule S;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ A D p k :=
    ⟨x.val, (Set.ext_iff.mp
      (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k) x.val).mp x.property⟩;
  let Phys := fun (p k : ℕ) (x : X p k) (a : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ A D p k (fun _ => 1) (enc p k x) a;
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
  ∃ (B : X 1 m →L[ℝ] X 0 (m+1) →L[ℝ] X 1 m)
      (block : Tensor 1 → Tensor 0 → Tensor 1),
    (∀ (a : Tensor 1) (b : Tensor 0) (q : P) (e : Fin 1 → Tan q) (f : Fin 0 → Tan q),
      block a b q (Fin.append e f) =
        OriginalASDDataToCoulombQuotient.originalAdjointCommutator (E.Fiber q) (a q e) (b q f)) ∧
    (∀ x : X 1 m, IsCompactOperator (B x : X 0 (m+1) → X 1 m)) ∧
    ∀ (x : X 1 m) (y : X 0 (m+1)) (a : Tensor 1) (b : Tensor 0),
      Phys 1 m x a → Phys 0 (m+1) y b → Phys 1 m (B x y) (block a b) := all_native_one_forms_act_compactly_on_the_higher_gauge_slot.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAllNativeOneFormsActCompactlyOnTheHigherGaugeSlot
