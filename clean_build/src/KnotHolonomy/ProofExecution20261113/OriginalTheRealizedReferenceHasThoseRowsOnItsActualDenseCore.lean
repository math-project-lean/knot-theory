import KnotHolonomy.ProofExecution20261113.OriginalTheActualReferenceGraphHasBothLiteralNormalizedCoreRows

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationHigherWeightCore
open OriginalASDRegularSourcePRO002HigherOriginalBracketRows
open OriginalASDRegularSourcePRO002HigherPhysicalRowRepresentatives
open OriginalASDRegularSourcePRO002RealizationSmoothDifferential
open scoped Topology ContDiff Manifold ENNReal NNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 90000000

open private antisymmetricPart from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

open OriginalTheActualReferenceGraphHasBothLiteralNormalizedCoreRows

namespace KnotHolonomy.ProofExecution20261113.OriginalTheRealizedReferenceHasThoseRowsOnItsActualDenseCore

universe u

/-- The original realization fixes the output of each graph pair. The same
source jet realizes the unscaled core and its physical weighted variation. -/
theorem the_realized_reference_has_those_rows_on_its_actual_dense_core :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    let E := S.bundle;
    let J := S.adjoint;
    let g := S.metricData.metric;
    let μ := S.measure;
    let Aref := S.reference.val.val;
    let Dref := S.nativeAdjoint;
    let φ := S.weight;
    let Tensor := ASDAdjoint.CovariantTensor E;
    let val (p : ℕ) (T : Tensor p) (q : P) : NativeCoordinate p :=
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        g q ASDDomains.coefficientBasis (T q);
    let sd := fun (T : Tensor 2) (q : P) =>
      (ASDClosedGraph.selfDualPart E g (fun z => antisymmetricPart (T z)) q).toContinuousMultilinearMap;
    let Tr := originalScalarMetricTrace E g;
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ → (∀ q, 0 < φ q) →
    let m := S.order;
    let X := fun p k => originalNativeSobolevSubmodule S p k;
    let enc := fun p k (x : X p k) =>
      (⟨x.val, by
        rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k]
        exact x.property⟩ : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k);
    let Phys := fun p k (x : X p k) (a : Tensor p) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k
        (fun _ => 1) (enc p k x) a;
    ∀ (Y : Submodule ℝ (ASDLinearization.TargetSpace μ m))
      (Pm : X 1 m →L[ℝ] Y),
      ASDLinearization.Realizes E J S.atlas g μ S.reference Dref m φ 0 (X 1 m) Y Pm →
      ∀ x : X 1 m,
      (∃ y : Y, (x.val, y.val) ∈
        ASDLinearization.CoreGraph E J S.atlas g μ S.reference Dref m φ 0) →
      ∃ b : ASDLinearization.InputCore E J S.atlas g μ S.reference Dref m,
        x.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 m b ∧
        let v := ASDLinearization.physicalVariation E J S.atlas g μ S.reference Dref m φ b;
        (∀ q : P, v q = φ q • b.val.val q) ∧
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel v ∧
        Phys 1 m x b.val.val ∧
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 m φ (enc 1 m x) v ∧
        ∃ T : Tensor 2,
          CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T ∧
          (∀ q t, T q t = CovariantSobolev.jetAt ASDAdjoint.AdjointModel g Dref.val v 1 q t) ∧
          ∀ᵐ q ∂μ,
            (WithLp.ofLp (Pm x).val).1 0 q = (φ q)⁻¹ • val 0 (-Tr T) q ∧
            (WithLp.ofLp (Pm x).val).2 0 q = (φ q)⁻¹ • val 2 (sd T) q := by
  intro K disk ν omega S G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : MeasurableSpace P := borel P
  intro E J g μ Aref Dref φ Tensor val sd Tr hφ hpos m X enc Phys Y Pm hPm x hx
  obtain ⟨y, hxy⟩ := hx
  have hc : (x.val, y.val) ∈
      ASDLinearization.ClosedGraph E J S.atlas g μ S.reference Dref m φ 0 :=
    subset_closure hxy
  have hrange : Set.range (fun z : X 1 m => (z.val, (Pm z).val)) =
      ASDLinearization.ClosedGraph E J S.atlas g μ S.reference Dref m φ 0 :=
    hPm.2.2.2.2
  rw [← hrange] at hc
  obtain ⟨z, hz⟩ := hc
  have hzx : z = x := Subtype.ext (congrArg Prod.fst hz)
  subst z
  have hy : Pm x = y := Subtype.ext (congrArg Prod.snd hz)
  subst y
  obtain ⟨b, hb, hrows⟩ :=
    the_actual_reference_graph_has_both_literal_normalized_core_rows
      S hφ hpos m (x.val, (Pm x).val) hxy
  refine ⟨b, hb, ?_⟩
  intro v
  have hv : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel v :=
    actual_original_native_smooth_tensor_scalar_mul S 1 φ b.val.val hφ b.val.property.1
  have hbphys : Phys 1 m x b.val.val :=
    same_original_core_has_its_literal_unweighted_physical_realization
      S 1 m b (enc 1 m x) hb
  refine ⟨fun _ => rfl, hv, hbphys, ?_, hrows⟩
  have hread := same_original_unweighted_physical_realization_has_its_actual_zero_read
    S 1 m (enc 1 m x) b.val.val hbphys
  unfold ASDDomains.PhysicalRealization
  filter_upwards [hread] with q hq
  change CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
    ASDDomains.coefficientBasis (fun _ => 1) v q = φ q • (enc 1 m x).val 0 q
  have hval : CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
      ASDDomains.coefficientBasis (fun _ => 1) v q = val 1 v q := by
    apply PiLp.ext
    intro i
    exact one_mul _
  have hmul : val 1 v q = φ q • val 1 b.val.val q :=
    map_smul (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
      g q ASDDomains.coefficientBasis) (φ q) (b.val.val q)
  exact hval.trans (hmul.trans (congrArg (fun c : NativeCoordinate 1 => φ q • c) hq.symm))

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
    letI : MeasurableSpace P := borel P;
    let E := S.bundle;
    let J := S.adjoint;
    let g := S.metricData.metric;
    let μ := S.measure;
    let Aref := S.reference.val.val;
    let Dref := S.nativeAdjoint;
    let φ := S.weight;
    let Tensor := ASDAdjoint.CovariantTensor E;
    let val (p : ℕ) (T : Tensor p) (q : P) : NativeCoordinate p :=
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        g q ASDDomains.coefficientBasis (T q);
    let sd := fun (T : Tensor 2) (q : P) =>
      (ASDClosedGraph.selfDualPart E g (fun z => antisymmetricPart (T z)) q).toContinuousMultilinearMap;
    let Tr := originalScalarMetricTrace E g;
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ → (∀ q, 0 < φ q) →
    let m := S.order;
    let X := fun p k => originalNativeSobolevSubmodule S p k;
    let enc := fun p k (x : X p k) =>
      (⟨x.val, by
        rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k]
        exact x.property⟩ : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k);
    let Phys := fun p k (x : X p k) (a : Tensor p) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k
        (fun _ => 1) (enc p k x) a;
    ∀ (Y : Submodule ℝ (ASDLinearization.TargetSpace μ m))
      (Pm : X 1 m →L[ℝ] Y),
      ASDLinearization.Realizes E J S.atlas g μ S.reference Dref m φ 0 (X 1 m) Y Pm →
      ∀ x : X 1 m,
      (∃ y : Y, (x.val, y.val) ∈
        ASDLinearization.CoreGraph E J S.atlas g μ S.reference Dref m φ 0) →
      ∃ b : ASDLinearization.InputCore E J S.atlas g μ S.reference Dref m,
        x.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 m b ∧
        let v := ASDLinearization.physicalVariation E J S.atlas g μ S.reference Dref m φ b;
        (∀ q : P, v q = φ q • b.val.val q) ∧
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel v ∧
        Phys 1 m x b.val.val ∧
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 m φ (enc 1 m x) v ∧
        ∃ T : Tensor 2,
          CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T ∧
          (∀ q t, T q t = CovariantSobolev.jetAt ASDAdjoint.AdjointModel g Dref.val v 1 q t) ∧
          ∀ᵐ q ∂μ,
            (WithLp.ofLp (Pm x).val).1 0 q = (φ q)⁻¹ • val 0 (-Tr T) q ∧
            (WithLp.ofLp (Pm x).val).2 0 q = (φ q)⁻¹ • val 2 (sd T) q := the_realized_reference_has_those_rows_on_its_actual_dense_core.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheRealizedReferenceHasThoseRowsOnItsActualDenseCore
