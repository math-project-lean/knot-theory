import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherPhysicalRowRepresentatives
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationDifferentialRows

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

open private tracePart antisymmetricPart antisymmetricPart_read from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualReferenceGraphHasBothLiteralNormalizedCoreRows

universe u

/-- The input order affects core admission. The differential tensor itself
is the first covariant jet of the same weighted variation at every order. -/
private theorem actualReferenceRows
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let φ := S.weight;
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
      ∀ (k : ℕ) (b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint k),
      let v := ASDLinearization.physicalVariation S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint k φ b
      ∃ (T : ASDAdjoint.CovariantTensor S.bundle 2)
        (r0 : ASDAdjoint.CovariantTensor S.bundle 0) (F : ASDClosedGraph.TwoForm S.bundle),
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T ∧
        (∀ q w, T q w = CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val v 1 q w) ∧
        r0 = (fun q => tracePart (CovariantSobolev.tangentFrame q)
          (CovariantSobolev.metricGram S.metricData.metric q)⁻¹ (T q)) ∧
        F = (fun q => antisymmetricPart (T q)) ∧
        ASDLinearization.ExteriorDerivativeRepresents S.bundle S.adjoint S.metricData.metric
          S.measure S.reference S.nativeAdjoint 0 v F ∧
        ∀ (q : ASDGeometry.Complement S.completion) (s : S.bundle.Fiber q),
          ASDAdjoint.AdjointFiber.toEnd _ (r0 q 0) s =
            ASDLinearization.negativeCodifferentialAction S.bundle S.adjoint S.metricData.metric
              S.reference S.nativeAdjoint 0 v q s := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro φ hφ k b v
  have hv : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel v :=
    actual_original_native_smooth_tensor_scalar_mul S 1 φ b.val.val hφ b.val.property.1
  let T : ASDAdjoint.CovariantTensor S.bundle 2 :=
    AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint v hv 1
  have hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint v hv 1
  have hTval (q : ASDGeometry.Complement S.completion) w :
      T q w = CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val v 1 q w :=
    congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
      S.metricData.metric S.reference.val.val S.nativeAdjoint v hv 1 q) w
  obtain ⟨C, _hC, _hCnorm, hRows⟩ :=
    OriginalASDLinearizationHasItsActualPointwiseNativeRows.the_original_weighted_variation_has_actual_trace_and_exterior_rows_on_its_core S
  obtain ⟨_hAction, r0, F, hTrace, hExteriorValue, hExterior, hDiv⟩ :=
    hRows hφ k 0 b
  have hTrace' (q : ASDGeometry.Complement S.completion) :
      r0 q 0 = ∑ i : Fin 4, ∑ j : Fin 4,
        (CovariantSobolev.metricGram S.metricData.metric q)⁻¹ i j •
          T q ![CovariantSobolev.tangentFrame q i,CovariantSobolev.tangentFrame q j] := by
    simpa only [hTval, Pi.zero_apply, zero_apply,
      map_zero, add_zero] using hTrace q
  have hExterior' (q : ASDGeometry.Complement S.completion)
      (U V : TangentSpace (𝓡 4) q) :
      F q ![U,V] = T q ![U,V] - T q ![V,U] := by
    simpa only [hTval, Pi.zero_apply, zero_apply,
      map_zero, add_zero] using hExteriorValue q U V
  have hr0 : r0 = (fun q => tracePart (CovariantSobolev.tangentFrame q)
      (CovariantSobolev.metricGram S.metricData.metric q)⁻¹ (T q)) := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro w
    have hw : w = 0 := Subsingleton.elim _ _
    rw [hw]
    exact hTrace' q
  have hF : F = fun q => antisymmetricPart (T q) := by
    funext q
    apply ContinuousAlternatingMap.ext
    intro w
    have hw : w = ![w 0,w 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hw, hExterior', antisymmetricPart_read]
  exact ⟨T, r0, F, hT, hTval, hr0, hF, hExterior, hDiv⟩

/-- Move the reciprocal scalar through the actual pointwise linear readout.
The equality remains almost everywhere for the Sobolev coefficient. -/
private theorem normalizedRead
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    ∀ (p l : ℕ)
      (x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p l)
      (T : ASDAdjoint.CovariantTensor S.bundle p),
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p l (fun _ => 1) x
          (fun q => (S.weight q)⁻¹ • T q) →
      ∀ᵐ q ∂S.measure, x.val 0 q = (S.weight q)⁻¹ •
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis (T q) := by
  intro G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : MeasurableSpace P := borel P
  intro p l x T hx
  have hread := same_original_unweighted_physical_realization_has_its_actual_zero_read
    S p l x (fun q => (S.weight q)⁻¹ • T q) hx
  filter_upwards [hread] with q hq
  exact hq.trans (map_smul (CFCMetricReadout.originalTensorReadout
    ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis)
    (S.weight q)⁻¹ (T q))

/-- Both normalized components come from a single core witness and its
literal first differential, with the original scalar trace convention. -/
theorem the_actual_reference_graph_has_both_literal_normalized_core_rows :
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
    ∀ (k : ℕ) (w : ASDLinearization.SourceSpace μ k × ASDLinearization.TargetSpace μ k),
      w ∈ ASDLinearization.CoreGraph E J S.atlas g μ S.reference Dref k φ 0 →
      ∃ b : ASDLinearization.InputCore E J S.atlas g μ S.reference Dref k,
        w.1 = ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 k b ∧
        let v := ASDLinearization.physicalVariation E J S.atlas g μ S.reference Dref k φ b;
        ∃ T : Tensor 2,
          CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T ∧
          (∀ q t, T q t = CovariantSobolev.jetAt ASDAdjoint.AdjointModel g Dref.val v 1 q t) ∧
          ∀ᵐ q ∂μ,
            (WithLp.ofLp w.2).1 0 q = (φ q)⁻¹ • val 0 (-Tr T) q ∧
            (WithLp.ofLp w.2).2 0 q = (φ q)⁻¹ • val 2 (sd T) q := by
  intro K disk ν omega S G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : MeasurableSpace P := borel P
  intro E J g μ Aref Dref φ Tensor val sd Tr hφ hpos k w hw
  obtain ⟨b, u0, u2, hin, hout, hcanonical⟩ :=
    same_original_core_graph_has_its_canonical_normalized_physical_outputs
      S k φ (fun q => (hpos q).ne') 0 w hw
  refine ⟨b, hin, ?_⟩
  intro v
  obtain ⟨T, r0, F, hT, hjet, htrace, halt, hext, hdiv⟩ :=
    actualReferenceRows S hφ k b
  refine ⟨T, hT, hjet, ?_⟩
  have haction : ∀ (q : P) (t : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (r0 q Fin.elim0) t =
        ASDLinearization.negativeCodifferentialAction E J g S.reference Dref 0 v q t := by
    intro q t
    have hempty : (Fin.elim0 : Fin 0 → TangentSpace (𝓡 4) q) = 0 := Subsingleton.elim _ _
    simpa only [hempty] using hdiv q t
  obtain ⟨h0, h2⟩ := hcanonical r0 F hext haction
  have hsign : r0 = -Tr T :=
    htrace.trans (same_physical_trace_is_negative_original_scalar_trace S T)
  rw [hsign] at h0
  rw [halt] at h2
  have hr0 := normalizedRead S 0 (k-1) u0 (-Tr T) h0
  have hr2 := normalizedRead S 2 (k-1) u2 (sd T) h2
  rw [hout]
  filter_upwards [hr0, hr2] with q hq0 hq2
  exact ⟨hq0, hq2⟩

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
    ∀ (k : ℕ) (w : ASDLinearization.SourceSpace μ k × ASDLinearization.TargetSpace μ k),
      w ∈ ASDLinearization.CoreGraph E J S.atlas g μ S.reference Dref k φ 0 →
      ∃ b : ASDLinearization.InputCore E J S.atlas g μ S.reference Dref k,
        w.1 = ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 k b ∧
        let v := ASDLinearization.physicalVariation E J S.atlas g μ S.reference Dref k φ b;
        ∃ T : Tensor 2,
          CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T ∧
          (∀ q t, T q t = CovariantSobolev.jetAt ASDAdjoint.AdjointModel g Dref.val v 1 q t) ∧
          ∀ᵐ q ∂μ,
            (WithLp.ofLp w.2).1 0 q = (φ q)⁻¹ • val 0 (-Tr T) q ∧
            (WithLp.ofLp w.2).2 0 q = (φ q)⁻¹ • val 2 (sd T) q := the_actual_reference_graph_has_both_literal_normalized_core_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualReferenceGraphHasBothLiteralNormalizedCoreRows
