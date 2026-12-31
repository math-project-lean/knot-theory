import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeProjectionRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherClosedFibers

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherPhysicalRowRepresentatives
universe u

/-- The original exterior-action definition determines the literal physical
alternating tensor almost everywhere, without a frame assumption. -/
theorem same_original_exterior_action_has_one_physical_representative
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
    ∀ (a v : ASDAdjoint.CovariantTensor S.bundle 1)
      (F F' : ASDClosedGraph.TwoForm S.bundle),
      ASDLinearization.ExteriorDerivativeRepresents S.bundle S.adjoint S.metricData.metric
        S.measure S.reference S.nativeAdjoint a v F →
      ASDLinearization.ExteriorDerivativeRepresents S.bundle S.adjoint S.metricData.metric
        S.measure S.reference S.nativeAdjoint a v F' →
      (∀ᵐ q ∂S.measure, F q = F' q) := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro a v F F' hF hF'
  filter_upwards [hF,hF'] with q hq hq'
  apply ContinuousAlternatingMap.ext
  intro w
  have hw : w = ![w 0,w 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hw]
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro t
  change ASDAdjoint.AdjointFiber.toEnd _ (F q ![w 0,w 1]) t =
    ASDAdjoint.AdjointFiber.toEnd _ (F' q ![w 0,w 1]) t
  exact (hq (w 0) (w 1) t).trans (hq' (w 0) (w 1) t).symm

/-- The original negative-codifferential action similarly fixes its rank-zero
physical tensor almost everywhere. -/
theorem same_original_codifferential_action_has_one_physical_representative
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
    ∀ (a v : ASDAdjoint.CovariantTensor S.bundle 1)
      (T T' : ASDAdjoint.CovariantTensor S.bundle 0),
      (∀ᵐ q ∂S.measure, ∀ t : S.bundle.Fiber q,
        ASDAdjoint.AdjointFiber.toEnd _ (T q Fin.elim0) t =
          ASDLinearization.negativeCodifferentialAction S.bundle S.adjoint S.metricData.metric
            S.reference S.nativeAdjoint a v q t) →
      (∀ᵐ q ∂S.measure, ∀ t : S.bundle.Fiber q,
        ASDAdjoint.AdjointFiber.toEnd _ (T' q Fin.elim0) t =
          ASDLinearization.negativeCodifferentialAction S.bundle S.adjoint S.metricData.metric
            S.reference S.nativeAdjoint a v q t) →
      (∀ᵐ q ∂S.measure, T q = T' q) := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro a v T T' hT hT'
  filter_upwards [hT,hT'] with q hq hq'
  apply ContinuousMultilinearMap.ext
  intro w
  have hw : w = Fin.elim0 := Subsingleton.elim _ _
  rw [hw]
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro t
  exact (hq t).trans (hq' t).symm

/-- A physical representative may be replaced only by an almost-everywhere
identical physical tensor; the original Sobolev element is unchanged. -/
theorem same_original_physical_realization_respects_its_ae_tensor_equality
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
    ∀ (p k : ℕ) (φ : P → ℝ)
      (x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k)
      (T T' : ASDAdjoint.CovariantTensor S.bundle p),
      (∀ᵐ q ∂S.measure, T q = T' q) →
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k φ x T →
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k φ x T' := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro p k φ x T T' hTT' hPhys
  unfold ASDDomains.PhysicalRealization at hPhys ⊢
  filter_upwards [hTT',hPhys] with q hq hp
  simpa only [CovariantWeakSobolev.weightedTensor,hq] using hp

/-- The same positive original weight converts the exact physical output to
its unweighted native representative without changing the completed vector. -/
theorem same_original_physical_realization_has_its_literal_weight_normalization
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
    ∀ (p k : ℕ) (φ : P → ℝ) (hφ : ∀ q, φ q ≠ 0)
      (x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k)
      (T : ASDAdjoint.CovariantTensor S.bundle p),
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k φ x T →
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k (fun _ => 1) x
          (fun q => (φ q)⁻¹ • T q) := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro p k φ hφ x T hPhys
  unfold ASDDomains.PhysicalRealization at hPhys ⊢
  filter_upwards [hPhys] with q hq
  have hLinear :
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1) (fun q => (φ q)⁻¹ • T q) q =
      (φ q)⁻¹ • CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1) T q := by
    have hRead (U : ASDAdjoint.CovariantTensor S.bundle p) :
        CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
          ASDDomains.coefficientBasis (fun _ => 1) U q =
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric q
          ASDDomains.coefficientBasis (U q) := by
      simp [CovariantWeakSobolev.weightedTensor,CFCMetricReadout.originalTensorReadout]
    rw [hRead,hRead]
    exact map_smul (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
      S.metricData.metric q ASDDomains.coefficientBasis) (φ q)⁻¹ (T q)
  rw [hLinear,hq,smul_smul,inv_mul_cancel₀ (hφ q)]



/-- Every original physical graph pair keeps the same core and the same two
completed output vectors when its action-defined representatives are replaced
by the canonical physical rows supplied by the actual local calculation. -/
theorem same_original_core_graph_has_its_canonical_normalized_physical_outputs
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
    let E := S.bundle
    let J := S.adjoint
    let g := S.metricData.metric
    let μ := S.measure
    let Aref := S.reference.val.val
    let Dref := S.nativeAdjoint
    ∀ (k : ℕ) (φ : P → ℝ) (hφ : ∀ q, φ q ≠ 0)
      (a : ASDAdjoint.CovariantTensor E 1)
      (w : ASDLinearization.SourceSpace μ k × ASDLinearization.TargetSpace μ k),
      w ∈ ASDLinearization.CoreGraph E J S.atlas g μ S.reference Dref k φ a →
      ∃ (b : ASDLinearization.InputCore E J S.atlas g μ S.reference Dref k)
        (u0 : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 (k-1))
        (u2 : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 2 (k-1)),
        w.1 = ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 k b ∧
        w.2 = WithLp.toLp 2 (u0.val,u2.val) ∧
        ∀ (r0 : ASDAdjoint.CovariantTensor E 0) (F : ASDClosedGraph.TwoForm E),
          let v := ASDLinearization.physicalVariation E J S.atlas g μ S.reference Dref k φ b
          ASDLinearization.ExteriorDerivativeRepresents E J g μ S.reference Dref a v F →
          (∀ q : P, ∀ t : E.Fiber q,
            ASDAdjoint.AdjointFiber.toEnd _ (r0 q Fin.elim0) t =
              ASDLinearization.negativeCodifferentialAction E J g S.reference Dref a v q t) →
          ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 0 (k-1)
            (fun _ => 1) u0 (fun q => (φ q)⁻¹ • r0 q) ∧
          ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 2 (k-1)
            (fun _ => 1) u2
              (fun q => (φ q)⁻¹ • (ASDClosedGraph.selfDualPart E g F q).toContinuousMultilinearMap) := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro E J g μ Aref Dref k φ hφ a w hw
  obtain ⟨b,u0,u2,t0,t2,R,hIn,hOut,_hY,hP0,hP2,hExterior,hDiv,hSD⟩ := hw
  refine ⟨b,u0,u2,hIn,hOut,?_⟩
  intro r0 F v hF hR0
  have hRF : ∀ᵐ q ∂μ, R q = F q :=
    same_original_exterior_action_has_one_physical_representative S a v R F hExterior hF
  have hT0 : ∀ᵐ q ∂μ, t0 q = r0 q :=
    same_original_codifferential_action_has_one_physical_representative S a v t0 r0
      hDiv (Eventually.of_forall hR0)
  have hT2 : ∀ᵐ q ∂μ, t2 q = (ASDClosedGraph.selfDualPart E g F q).toContinuousMultilinearMap := by
    filter_upwards [hSD,hRF] with q hq hRFq
    simpa only [ASDClosedGraph.selfDualPart,hRFq] using hq
  constructor
  · apply same_original_physical_realization_has_its_literal_weight_normalization S 0 (k-1) φ hφ
    exact same_original_physical_realization_respects_its_ae_tensor_equality S 0 (k-1) φ
      u0 t0 r0 hT0 hP0
  · apply same_original_physical_realization_has_its_literal_weight_normalization S 2 (k-1) φ hφ
    exact same_original_physical_realization_respects_its_ae_tensor_equality S 2 (k-1) φ
      u2 t2 (fun q => (ASDClosedGraph.selfDualPart E g F q).toContinuousMultilinearMap) hT2 hP2

/-- Six unchanged local L2 reads retain a four-direction first-order row under
limits. Coefficients need only be continuous linear maps at each point. -/
theorem same_four_direction_row_is_closed_in_its_six_L2_reads
    {P X Y F H : Type*} [MeasurableSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (μ : Measure P) (J : X →L[ℝ] Lp F 2 μ)
    (D : Fin 4 → X →L[ℝ] Lp F 2 μ) (R : Y →L[ℝ] Lp H 2 μ)
    (A : Fin 4 → P → F →L[ℝ] H) (B : P → F →L[ℝ] H) :
    IsClosed {w : X × Y | ∀ᵐ q ∂μ,
      R w.2 q = (∑ i : Fin 4, A i q (D i w.1 q)) + B q (J w.1 q)} := by
  classical
  refine IsSeqClosed.isClosed ?_
  intro z w hz hw
  have h0 := ((J.continuous.comp continuous_fst).tendsto w).comp hw
  have h1 := (((D 0).continuous.comp continuous_fst).tendsto w).comp hw
  have h2 := (((D 1).continuous.comp continuous_fst).tendsto w).comp hw
  have h3 := (((D 2).continuous.comp continuous_fst).tendsto w).comp hw
  have h4 := (((D 3).continuous.comp continuous_fst).tendsto w).comp hw
  have h5 := ((R.continuous.comp continuous_snd).tendsto w).comp hw
  obtain ⟨n0,hn0,h0ae⟩ := (tendstoInMeasure_of_tendsto_Lp h0).exists_seq_tendsto_ae
  obtain ⟨n1,hn1,h1ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (h1.comp hn0.tendsto_atTop)).exists_seq_tendsto_ae
  have hn01 := hn0.tendsto_atTop.comp hn1.tendsto_atTop
  obtain ⟨n2,hn2,h2ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (h2.comp hn01)).exists_seq_tendsto_ae
  have hn012 := hn01.comp hn2.tendsto_atTop
  obtain ⟨n3,hn3,h3ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (h3.comp hn012)).exists_seq_tendsto_ae
  have hn0123 := hn012.comp hn3.tendsto_atTop
  obtain ⟨n4,hn4,h4ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (h4.comp hn0123)).exists_seq_tendsto_ae
  have hn01234 := hn0123.comp hn4.tendsto_atTop
  obtain ⟨n5,hn5,h5ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (h5.comp hn01234)).exists_seq_tendsto_ae
  filter_upwards [h0ae,h1ae,h2ae,h3ae,h4ae,h5ae,ae_all_iff.2 hz]
    with q hq0 hq1 hq2 hq3 hq4 hq5 hall
  let N := fun n => n0 (n1 (n2 (n3 (n4 (n5 n)))))
  have hZero : Tendsto (fun n => J (z (N n)).1 q) atTop (𝓝 (J w.1 q)) :=
    hq0.comp (hn1.tendsto_atTop.comp (hn2.tendsto_atTop.comp
      (hn3.tendsto_atTop.comp (hn4.tendsto_atTop.comp hn5.tendsto_atTop))))
  have hDeriv (i : Fin 4) : Tendsto (fun n => D i (z (N n)).1 q) atTop (𝓝 (D i w.1 q)) := by
    fin_cases i
    · exact hq1.comp (hn2.tendsto_atTop.comp
        (hn3.tendsto_atTop.comp (hn4.tendsto_atTop.comp hn5.tendsto_atTop)))
    · exact hq2.comp (hn3.tendsto_atTop.comp (hn4.tendsto_atTop.comp hn5.tendsto_atTop))
    · exact hq3.comp (hn4.tendsto_atTop.comp hn5.tendsto_atTop)
    · exact hq4.comp hn5.tendsto_atTop
  let f : (F × (Fin 4 → F)) → H := fun u => (∑ i : Fin 4, A i q (u.2 i)) + B q u.1
  have hf : Continuous f := by fun_prop
  have hInputs := hZero.prodMk_nhds (tendsto_pi_nhds.mpr hDeriv)
  have hRight := hf.continuousAt.tendsto.comp hInputs
  apply tendsto_nhds_unique hq5
  exact hRight.congr' (Eventually.of_forall fun n => (hall (N n)).symm)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherPhysicalRowRepresentatives
