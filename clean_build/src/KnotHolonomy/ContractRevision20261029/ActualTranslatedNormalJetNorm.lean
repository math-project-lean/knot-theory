import KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalIteratedJets

/-!
One compact baseline metric supplies a pointwise bound for all actual
translated normal tensors and all their original covariant jets. The
constant is chosen before every outward shift, tensor and derivative
order. No coordinate norm bound or uniform family is an input.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalJetNorm
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndPhysicalInverse
open NativeOrbifoldBaseDifferential NativeTranslatedCoverGradient NativeCovariantCalculus
open NativeRiemannianParameterGram NativeNormalCoverMetricRegularity NativeNormalCoverMetricGram
open NativeMetricCoordinates NativeOriginalOrbifoldJetPropagation
open ActualTranslatedNormalReference ActualTranslatedNormalTensorJet
open ActualTranslatedNormalConnectionJets ActualTranslatedNormalIteratedJets

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

theorem actualTranslatedNormalFiberMap_norm
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (A : Fiber S.bundle (nativeTranslatedCoverBase S side anchor c hc q₀ s z.val)) :
    ‖actualTranslatedNormalFiberMap S side anchor c hc q₀ s z.val A‖ = ‖A‖ := by
  change ‖actualNormalEndGauge S side s z.val (actualPhysicalEndHilbertFrame S side _ _ A)‖ = _
  rw [actualNormalEndGauge_apply S side s z hend]
  simp only [LinearIsometryEquiv.norm_map]

/-- The literal tangent used in every slot has exactly the fixed full
normal metric, not a separately chosen translated coordinate metric. -/
theorem actualTranslatedNormal_parameter_metric (hS : S.GeometryConditions)
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)
    (v w : Model 4) :
    S.metricData.metric.tensor (nativeTranslatedCoverBase S side anchor c hc q₀ s z.val)
      (actualParameterTangent S.completion (nativeTranslatedCoverBase S side anchor c hc q₀ s) z.val v)
      (actualParameterTangent S.completion (nativeTranslatedCoverBase S side anchor c hc q₀ s) z.val w) =
      actualCoverMetricTensor nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z.val v w := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let F := nativeTranslatedCoverBase S side anchor c hc q₀ s
  let L := actualParameterTangent S.completion F z.val
  have hg := nativeTranslatedCoverBase_gram_eq S hS side anchor c hc q₀ s z hend ht
  have hij (i j : Fin 4) :
      S.metricData.metric.tensor (F z.val) (L (EuclideanSpace.basisFun (Fin 4) ℝ i))
        (L (EuclideanSpace.basisFun (Fin 4) ℝ j)) =
      actualCoverMetricTensor nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s)
        z.val (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j) :=
    congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j) hg
  change S.metricData.metric.tensor (F z.val) (L v) (L w) = _
  rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.sum_repr v,
    ← (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.sum_repr w]
  simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    OrthonormalBasis.coe_toBasis,hij]

/-- A single baseline compact set fixes the tangent norm constant before
the end, shift, totalization, point and all directions are chosen. -/
theorem actualTranslatedNormal_compact_tangent_bound (hS : S.GeometryConditions)
    (s : Completion.Surface d) (Q : Set (Model 4)) (hQ : IsCompact Q) :
    ∃ B : ℝ, 0 < B ∧ ∀ (side : Bool) (anchor : endSource (G := S.completion) side)
      (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
      (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart),
      z.val ∈ Q →
      (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side →
      1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val →
      ∀ v : Model 4,
      Real.sqrt (S.metricData.metric.tensor (nativeTranslatedCoverBase S side anchor c hc q₀ s z.val)
        (actualParameterTangent S.completion (nativeTranslatedCoverBase S side anchor c hc q₀ s) z.val v)
        (actualParameterTangent S.completion (nativeTranslatedCoverBase S side anchor c hc q₀ s) z.val v)) ≤
        B * ‖v‖ := by
  obtain ⟨M,hM,hbound⟩ := actualCoverMetricTensor_compact_opNorm_bound nu
    (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) (hS.metric.2.1.2.1 s) Q hQ
  refine ⟨Real.sqrt M,Real.sqrt_pos.2 hM,?_⟩
  intro side anchor c hc q₀ z hz hend ht v
  rw [actualTranslatedNormal_parameter_metric S hS side anchor c hc q₀ s z hend ht]
  have hmet : actualCoverMetricTensor nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) z.val v v ≤ M * ‖v‖ ^ 2 := by
    calc
      _ ≤ ‖actualCoverMetricTensor nu (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s) z.val v v‖ := le_abs_self _
      _ ≤ ‖actualCoverMetricTensor nu (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s) z.val‖ * ‖v‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm₂ _ _ _
      _ ≤ M * ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hbound z.val hz) (norm_nonneg v)) (norm_nonneg v)
      _ = _ := by ring
  calc
    _ ≤ Real.sqrt (M * ‖v‖ ^ 2) := Real.sqrt_le_sqrt hmet
    _ = _ := by rw [Real.sqrt_mul hM.le,Real.sqrt_sq (norm_nonneg v)]

/-- The same compact metric bounds every genuine translated normal
tensor by the original unweighted physical tensor coefficient norm.
The bound applies to rough pointwise tensors too; no smoothness is used. -/
theorem actualTranslatedNormalTensor_compact_norm_bound (hS : S.GeometryConditions)
    (s : Completion.Surface d) (Q : Set (Model 4)) (hQ : IsCompact Q) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ B : ℝ, 0 < B ∧ ∀ (p : ℕ) (side : Bool) (anchor : endSource (G := S.completion) side)
      (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
      (T : CovariantTensor S.bundle p)
      (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart),
      z.val ∈ Q →
      (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side →
      1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val →
      ‖actualTranslatedNormalTensor S side anchor c hc q₀ s T z.val‖ ≤
        B ^ p * ‖CovariantWeakSobolev.weightedTensor AdjointModel S.metricData.metric
          ASDDomains.coefficientBasis (fun _ => 1) T
          (nativeTranslatedCoverBase S side anchor c hc q₀ s z.val)‖ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨A,hA,htangent⟩ := actualTranslatedNormal_compact_tangent_bound S hS s Q hQ
  refine ⟨4*A,mul_pos (by norm_num) hA,?_⟩
  intro p side anchor c hc q₀ T z hz hend ht
  let F := nativeTranslatedCoverBase S side anchor c hc q₀ s
  let L := actualParameterTangent S.completion F z.val
  let N := ‖CovariantWeakSobolev.weightedTensor AdjointModel S.metricData.metric
    ASDDomains.coefficientBasis (fun _ => 1) T (F z.val)‖
  apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (pow_nonneg (by positivity) _) (norm_nonneg _))
  intro v
  have he : ‖actualTranslatedNormalTensor S side anchor c hc q₀ s T z.val v‖ =
      ‖T (F z.val) (fun j => L (v j))‖ :=
    actualTranslatedNormalFiberMap_norm S side anchor c hc q₀ s z hend _
  rw [he]
  have hv := actualTensor_evaluation_norm_le AdjointModel S.metricData.metric
    ASDDomains.coefficientBasis T (F z.val) (fun j => L (v j))
  have hp : (∏ j : Fin p, Real.sqrt (S.metricData.metric.tensor (F z.val) (L (v j)) (L (v j)))) ≤
      ∏ j : Fin p, A * ‖v j‖ :=
    Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _)
      (fun j _ => htangent side anchor c hc q₀ z hz hend ht (v j))
  calc
    _ ≤ (∑ _index : Fin p → Fin 4,
        ∏ j : Fin p, Real.sqrt (S.metricData.metric.tensor (F z.val) (L (v j)) (L (v j)))) * N := hv
    _ ≤ (∑ _index : Fin p → Fin 4, ∏ j : Fin p, A * ‖v j‖) * N :=
      mul_le_mul_of_nonneg_right (Finset.sum_le_sum (fun _ _ => hp)) (norm_nonneg _)
    _ = ((4*A) ^ p * N) * ∏ j : Fin p, ‖v j‖ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
        nsmul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,Nat.cast_pow,Nat.cast_ofNat,mul_pow]
      ring

/-- The actual reference-normal jets are bounded by the literal original
weightedJet with weight one. One baseline constant works for every
derivative order, with its explicit rank power. -/
theorem actualTranslatedNormalTensor_compact_jet_norm_bound (hS : S.GeometryConditions)
    (s : Completion.Surface d) (Q : Set (Model 4)) (hQ : IsCompact Q) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ B : ℝ, 0 < B ∧ ∀ (p : ℕ) (side : Bool) (anchor : endSource (G := S.completion) side)
      (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
      (T : CovariantTensor S.bundle p) (hT : SmoothTensor AdjointModel T) (j : ℕ)
      (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart),
      z.val ∈ Q →
      (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side →
      1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val →
      ‖actualReferenceCoverTensorJet S hS s
        (actualTranslatedNormalTensor S side anchor c hc q₀ s T) j z.val‖ ≤
        B ^ tensorRank p j * ‖weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) T j
          (nativeTranslatedCoverBase S side anchor c hc q₀ s z.val)‖ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨B,hB,hbound⟩ := actualTranslatedNormalTensor_compact_norm_bound S hS s Q hQ
  refine ⟨B,hB,?_⟩
  intro p side anchor c hc q₀ T hT j z hz hend ht
  rw [(actualTranslatedNormalTensor_jet_germ S hS side anchor c hc q₀ s T z hend ht hT j).eq_of_nhds]
  have h := hbound (tensorRank p j) side anchor c hc q₀
    (nativeSmoothTensorJet AdjointModel ASDDomains.coefficientBasis S.metricData.metric
      S.nativeAdjoint.val S.nativeAdjoint.property.1 T hT j).val z hz hend ht
  simpa only [nativeSmoothTensorJet_weighted_eq] using h

#print axioms actualTranslatedNormal_compact_tangent_bound
#print axioms actualTranslatedNormalTensor_compact_norm_bound
#print axioms actualTranslatedNormalTensor_compact_jet_norm_bound

end KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalJetNorm
end
