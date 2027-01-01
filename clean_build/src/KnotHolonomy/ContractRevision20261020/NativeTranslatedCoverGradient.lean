import KnotHolonomy.ContractRevision20261020.NativeEndParameterMetricTranslation
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverScalarGradient
import KnotHolonomy.ContractRevision20261020.NativeTensorKato

/-! The actual normal cover followed by actual physical time translation.
Its off-axis Gram is the SAME smooth full-cover metric for every shift.
Consequently all scalar gradients, and the regularized intrinsic norm of
every genuine tensor, have one compact derivative bound before the shift
and the tensor are chosen. No smooth extension of a translated tensor
through the normal axis is needed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261020.NativeTranslatedCoverGradient
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndPhysicalInverse
open NativeEndParameterMetricTranslation NativeOrbifoldBaseDifferential
open NativeRiemannianParameterGram NativeNormalCoverMetricGram NativeReferenceCoverEnergy
open NativeCovariantCalculus

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

def nativeTranslatedCoverBase (side : Bool)
    (anchor : endSource (G := S.completion) side) (c : ℝ) (hc : 0 ≤ c)
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d) :
    Model 4 → ASDGeometry.Complement S.completion :=
  nativePhysicalEndTranslation S.completion side anchor c hc ∘
    coverBaseExtension S.bundle (S.atlas.charts s) q₀

theorem nativeTranslatedCoverBase_apply (side : Bool)
    (anchor : endSource (G := S.completion) side) (c : ℝ) (hc : 0 ≤ c)
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    nativeTranslatedCoverBase S side anchor c hc q₀ s z.val =
      nativePhysicalEndTranslation S.completion side anchor c hc
        (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z) := by
  simp only [nativeTranslatedCoverBase,Function.comp_apply,
    coverBaseExtension_apply S.bundle (S.atlas.charts s) q₀ z]

theorem nativeTranslatedCoverBase_contMDiffAt (side : Bool)
    (anchor : endSource (G := S.completion) side) (c : ℝ) (hc : 0 ≤ c)
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z).val ∈
      actualEndOpen S.completion side) :
    ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ (nativeTranslatedCoverBase S side anchor c hc q₀ s) z.val := by
  have he : (coverBaseExtension S.bundle (S.atlas.charts s) q₀ z.val).val ∈
      actualEndOpen S.completion side := by
    simpa only [coverBaseExtension_apply S.bundle (S.atlas.charts s) q₀ z] using hend
  exact (nativePhysicalEndTranslation_contMDiffAt S.completion side anchor c hc
    (coverBaseExtension S.bundle (S.atlas.charts s) q₀ z.val) he).comp z.val
      (coverBaseExtension_contMDiffAt S.bundle (S.atlas.charts s) q₀ z)

include hS in
/-- The Gram is computed by the actual differential and the literal
original cover tangent, and equals the smooth covering metric pointwise. -/
theorem nativeTranslatedCoverBase_gram_eq (side : Bool)
    (anchor : endSource (G := S.completion) side) (c : ℝ) (hc : 0 ≤ c)
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z).val ∈
      actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z).val) :
    actualParameterGram S.completion S.metricData.metric
        (nativeTranslatedCoverBase S side anchor c hc q₀ s) z.val =
      actualCoverMetricGram nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z.val := by
  have hf := (coverBaseExtension_contMDiffAt S.bundle (S.atlas.charts s) q₀ z).mdifferentiableAt (by simp)
  have he : (coverBaseExtension S.bundle (S.atlas.charts s) q₀ z.val).val ∈
      actualEndOpen S.completion side := by
    simpa only [coverBaseExtension_apply S.bundle (S.atlas.charts s) q₀ z] using hend
  have ht' : 1 < actualAttachedTime d
      (coverBaseExtension S.bundle (S.atlas.charts s) q₀ z.val).val := by
    simpa only [coverBaseExtension_apply S.bundle (S.atlas.charts s) q₀ z] using ht
  change actualParameterGram S.completion S.metricData.metric
    (nativePhysicalEndTranslation S.completion side anchor c hc ∘
      coverBaseExtension S.bundle (S.atlas.charts s) q₀) z.val = _
  rw [nativePhysicalEndTranslation_parameterGram_eq S.completion nu S.metricData hS.metric
    side anchor c hc (coverBaseExtension S.bundle (S.atlas.charts s) q₀) z.val hf he ht']
  ext i j
  have hm := (congrArg (fun q : ASDGeometry.Complement S.completion =>
    S.metricData.metric.tensor q
      (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z (EuclideanSpace.basisFun (Fin 4) ℝ i))
      (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z (EuclideanSpace.basisFun (Fin 4) ℝ j)))
        (coverBaseExtension_apply S.bundle (S.atlas.charts s) q₀ z)).trans
      (actualAtlasCover_metric S hS s z (EuclideanSpace.basisFun (Fin 4) ℝ i)
        (EuclideanSpace.basisFun (Fin 4) ℝ j))
  simpa only [actualParameterGram,actualParameterTangent,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,coverBaseExtension_mfderiv_apply S.bundle (S.atlas.charts s) q₀ z,
    actualCoverMetricGram] using hm

include hS in
theorem nativeTranslatedCoverBase_scalar_gradient_sq_bound (side : Bool)
    (anchor : endSource (G := S.completion) side) (c : ℝ) (hc : 0 ≤ c)
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z).val ∈
      actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z).val)
    (phi : ASDGeometry.Complement S.completion → ℝ)
    (hphi : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) phi
      (nativeTranslatedCoverBase S side anchor c hc q₀ s z.val)) :
    ‖fderiv ℝ (phi ∘ nativeTranslatedCoverBase S side anchor c hc q₀ s) z.val‖ ^ 2 ≤
      4 * (∑ j : Fin 4, actualCoverMetricGram nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) z.val j j) *
      (∑ i : Fin 4, (mvfderiv (𝓡 4) phi (nativeTranslatedCoverBase S side anchor c hc q₀ s z.val)
        (metricFrame S.metricData.metric (nativeTranslatedCoverBase S side anchor c hc q₀ s z.val) i)) ^ 2) := by
  have hf := (nativeTranslatedCoverBase_contMDiffAt S side anchor c hc q₀ s z hend).mdifferentiableAt (by simp)
  have h := nativeScalarParameterDerivative_norm_sq_bound S.completion S.metricData.metric
    (nativeTranslatedCoverBase S side anchor c hc q₀ s) z.val hf phi hphi
  rw [nativeTranslatedCoverBase_gram_eq S hS side anchor c hc q₀ s z hend ht] at h
  exact h

include hS in
/-- A single constant is fixed by the compact full-cover set before any
translation, tensor rank, physical scalar, or base-point totalization. -/
theorem nativeTranslatedCoverBase_compact_gradient_bound (s : Completion.Surface d)
    (Q : Set (Model 4)) (hQ : IsCompact Q) :
    ∃ B : ℝ, 0 < B ∧ ∀ (side : Bool) (anchor : endSource (G := S.completion) side)
      (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
      (phi : ASDGeometry.Complement S.completion → ℝ)
      (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart),
      z.val ∈ Q →
      (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side →
      1 < actualAttachedTime d (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z).val →
      MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) phi (nativeTranslatedCoverBase S side anchor c hc q₀ s z.val) →
      ‖fderiv ℝ (phi ∘ nativeTranslatedCoverBase S side anchor c hc q₀ s) z.val‖ ^ 2 ≤
        B * ∑ i : Fin 4, (mvfderiv (𝓡 4) phi (nativeTranslatedCoverBase S side anchor c hc q₀ s z.val)
          (metricFrame S.metricData.metric (nativeTranslatedCoverBase S side anchor c hc q₀ s z.val) i)) ^ 2 := by
  let trace : Model 4 → ℝ := fun z => ∑ j : Fin 4,
    actualCoverMetricGram nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z j j
  have htrace : Continuous trace := by
    apply continuous_finset_sum
    intro j _
    exact (actualCoverMetricGram_coefficient_contDiff nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hS.metric.2.1.2.1 s) j j).continuous
  obtain ⟨M,hM⟩ := hQ.exists_bound_of_continuousOn (f := trace) htrace.continuousOn
  refine ⟨4 * max 1 M,mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left _ _)),?_⟩
  intro side anchor c hc q₀ phi z hz hend ht hphi
  have htr : trace z.val ≤ max 1 M := by
    calc
      _ ≤ ‖trace z.val‖ := by simpa only [Real.norm_eq_abs] using le_abs_self (trace z.val)
      _ ≤ M := hM z.val hz
      _ ≤ _ := le_max_right _ _
  exact (nativeTranslatedCoverBase_scalar_gradient_sq_bound S hS side anchor c hc q₀ s z
    hend ht phi hphi).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htr (by norm_num))
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

include hS in
/-- The SAME original tensor and its actual first covariant tensor supply
the entire scalar energy. This statement requires no orbifold lift of T. -/
theorem nativeTranslatedCoverBase_regularized_tensor_energy_uniform
    (s : Completion.Surface d) (Q : Set (Model 4)) (hQ : IsCompact Q) :
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ B : ℝ, 0 < B ∧ ∀ (p : ℕ)
      (T : Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) p)
      (hT : SmoothTensor ASDAdjoint.AdjointModel T) (epsilon : ℝ), 0 < epsilon →
      ∀ (side : Bool) (anchor : endSource (G := S.completion) side)
      (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
      (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart),
      z.val ∈ Q →
      (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side →
      1 < actualAttachedTime d (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z).val →
      (nativeTensorRegularizedNorm S.bundle S.adjoint S.metricData.metric ASDDomains.coefficientBasis
        epsilon T (nativeTranslatedCoverBase S side anchor c hc q₀ s z.val)) ^ 2 +
      ‖fderiv ℝ (nativeTensorRegularizedNorm S.bundle S.adjoint S.metricData.metric
        ASDDomains.coefficientBasis epsilon T ∘ nativeTranslatedCoverBase S side anchor c hc q₀ s) z.val‖ ^ 2 ≤
      B * (‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
        (fun _ => 1) T (nativeTranslatedCoverBase S side anchor c hc q₀ s z.val)‖ ^ 2 +
        ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
          (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)
          (nativeTranslatedCoverBase S side anchor c hc q₀ s z.val)‖ ^ 2) := by
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨B,hB,hbound⟩ := nativeTranslatedCoverBase_compact_gradient_bound S hS s Q hQ
  refine ⟨1+B,by linarith,?_⟩
  intro p T hT epsilon hepsilon side anchor c hc q₀ z hz hend ht
  let f := nativeTranslatedCoverBase S side anchor c hc q₀ s
  let x := f z.val
  let phi := nativeTensorRegularizedNorm S.bundle S.adjoint S.metricData.metric
    ASDDomains.coefficientBasis epsilon T
  have hphi : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) phi x :=
    ((nativeTensorRegularizedNorm_contMDiff S.bundle S.adjoint S.metricData.metric
      ASDDomains.coefficientBasis epsilon hepsilon T hT) x).mdifferentiableAt (by simp)
  have hgrad := hbound side anchor c hc q₀ phi z hz hend ht hphi
  have hk := nativeTensorRegularizedNorm_metric_gradient_sq_bound S.bundle S.adjoint
    S.metricData.metric ASDDomains.coefficientBasis S.reference S.nativeAdjoint epsilon hepsilon T hT x
  have hd := hgrad.trans (mul_le_mul_of_nonneg_left hk hB.le)
  obtain ⟨hnon,hval⟩ := nativeTensorRegularizedNorm_bounds S.bundle S.adjoint S.metricData.metric
    ASDDomains.coefficientBasis epsilon hepsilon.le T x
  have hv := (sq_le_sq₀ hnon (norm_nonneg _)).mpr hval
  change (phi x) ^ 2 ≤ ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
    ASDDomains.coefficientBasis (fun _ => 1) T x‖ ^ 2 at hv
  change ‖fderiv ℝ (phi ∘ f) z.val‖ ^ 2 ≤ B *
    ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
      (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val T hT) x‖ ^ 2 at hd
  change (phi x) ^ 2 + ‖fderiv ℝ (phi ∘ f) z.val‖ ^ 2 ≤ (1+B) *
    (‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
      (fun _ => 1) T x‖ ^ 2 +
      ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
        (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val T hT) x‖ ^ 2)
  have hsum := add_le_add hv hd
  nlinarith only [hsum,hB,sq_nonneg ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
    ASDDomains.coefficientBasis (fun _ => 1) T x‖,
    sq_nonneg ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
      (fun _ => 1) (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val T hT) x‖]

end KnotHolonomy.ContractRevision20261020.NativeTranslatedCoverGradient
