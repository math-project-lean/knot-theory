import KnotHolonomy.ContractRevision20261020.NativeTranslatedCoverPatch
import KnotHolonomy.ContractRevision20261020.NativeUniformTensorParameter

/-! One genuine full-cover cutoff localizes the actual translated
regularized intrinsic tensor norm. Its scalar is smooth away from the
literal normal axis, including across the boundary of the normal chart,
and both terms of its actual derivative are controlled by the same
original tensor and its same first covariant tensor. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeTranslatedCoverCutoff
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open PositiveWeightSupply NativeEndReferenceCalculus NativeCovariantCalculus
open NativeTranslatedCoverGradient NativeNormalCoverAlmostEverywhere NativeUniformTensorParameter

theorem nativeScalarProduct_gradient_sq_at (psi f : Model 4 → ℝ) (z : Model 4)
    (hpsi : DifferentiableAt ℝ psi z) (hf : DifferentiableAt ℝ f z) :
    ‖fderiv ℝ (fun y => psi y*f y) z‖ ^ 2 ≤
      2*(psi z) ^ 2*‖fderiv ℝ f z‖ ^ 2 + 2*‖fderiv ℝ psi z‖ ^ 2*(f z) ^ 2 := by
  rw [fderiv_fun_mul hpsi hf]
  have h := (sq_le_sq₀ (norm_nonneg _)
    (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      (norm_add_le (psi z • fderiv ℝ f z) (f z • fderiv ℝ psi z))
  have hs := sq_nonneg (‖psi z • fderiv ℝ f z‖-‖f z • fderiv ℝ psi z‖)
  have hsum : ‖psi z • fderiv ℝ f z + f z • fderiv ℝ psi z‖ ^ 2 ≤
      2*‖psi z • fderiv ℝ f z‖ ^ 2 + 2*‖f z • fderiv ℝ psi z‖ ^ 2 := by
    nlinarith
  calc
    _ ≤ 2*‖psi z • fderiv ℝ f z‖ ^ 2 + 2*‖f z • fderiv ℝ psi z‖ ^ 2 := hsum
    _ = _ := by
      simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
      ring

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

def nativeTranslatedCoverCutoff (side : Bool)
    (anchor : endSource (G := S.completion) side) (c : ℝ) (hc : 0 ≤ c)
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (psi : Model 4 → ℝ) (phi : ASDGeometry.Complement S.completion → ℝ) : Model 4 → ℝ :=
  fun z => psi z*phi (nativeTranslatedCoverBase S side anchor c hc q₀ s z)

theorem nativeTranslatedCoverCutoff_tsupport (side : Bool)
    (anchor : endSource (G := S.completion) side) (c : ℝ) (hc : 0 ≤ c)
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (psi : Model 4 → ℝ) (phi : ASDGeometry.Complement S.completion → ℝ) :
    tsupport (nativeTranslatedCoverCutoff S side anchor c hc q₀ s psi phi) ⊆ tsupport psi :=
  tsupport_mul_subset_left

theorem nativeTranslatedCoverCutoff_contDiffAt_offAxis (side : Bool)
    (anchor : endSource (G := S.completion) side) (c : ℝ) (hc : 0 ≤ c)
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hsub : tsupport psi ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hend : ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ tsupport psi → (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z).val ∈
        actualEndOpen S.completion side)
    (phi : ASDGeometry.Complement S.completion → ℝ) (hphi : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ phi)
    (z : Model 4) (hn : ASDGeometry.normalProjection z ≠ 0) :
    ContDiffAt ℝ ∞ (nativeTranslatedCoverCutoff S side anchor c hc q₀ s psi phi) z := by
  by_cases hz : z ∈ tsupport psi
  · let zz : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart :=
      ⟨z,actualOffAxisSource_mem_of_normalProjection_ne_zero S.completion nu
        (S.atlas.charts s).chart z (hsub hz) hn⟩
    have hmap := nativeTranslatedCoverBase_contMDiffAt S side anchor c hc q₀ s zz (hend zz hz)
    have hf : ContDiffAt ℝ ∞ (phi ∘ nativeTranslatedCoverBase S side anchor c hc q₀ s) z :=
      ((hphi (nativeTranslatedCoverBase S side anchor c hc q₀ s z)).comp z hmap).contDiffAt
    exact hpsi.contDiffAt.mul hf
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport psi).isOpen_compl.mem_nhds hz] with w hw
    simp only [nativeTranslatedCoverCutoff,image_eq_zero_of_notMem_tsupport hw,zero_mul]

include hS in
/-- One positive coefficient precedes all ranks, tensors, epsilon and
shifts. The derivative on the left is the literal scalar product, so
its cutoff term and its actual tensor-norm derivative are both retained. -/
theorem nativeTranslatedCoverCutoff_regularized_energy_uniform
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi) (hcompact : HasCompactSupport psi) :
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ)
      (T : Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) p)
      (hT : SmoothTensor ASDAdjoint.AdjointModel T) (epsilon : ℝ), 0 < epsilon →
      ∀ (side : Bool) (anchor : endSource (G := S.completion) side) (c : ℝ) (hc : 0 ≤ c)
      (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart),
      z.val ∈ tsupport psi →
      (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side →
      1 < actualAttachedTime d (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z).val →
      (nativeTranslatedCoverCutoff S side anchor c hc q₀ s psi
        (nativeTensorRegularizedNorm S.bundle S.adjoint S.metricData.metric
          ASDDomains.coefficientBasis epsilon T) z.val) ^ 2 +
      ‖fderiv ℝ (nativeTranslatedCoverCutoff S side anchor c hc q₀ s psi
        (nativeTensorRegularizedNorm S.bundle S.adjoint S.metricData.metric
          ASDDomains.coefficientBasis epsilon T)) z.val‖ ^ 2 ≤
      C * (‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
        (fun _ => 1) T (nativeTranslatedCoverBase S side anchor c hc q₀ s z.val)‖ ^ 2 +
        ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
          (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)
          (nativeTranslatedCoverBase S side anchor c hc q₀ s z.val)‖ ^ 2) := by
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨B,hB,hbound⟩ := nativeTranslatedCoverBase_regularized_tensor_energy_uniform S hS s
    (tsupport psi) hcompact
  obtain ⟨P,hP,hcoeff⟩ := nativeScalarCutoff_compact_coefficient_bound psi hpsi (tsupport psi) hcompact
  refine ⟨3*P*B,by positivity,?_⟩
  intro p T hT epsilon hepsilon side anchor c hc z hz hend ht
  let phi := nativeTensorRegularizedNorm S.bundle S.adjoint S.metricData.metric
    ASDDomains.coefficientBasis epsilon T
  let f := phi ∘ nativeTranslatedCoverBase S side anchor c hc q₀ s
  have hphi := nativeTensorRegularizedNorm_contMDiff S.bundle S.adjoint S.metricData.metric
    ASDDomains.coefficientBasis epsilon hepsilon T hT
  have hf : DifferentiableAt ℝ f z.val :=
    (((hphi (nativeTranslatedCoverBase S side anchor c hc q₀ s z.val)).comp z.val
      (nativeTranslatedCoverBase_contMDiffAt S side anchor c hc q₀ s z hend)).contDiffAt).differentiableAt (by simp)
  have hd := nativeScalarProduct_gradient_sq_at psi f z.val
    (hpsi.differentiable (by simp) z.val) hf
  obtain ⟨hzero,hone⟩ := hcoeff z.val hz
  have h0 := mul_le_mul_of_nonneg_right hzero (sq_nonneg (f z.val))
  have h1 := mul_le_mul_of_nonneg_right hzero (sq_nonneg ‖fderiv ℝ f z.val‖)
  have h2 := mul_le_mul_of_nonneg_right hone (sq_nonneg (f z.val))
  have hsmall : (psi z.val*f z.val) ^ 2 + ‖fderiv ℝ (fun y => psi y*f y) z.val‖ ^ 2 ≤
      3*P*((f z.val) ^ 2+‖fderiv ℝ f z.val‖ ^ 2) := by
    rw [mul_pow]
    nlinarith only [h0,h1,h2,hd,sq_nonneg (f z.val),sq_nonneg ‖fderiv ℝ f z.val‖,hP]
  have hb := hbound p T hT epsilon hepsilon side anchor c hc q₀ z hz hend ht
  change (f z.val) ^ 2+‖fderiv ℝ f z.val‖ ^ 2 ≤ B * _ at hb
  change (psi z.val*f z.val) ^ 2 + ‖fderiv ℝ (fun y => psi y*f y) z.val‖ ^ 2 ≤ _
  calc
    _ ≤ 3*P*((f z.val) ^ 2+‖fderiv ℝ f z.val‖ ^ 2) := hsmall
    _ ≤ 3*P*(B * _) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

end KnotHolonomy.ContractRevision20261020.NativeTranslatedCoverCutoff
