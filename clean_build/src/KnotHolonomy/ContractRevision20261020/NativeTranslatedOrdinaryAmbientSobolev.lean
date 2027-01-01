import KnotHolonomy.ContractRevision20261020.NativeOrdinaryEndParameterChart
import KnotHolonomy.ContractRevision20261020.NativeCompactCutoffs

/-! A fixed ordinary ambient end neighborhood has one tensor-independent
and shift-independent L4 energy constant. Its genuine preferred chart
and original end inverse feed the already verified physical end estimate.
Both energy integrals remain on actual images under the SAME translation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeTranslatedOrdinaryAmbientSobolev
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndPhysicalInverse
open NativeCovariantCalculus NativeEndTensorSobolev NativeOrdinaryEndParameterChart

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance nativeTranslatedOrdinaryMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance nativeTranslatedOrdinaryBorel : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS in
theorem nativeTranslatedOrdinaryTensor_ambient_patch
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (q : ASDGeometry.Complement S.completion)
    (A : Set (Completion.Ambient d)) (hA : IsOpen A) (hqA : q.val ∈ A)
    (hAend : A ⊆ actualEndOpen S.completion side)
    (hAtime : ∀ y ∈ A, 1 < actualAttachedTime d y) :
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ (V : Set (Completion.Ambient d)) (L : ℝ≥0∞),
      IsOpen V ∧ q.val ∈ V ∧ L < ⊤ ∧ ∀ (r : ℕ)
        (T : Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) r)
        (hT : SmoothTensor ASDAdjoint.AdjointModel T) (c : ℝ) (hc : 0 ≤ c),
        (∫⁻ x in nativePhysicalEndTranslation S.completion side anchor c hc ''
          ((Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) ⁻¹' V),
          ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
            (fun _ => 1) T x‖ₑ ^ (4 : ℕ) ∂S.measure) ≤ L *
        (∫⁻ x in nativePhysicalEndTranslation S.completion side anchor c hc ''
          ((Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) ⁻¹' A),
          (‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
            (fun _ => 1) T x‖ₑ ^ (2 : ℕ) +
          ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
            (fun _ => 1) (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val T hT) x‖ₑ ^ (2 : ℕ)) ∂S.measure) ^ (2 : ℕ) := by
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  classical
  let a := chartAt (Model 4) q
  let O := a.target ∩ a.symm ⁻¹'
    ((Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) ⁻¹' A)
  have hO : IsOpen O := a.symm.isOpen_inter_preimage (hA.preimage continuous_subtype_val)
  have hyO : a q ∈ O := by
    refine ⟨a.map_source (mem_chart_source (Model 4) q),?_⟩
    change (a.symm (a q)).val ∈ A
    rwa [a.left_inv (mem_chart_source (Model 4) q)]
  obtain ⟨Q,hQ,hyQ,hQO⟩ := exists_compact_between isCompact_singleton hO
    (singleton_subset_iff.mpr hyO)
  obtain ⟨psi,hpsi,hcompact,hsupport,hone,hrange⟩ := nativeCompactCutoff_exists Q O hQ hO hQO
  let e := nativeOrdinaryEndParameterChart S.completion side anchor q
  have hsub : tsupport psi ⊆ e.source := by
    intro z hz
    exact (nativeOrdinaryEndParameterChart_source_iff S.completion side anchor q z).mpr
      ⟨(hsupport hz).1,hAend ((hsupport hz).2)⟩
  have ht : ∀ z ∈ tsupport psi, 1 < (e z).val.2.val := by
    intro z hz
    rw [nativeOrdinaryEndParameterChart_time S.completion side anchor q z (hsub hz)]
    exact hAtime _ ((hsupport hz).2)
  let W := interior Q
  have hWQ : W ⊆ Q := interior_subset
  have hWsupport : W ⊆ tsupport psi := by
    intro z hz
    exact subset_tsupport psi (by
      change psi z ≠ 0
      rw [hone z (hWQ hz)]
      exact one_ne_zero)
  let V0 := a.symm '' W
  let V := (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) '' V0
  have hV0 : IsOpen V0 := a.symm.isOpen_image_of_subset_source isOpen_interior
    (fun z hz => (hQO (hWQ hz)).1)
  have hqV0 : q ∈ V0 :=
    ⟨a q,hyQ (mem_singleton _),a.left_inv (mem_chart_source (Model 4) q)⟩
  have hV : IsOpen V := S.completion.complementOpen.isOpen.isOpenMap_subtype_val V0 hV0
  have hVeq : (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) ⁻¹' V = V0 := by
    ext x
    constructor
    · rintro ⟨y,hy,hyx⟩
      exact (Subtype.val_injective hyx) ▸ hy
    · intro hx
      exact ⟨x,hx,rfl⟩
  have houter : a.symm '' tsupport psi ⊆
      (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) ⁻¹' A := by
    rintro x ⟨z,hz,rfl⟩
    exact (hsupport hz).2
  obtain ⟨L,hL,hbound⟩ := nativeTranslatedEndChart_tensor_lintegral_four
    S.completion S.bundle S.adjoint ASDDomains.coefficientBasis S.reference S.nativeAdjoint
    nu S.metricData hS.metric S.measure hS.volume side anchor e
    (nativeOrdinaryEndParameterChart_contMDiffOn S.completion side anchor q)
    (nativeOrdinaryEndParameterChart_symm_contMDiffOn S.completion side anchor q)
    psi hpsi hcompact hsub ht
  refine ⟨V,L,hV,⟨q,hqV0,rfl⟩,hL,?_⟩
  intro r T hT c hc
  have h := hbound r T hT c hc W isOpen_interior.measurableSet hWsupport
    (fun z hz => hone z (hWQ hz))
  rw [nativeOrdinaryEndParameterChart_translated_image S.completion side anchor q c hc W,
    nativeOrdinaryEndParameterChart_translated_image S.completion side anchor q c hc (tsupport psi)] at h
  rw [hVeq]
  exact h.trans (_root_.mul_le_mul_right
    (ENNReal.pow_le_pow_left (lintegral_mono_set (image_mono houter))) L)

end KnotHolonomy.ContractRevision20261020.NativeTranslatedOrdinaryAmbientSobolev
