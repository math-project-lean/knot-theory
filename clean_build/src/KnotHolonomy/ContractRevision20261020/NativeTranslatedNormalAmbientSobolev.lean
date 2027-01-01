import KnotHolonomy.ContractRevision20261020.NativeTranslatedNormalTensorSobolev
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverPatchCutoff

/-! A genuine fixed ambient normal neighborhood supplies one constant
for every outward translated patch. The original full-cover cutoff is
chosen only from that neighborhood. The actual scalar weak extension
then controls every SAME physical smooth tensor, without assuming a
translated orbifold tensor lift. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeTranslatedNormalAmbientSobolev
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndPhysicalInverse
open NativeCovariantCalculus NativeNormalComplementChart NativeNormalCoverSections
open NativeNormalCoverPhysicalIntegration NativeNormalCoverCompactLp NativeNormalCoverPatchCutoff
open NativeTranslatedNormalMeasure NativeTranslatedCoverPatch NativeTranslatedNormalTensorSobolev

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance nativeTranslatedAmbientMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance nativeTranslatedAmbientBorel : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS in
theorem nativeTranslatedCoverPatchSource_eq_compact
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (Q : Set (Model 4)) :
    nativeTranslatedCoverPatchSource S q₀ s Q =
      actualCompactNormalCoordinates S.completion nu (S.atlas.charts s).chart q₀ Q := by
  unfold nativeTranslatedCoverPatchSource actualCompactNormalCoordinates
  rw [hS.atlasReduction.1 s]

include hS in
theorem nativeTranslatedNormalChart_image
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d) (W : Set (Model 4)) :
    nativeTranslatedNormalChart S.completion S.metricData side anchor c hc q₀ s '' W =
      nativePhysicalEndTranslation S.completion side anchor c hc ''
        (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀ '' W) := by
  rw [hS.atlasReduction.1 s,image_image]
  rfl

include hS in
theorem nativeTranslatedNormalTensor_ambient_patch
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (p : Completion.Ambient d) (hp : p ∈ (S.atlas.charts s).chart.chart.target)
    (A : Set (Completion.Ambient d)) (hA : IsOpen A) (hpA : p ∈ A)
    (hAend : A ⊆ actualEndOpen S.completion side)
    (hAtime : ∀ y ∈ A, 1 < actualAttachedTime d y) :
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ (V : Set (Completion.Ambient d)) (L : ℝ≥0∞),
      IsOpen V ∧ p ∈ V ∧ L < ⊤ ∧ ∀ (r : ℕ)
        (T : Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) r)
        (hT : SmoothTensor ASDAdjoint.AdjointModel T) (c : ℝ) (hc : 0 ≤ c),
        (∫⁻ q in nativePhysicalEndTranslation S.completion side anchor c hc ''
          ((Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) ⁻¹' V),
          ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
            (fun _ => 1) T q‖ₑ ^ (4 : ℕ) ∂S.measure) ≤ L *
        (∫⁻ q in nativePhysicalEndTranslation S.completion side anchor c hc ''
          ((Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) ⁻¹' A),
          (‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
            (fun _ => 1) T q‖ₑ ^ (2 : ℕ) +
          ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
            (fun _ => 1) (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val T hT) q‖ₑ ^ (2 : ℕ)) ∂S.measure) ^ (2 : ℕ) := by
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  classical
  obtain ⟨Q,hQ,hQsource,psi,hpsi,hcompact,hsub,houter,V,hV,hpV,hVeq,hone⟩ :=
    actualNormalCover_ambient_patch_cutoff S.completion nu (S.atlas.charts s).chart q₀ p hp A hA hpA
  let W := interior Q ∩ (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀).source
  have hW : MeasurableSet W := (isOpen_interior.inter
    (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀).open_source).measurableSet
  have hoff (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (hz : z.val ∈ tsupport psi) :
      (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z).val ∈ A := by
    apply houter
    refine ⟨ASDGeometry.normalUniformizingCoordinates nu z.val,⟨⟨z.val,hz,rfl⟩,?_⟩,?_⟩
    · change z.val ∈ ASDGeometry.normalUniformizingCoordinates nu ⁻¹'
        (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀).source
      rw [actualNormalCover_source_preimage]
      exact z.property
    · exact actualNormalCover_chart_point S.completion nu (S.atlas.charts s).chart q₀ z
  have hend : ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ tsupport psi → (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z).val ∈
        actualEndOpen S.completion side := fun z hz => hAend (hoff z hz)
  have ht : ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ tsupport psi → 1 < actualAttachedTime d (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z).val :=
    fun z hz => hAtime _ (hoff z hz)
  have hWouter : W ⊆ nativeTranslatedCoverPatchSource S q₀ s (tsupport psi) := by
    intro y hy
    let z := actualNormalCoverSection nu y
    have hzy : ASDGeometry.normalUniformizingCoordinates nu z = y :=
      actualNormalCoverSection_covers nu hS.metric.1 y
    have hzW : z ∈ ASDGeometry.normalUniformizingCoordinates nu ⁻¹' W := by
      change ASDGeometry.normalUniformizingCoordinates nu z ∈ W
      rwa [hzy]
    have hzpsi : psi z ≠ 0 := by rw [hone z hzW]; exact one_ne_zero
    refine ⟨⟨z,subset_tsupport psi hzpsi,hzy⟩,?_⟩
    simpa only [hS.atlasReduction.1 s] using hy.2
  obtain ⟨L,hL,hbound⟩ := nativeTranslatedNormalTensor_patch_L4_energy S hS side anchor q₀ s
    psi hpsi hcompact hsub hend ht Q hQ W hW
    (inter_subset_left.trans interior_subset) hWouter hone
  refine ⟨V,L,hV,hpV,hL,?_⟩
  intro r T hT c hc
  have h := hbound r T hT c hc
  rw [nativeTranslatedNormalChart_image S hS side anchor c hc q₀ s W,
    ← hVeq,nativeTranslatedNormalChart_image S hS side anchor c hc q₀ s
      (nativeTranslatedCoverPatchSource S q₀ s (tsupport psi)),
    nativeTranslatedCoverPatchSource_eq_compact S hS] at h
  exact h.trans (_root_.mul_le_mul_right
    (ENNReal.pow_le_pow_left (lintegral_mono_set (image_mono houter))) L)

end KnotHolonomy.ContractRevision20261020.NativeTranslatedNormalAmbientSobolev
