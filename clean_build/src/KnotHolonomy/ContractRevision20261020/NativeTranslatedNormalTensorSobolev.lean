import KnotHolonomy.ContractRevision20261020.NativeTranslatedCoverEnergyIntegral
import KnotHolonomy.ContractRevision20261020.NativeNormalAxisScalarSobolev

/-! Uniform actual L4 estimates on translated normal end patches.
The SAME physical tensor is pulled back only off the axis. The genuine
codimension-two weak extension supplies the scalar Sobolev estimate;
neither a translated orbifold atlas lift nor H1 admission is assumed.
Epsilon tends to zero in the SAME original physical norm. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeTranslatedNormalTensorSobolev
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open PositiveWeightSupply NativeEndReferenceCalculus NativeCovariantCalculus NativeRegularizedNormLimit
open NativeTranslatedNormalMeasure NativeTranslatedCoverGradient NativeTranslatedCoverPatch
open NativeTranslatedCoverCutoff NativeTranslatedCoverEnergyIntegral NativeNormalAxisScalarSobolev
open NativeNormalComplementChart NativeNormalCoverPhysicalIntegration NativeNormalCoverSections

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance nativeTranslatedSobolevMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance nativeTranslatedSobolevBorel : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS in
/-- The constant is fixed by a genuine baseline patch and its cutoff
before the tensor, its rank, or the outward shift. Both sides use the
SAME tensor and the SAME original reference covariant derivative. -/
theorem nativeTranslatedNormalTensor_patch_L4_energy
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi) (hcompact : HasCompactSupport psi)
    (hsub : tsupport psi ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hend : ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ tsupport psi → (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z).val ∈
        actualEndOpen S.completion side)
    (ht : ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ tsupport psi → 1 < actualAttachedTime d (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z).val)
    (Q : Set (Model 4)) (hQ : IsCompact Q)
    (W : Set (Model 4)) (hW : MeasurableSet W) (hWQ : W ⊆ Q)
    (hWouter : W ⊆ nativeTranslatedCoverPatchSource S q₀ s (tsupport psi))
    (hone : ∀ z ∈ ASDGeometry.normalUniformizingCoordinates nu ⁻¹' W, psi z = 1) :
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (p : ℕ)
      (T : Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) p)
      (hT : SmoothTensor ASDAdjoint.AdjointModel T) (c : ℝ) (hc : 0 ≤ c),
      (∫⁻ q in nativeTranslatedNormalChart S.completion S.metricData side anchor c hc q₀ s '' W,
        ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) T q‖ₑ ^ (4 : ℕ) ∂S.measure) ≤
      C * (∫⁻ q in nativeTranslatedNormalChart S.completion S.metricData side anchor c hc q₀ s ''
        nativeTranslatedCoverPatchSource S q₀ s (tsupport psi),
        (‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) T q‖ₑ ^ (2 : ℕ)+
          ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
            (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val T hT) q‖ₑ ^ (2 : ℕ))
        ∂S.measure) ^ (2 : ℕ) := by
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let P := ASDGeometry.normalUniformizingCoordinates nu ⁻¹' Q
  have hP : IsCompact P := actualNormalUniformizingCoordinates_preimage_isCompact nu Q hQ
  obtain ⟨B,hBpos,hB,hsob⟩ := nativeNormalAxisScalar_local_energy_bound P hP
  obtain ⟨K,hK,henergy⟩ := nativeTranslatedCoverCutoff_physical_energy_uniform S hS
    side anchor q₀ s psi hpsi hcompact hsub hend ht
  obtain ⟨L,U,hL,hU,hvolume⟩ := nativeTranslatedNormalCover_compact_integral_comparison
    S.completion nu S.metricData hS.metric S.measure hS.volume side anchor q₀ s Q hQ
  have hWsource : W ⊆ (actualNormalComplementChart S.completion (S.metricData.normalCharts s) q₀).source :=
    hWouter.trans inter_subset_right
  have hWe := nativeTranslatedCoverPatchSource_end S hS q₀ s (tsupport psi) side hend ht
  have hpreW : MeasurableSet (ASDGeometry.normalUniformizingCoordinates nu ⁻¹' W) :=
    hW.preimage (ASDGeometry.normalUniformizingCoordinates_continuous nu).measurable
  refine ⟨U*B*K ^ (2 : ℕ),ENNReal.mul_lt_top (ENNReal.mul_lt_top hU hB) (ENNReal.pow_lt_top hK),?_⟩
  intro p T hT c hc
  let e := nativeTranslatedNormalChart S.completion S.metricData side anchor c hc q₀ s
  let DT := nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val T hT
  let E : ℝ≥0∞ := ∫⁻ q in e '' nativeTranslatedCoverPatchSource S q₀ s (tsupport psi),
    (‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) T q‖ₑ ^ (2 : ℕ)+
      ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) DT q‖ₑ ^ (2 : ℕ))
      ∂S.measure
  apply actualTensorRegularizedNorm_lintegral_pow_limit S.bundle S.adjoint S.metricData.metric
    ASDDomains.coefficientBasis (S.measure.restrict (e '' W)) 4 _ T hT
  intro epsilon hepsilon
  let phi := nativeTensorRegularizedNorm S.bundle S.adjoint S.metricData.metric
    ASDDomains.coefficientBasis epsilon T
  let f := nativeTranslatedCoverCutoff S side anchor c hc q₀ s psi phi
  have hphi := nativeTensorRegularizedNorm_contMDiff S.bundle S.adjoint S.metricData.metric
    ASDDomains.coefficientBasis epsilon hepsilon T hT
  have hsmooth : ∀ z, ASDGeometry.normalProjection z ≠ 0 → ContDiffAt ℝ ∞ f z :=
    nativeTranslatedCoverCutoff_contDiffAt_offAxis S side anchor c hc q₀ s psi hpsi hsub hend phi hphi
  have hpow : Measurable (fun q => ‖phi q‖ₑ ^ (4 : ℕ)) := hphi.continuous.measurable.enorm.pow_const 4
  have hv := (hvolume c hc W hW hWQ hWsource (fun y hy => (hWe y (hWouter hy)).1)
    (fun y hy => (hWe y (hWouter hy)).2) (fun q => ‖phi q‖ₑ ^ (4 : ℕ)) hpow).2
  have heq : (∫⁻ z in ASDGeometry.normalUniformizingCoordinates nu ⁻¹' W,
      ‖phi (e (ASDGeometry.normalUniformizingCoordinates nu z))‖ₑ ^ (4 : ℕ)) =
      ∫⁻ z in ASDGeometry.normalUniformizingCoordinates nu ⁻¹' W, ‖f z‖ₑ ^ (4 : ℕ) := by
    apply setLIntegral_congr_fun hpreW
    intro z hz
    have hzs : z ∈ ASDGeometry.normalUniformizingCoordinates nu ⁻¹'
        (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀).source := by
      simpa only [Set.mem_preimage,hS.atlasReduction.1 s] using hWsource hz
    rw [actualNormalCover_source_preimage] at hzs
    let zz : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ⟨z,hzs⟩
    change ‖phi (e (ASDGeometry.normalUniformizingCoordinates nu z))‖ₑ ^ (4 : ℕ) =
      ‖psi z*phi (nativeTranslatedCoverBase S side anchor c hc q₀ s z)‖ₑ ^ (4 : ℕ)
    rw [hone z hz,one_mul,nativeTranslatedCoverBase_eq_normalChart S hS side anchor c hc q₀ s zz]
  have he := henergy p T hT epsilon hepsilon c hc
  change (∫⁻ z, ‖f z‖ₑ ^ (2 : ℕ)+‖fderiv ℝ f z‖ₑ ^ (2 : ℕ)) ≤ K*E at he
  change (∫⁻ q in e '' W, ‖phi q‖ₑ ^ (4 : ℕ) ∂S.measure) ≤ (U*B*K ^ (2 : ℕ))*E ^ (2 : ℕ)
  calc
    _ ≤ U * ∫⁻ z in ASDGeometry.normalUniformizingCoordinates nu ⁻¹' W,
        ‖phi (e (ASDGeometry.normalUniformizingCoordinates nu z))‖ₑ ^ (4 : ℕ) := hv
    _ = U * ∫⁻ z in ASDGeometry.normalUniformizingCoordinates nu ⁻¹' W, ‖f z‖ₑ ^ (4 : ℕ) := by rw [heq]
    _ ≤ U * ∫⁻ z in P, ‖f z‖ₑ ^ (4 : ℕ) :=
      _root_.mul_le_mul_right (lintegral_mono_set (preimage_mono hWQ)) U
    _ ≤ U * (B * (∫⁻ z, ‖f z‖ₑ ^ (2 : ℕ)+‖fderiv ℝ f z‖ₑ ^ (2 : ℕ)) ^ (2 : ℕ)) :=
      _root_.mul_le_mul_right (hsob f hsmooth) U
    _ ≤ U * (B * (K*E) ^ (2 : ℕ)) :=
      _root_.mul_le_mul_right (_root_.mul_le_mul_right (ENNReal.pow_le_pow_left he) B) U
    _ = _ := by ring

end KnotHolonomy.ContractRevision20261020.NativeTranslatedNormalTensorSobolev
