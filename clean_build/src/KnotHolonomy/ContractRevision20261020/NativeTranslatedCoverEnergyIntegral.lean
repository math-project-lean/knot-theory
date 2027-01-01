import KnotHolonomy.ContractRevision20261020.NativeTranslatedCoverCutoff
import KnotHolonomy.ContractRevision20261020.NativeRegularizedNormLimit

/-! The complete scalar energy on the fixed full normal cover is bounded
by the SAME original zero/first tensor energies on one actual translated
physical patch. Its coefficient is finite and chosen before all tensors,
their ranks, positive epsilon, and outward time shifts. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeTranslatedCoverEnergyIntegral
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open PositiveWeightSupply NativeEndReferenceCalculus NativeCovariantCalculus NativeRegularizedNormLimit
open NativeTranslatedCoverGradient NativeTranslatedCoverPatch NativeTranslatedCoverCutoff
open NativeTranslatedNormalMeasure NativeNormalCoverAlmostEverywhere

theorem nativeNormPairEnergy_ofReal {A B : Type*}
    [NormedAddCommGroup A] [NormedAddCommGroup B] (a : A) (b : B) :
    ENNReal.ofReal (‖a‖ ^ (2 : ℕ)+‖b‖ ^ (2 : ℕ)) =
      ‖a‖ₑ ^ (2 : ℕ)+‖b‖ₑ ^ (2 : ℕ) := by
  rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg a) 2,ENNReal.ofReal_pow (norm_nonneg b) 2,
    ofReal_norm,ofReal_norm]

/-- Both the scalar and its literal product differential vanish outside
the fixed closed cutoff support, regardless of off-chart totalizations. -/
theorem nativeScalarCutoff_fullEnergy_lintegral_le
    (f psi : Model 4 → ℝ) (H : Model 4 → ℝ≥0∞) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hbound : ∀ᵐ z ∂volume.restrict (tsupport psi),
      ‖psi z*f z‖ₑ ^ (2 : ℕ)+‖fderiv ℝ (fun y => psi y*f y) z‖ₑ ^ (2 : ℕ) ≤ C*H z) :
    (∫⁻ z, ‖psi z*f z‖ₑ ^ (2 : ℕ)+‖fderiv ℝ (fun y => psi y*f y) z‖ₑ ^ (2 : ℕ)) ≤
      C * ∫⁻ z in tsupport psi, H z := by
  have hs : Function.support (fun z =>
      ‖psi z*f z‖ₑ ^ (2 : ℕ)+‖fderiv ℝ (fun y => psi y*f y) z‖ₑ ^ (2 : ℕ)) ⊆ tsupport psi := by
    intro z hz
    by_contra hn
    apply hz
    dsimp only
    rw [image_eq_zero_of_notMem_tsupport hn,zero_mul,nativeLocalCutoff_fderiv_zero f psi z hn]
    simp only [← ofReal_norm,norm_zero,ENNReal.ofReal_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0),zero_add]
  calc
    _ = ∫⁻ z in tsupport psi,
        ‖psi z*f z‖ₑ ^ (2 : ℕ)+‖fderiv ℝ (fun y => psi y*f y) z‖ₑ ^ (2 : ℕ) :=
      (setLIntegral_eq_of_support_subset hs).symm
    _ ≤ ∫⁻ z in tsupport psi, C*H z := lintegral_mono_ae hbound
    _ = _ := lintegral_const_mul' _ _ hC

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance nativeTranslatedEnergyMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance nativeTranslatedEnergyBorel : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS in
/-- The only right-hand side is original physical zero/first energy on
the actual translated support patch. All analytic scalar regularity and
pointwise metric estimates are derived from the SAME original data. -/
theorem nativeTranslatedCoverCutoff_physical_energy_uniform
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi) (hcompact : HasCompactSupport psi)
    (hsub : tsupport psi ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hend : ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ tsupport psi → (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z).val ∈
        actualEndOpen S.completion side)
    (ht : ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ tsupport psi → 1 < actualAttachedTime d (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z).val) :
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ (p : ℕ)
      (T : Tensor (n := 4) (V := ASDAdjoint.Fiber S.bundle) p)
      (hT : SmoothTensor ASDAdjoint.AdjointModel T) (epsilon : ℝ), 0 < epsilon →
      ∀ (c : ℝ) (hc : 0 ≤ c),
      let F := nativeTranslatedCoverCutoff S side anchor c hc q₀ s psi
        (nativeTensorRegularizedNorm S.bundle S.adjoint S.metricData.metric ASDDomains.coefficientBasis epsilon T)
      (∫⁻ z, ‖F z‖ₑ ^ (2 : ℕ)+‖fderiv ℝ F z‖ₑ ^ (2 : ℕ)) ≤
        K * ∫⁻ q in nativeTranslatedNormalChart S.completion S.metricData side anchor c hc q₀ s ''
          nativeTranslatedCoverPatchSource S q₀ s (tsupport psi),
          (‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
            (fun _ => 1) T q‖ₑ ^ (2 : ℕ)+
            ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
              (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val T hT) q‖ₑ ^ (2 : ℕ))
          ∂S.measure := by
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨C,hC,hpoint⟩ := nativeTranslatedCoverCutoff_regularized_energy_uniform S hS q₀ s psi hpsi hcompact
  obtain ⟨L,hL,hmeasure⟩ := nativeTranslatedCoverPatch_lintegral_le S hS S.measure hS.volume
    side anchor q₀ s (tsupport psi) hcompact hsub hend ht
  refine ⟨ENNReal.ofReal C*L,ENNReal.mul_lt_top ENNReal.ofReal_lt_top hL,?_⟩
  intro p T hT epsilon hepsilon c hc
  let DT := nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val T hT
  let H : ASDGeometry.Complement S.completion → ℝ≥0∞ := fun q =>
    ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
      (fun _ => 1) T q‖ₑ ^ (2 : ℕ)+
    ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
      (fun _ => 1) DT q‖ₑ ^ (2 : ℕ)
  have hDT := nativeCovariantTensor_smooth ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
    S.metricData.metric S.nativeAdjoint.val S.nativeAdjoint.property.1 T hT
  have hTn := actualAdjointTensorNorm_continuous S.bundle S.adjoint S.metricData.metric
    ASDDomains.coefficientBasis T hT
  have hDTn := actualAdjointTensorNorm_continuous S.bundle S.adjoint S.metricData.metric
    ASDDomains.coefficientBasis DT hDT
  have hH : Measurable H := by
    have hr := ENNReal.measurable_ofReal.comp ((hTn.pow 2).add (hDTn.pow 2)).measurable
    convert hr using 1
    funext q
    exact (nativeNormPairEnergy_ofReal
      (weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) T q)
      (weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) DT q)).symm
  let phi := nativeTensorRegularizedNorm S.bundle S.adjoint S.metricData.metric
    ASDDomains.coefficientBasis epsilon T
  let f := phi ∘ nativeTranslatedCoverBase S side anchor c hc q₀ s
  have hb : ∀ᵐ z ∂volume.restrict (tsupport psi),
      ‖psi z*f z‖ₑ ^ (2 : ℕ)+‖fderiv ℝ (fun y => psi y*f y) z‖ₑ ^ (2 : ℕ) ≤
        ENNReal.ofReal C*H (nativeTranslatedCoverBase S side anchor c hc q₀ s z) := by
    filter_upwards [ae_restrict_mem (isClosed_tsupport psi).measurableSet,
      ae_restrict_of_ae actualNormalProjection_ne_zero_ae] with z hz hn
    let zz : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart :=
      ⟨z,actualOffAxisSource_mem_of_normalProjection_ne_zero S.completion nu
        (S.atlas.charts s).chart z (hsub hz) hn⟩
    have hp := hpoint p T hT epsilon hepsilon side anchor c hc zz hz (hend zz hz) (ht zz hz)
    have hfun : nativeTranslatedCoverCutoff S side anchor c hc q₀ s psi
        (nativeTensorRegularizedNorm S.bundle S.adjoint S.metricData.metric
          ASDDomains.coefficientBasis epsilon T) = (fun y => psi y*f y) := rfl
    rw [hfun] at hp
    have hp' : ‖psi z*f z‖ ^ (2 : ℕ)+‖fderiv ℝ (fun y => psi y*f y) z‖ ^ (2 : ℕ) ≤
        C * (‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) T (nativeTranslatedCoverBase S side anchor c hc q₀ s z)‖ ^ (2 : ℕ)+
          ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
            (fun _ => 1) DT (nativeTranslatedCoverBase S side anchor c hc q₀ s z)‖ ^ (2 : ℕ)) := by
      simpa only [DT,zz,Real.norm_eq_abs,sq_abs] using hp
    have he := ENNReal.ofReal_le_ofReal hp'
    rw [nativeNormPairEnergy_ofReal,ENNReal.ofReal_mul hC.le,nativeNormPairEnergy_ofReal] at he
    exact he
  have hi := nativeScalarCutoff_fullEnergy_lintegral_le f psi
    (H ∘ nativeTranslatedCoverBase S side anchor c hc q₀ s) (ENNReal.ofReal C) ENNReal.ofReal_ne_top hb
  have hm := hmeasure c hc H hH
  exact hi.trans (by
    simpa only [Function.comp_def,mul_assoc] using _root_.mul_le_mul_right hm (ENNReal.ofReal C))

end KnotHolonomy.ContractRevision20261020.NativeTranslatedCoverEnergyIntegral
