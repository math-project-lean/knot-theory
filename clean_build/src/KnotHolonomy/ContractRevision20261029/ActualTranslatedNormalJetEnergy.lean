import KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalJetNorm

/-!
The exact original physical jet energy controls the same actual normal
covariant jets after every outward shift. Both metric and measure
constants are derived from one fixed original compact normal patch.
The axis is removed only by the established zero-volume statement.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalJetEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndPhysicalInverse
open NativeTranslatedCoverGradient NativeTranslatedCoverPatch NativeTranslatedNormalMeasure
open NativeNormalCoverAlmostEverywhere NativeOriginalOrbifoldJetPropagation
open NativeCovariantCalculus NativeRegularizedNormLimit
open ActualTranslatedNormalTensorJet ActualTranslatedNormalJetNorm

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance (p : ℕ) : NormedAddCommGroup
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup

/-- This is measurability of the scalar norm of the literal original
weightedJet. No measurability of its selected coordinate vector is
inferred from this fact. -/
theorem actualOriginalSmoothJet_energy_measurable {p : ℕ}
    (T : CovariantTensor S.bundle p) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (hT : SmoothTensor AdjointModel T) (j : ℕ),
      Measurable (fun q => ‖weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) T j q‖ₑ ^ (2 : ℕ)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro hT j
  have hn : Continuous (fun q => ‖weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) T j q‖) := by
    rw [← nativeSmoothTensorJet_weighted_eq AdjointModel ASDDomains.coefficientBasis
      S.metricData.metric S.nativeAdjoint.val S.nativeAdjoint.property.1 T hT (fun _ => 1) j]
    exact actualAdjointTensorNorm_continuous S.bundle S.adjoint S.metricData.metric
      ASDDomains.coefficientBasis _ (nativeSmoothTensorJet AdjointModel ASDDomains.coefficientBasis
        S.metricData.metric S.nativeAdjoint.val S.nativeAdjoint.property.1 T hT j).property
  simpa only [Function.comp_apply,ofReal_norm] using
    (ENNReal.measurable_ofReal.comp hn.measurable).pow_const (2 : ℕ)

/-- The norm-square integral on the full baseline cover is bounded by
the SAME physical original jet energy on the exact translated image.
The constants precede every rank, smooth tensor, jet order and shift. -/
theorem actualTranslatedNormalTensor_jet_energy_uniform (hS : S.GeometryConditions)
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (Q : Set (Model 4)) (hQ : IsCompact Q)
    (hsub : Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hend : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ Q → (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ Q → 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ B : ℝ, 0 < B ∧ ∃ L : ℝ≥0∞, L < ⊤ ∧
      ∀ (p : ℕ) (T : CovariantTensor S.bundle p) (hT : SmoothTensor AdjointModel T)
        (j : ℕ) (c : ℝ) (hc : 0 ≤ c),
      (∫⁻ z in Q, ‖actualReferenceCoverTensorJet S hS s
        (actualTranslatedNormalTensor S side anchor c hc q₀ s T) j z‖ₑ ^ (2 : ℕ)) ≤
        (ENNReal.ofReal (B ^ tensorRank p j)) ^ (2 : ℕ) * L *
        ∫⁻ q in nativeTranslatedNormalChart S.completion S.metricData side anchor c hc q₀ s ''
          nativeTranslatedCoverPatchSource S q₀ s Q,
          ‖weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val
            ASDDomains.coefficientBasis (fun _ => 1) T j q‖ₑ ^ (2 : ℕ) ∂S.measure := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨B,hB,hpoint⟩ := actualTranslatedNormalTensor_compact_jet_norm_bound S hS s Q hQ
  obtain ⟨L,hL,hmeasure⟩ := nativeTranslatedCoverPatch_lintegral_le S hS S.measure hS.volume
    side anchor q₀ s Q hQ hsub hend ht
  refine ⟨B,hB,L,hL,?_⟩
  intro p T hT j c hc
  let C : ℝ≥0∞ := (ENNReal.ofReal (B ^ tensorRank p j)) ^ (2 : ℕ)
  let H : ASDGeometry.Complement S.completion → ℝ≥0∞ := fun q =>
    ‖weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) T j q‖ₑ ^ (2 : ℕ)
  have hC : C ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hp : ∀ᵐ z ∂volume.restrict Q,
      ‖actualReferenceCoverTensorJet S hS s
        (actualTranslatedNormalTensor S side anchor c hc q₀ s T) j z‖ₑ ^ (2 : ℕ) ≤
      C * H (nativeTranslatedCoverBase S side anchor c hc q₀ s z) := by
    filter_upwards [ae_restrict_mem hQ.measurableSet,
      ae_restrict_of_ae actualNormalProjection_ne_zero_ae] with z hz hn
    let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart :=
      ⟨z,actualOffAxisSource_mem_of_normalProjection_ne_zero S.completion nu
        (S.atlas.charts s).chart z (hsub hz) hn⟩
    have hb := hpoint p side anchor c hc q₀ T hT j zz hz (hend zz hz) (ht zz hz)
    have he : ‖actualReferenceCoverTensorJet S hS s
        (actualTranslatedNormalTensor S side anchor c hc q₀ s T) j z‖ₑ ≤
        ENNReal.ofReal (B ^ tensorRank p j) *
        ‖weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) T j
          (nativeTranslatedCoverBase S side anchor c hc q₀ s z)‖ₑ := by
      simpa only [zz,ENNReal.ofReal_mul (pow_nonneg hB.le _),ofReal_norm] using
        ENNReal.ofReal_le_ofReal hb
    exact (pow_le_pow_left₀ (by positivity) he 2).trans_eq (mul_pow _ _ _)
  calc
    _ ≤ ∫⁻ z in Q, C * H (nativeTranslatedCoverBase S side anchor c hc q₀ s z) :=
      lintegral_mono_ae hp
    _ = C * ∫⁻ z in Q, H (nativeTranslatedCoverBase S side anchor c hc q₀ s z) :=
      lintegral_const_mul' _ _ hC
    _ ≤ C * (L * ∫⁻ q in nativeTranslatedNormalChart S.completion S.metricData side anchor c hc q₀ s ''
        nativeTranslatedCoverPatchSource S q₀ s Q, H q ∂S.measure) :=
      _root_.mul_le_mul_right (hmeasure c hc H (actualOriginalSmoothJet_energy_measurable S T hT j)) C
    _ = _ := by rw [mul_assoc]

/-- A global original physical energy controls every translated patch.
No summability of translated patches or decay rate is asserted. -/
theorem actualTranslatedNormalTensor_jet_global_energy_uniform (hS : S.GeometryConditions)
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (Q : Set (Model 4)) (hQ : IsCompact Q)
    (hsub : Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hend : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ Q → (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ Q → 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ B : ℝ, 0 < B ∧ ∃ L : ℝ≥0∞, L < ⊤ ∧
      ∀ (p : ℕ) (T : CovariantTensor S.bundle p) (hT : SmoothTensor AdjointModel T)
        (j : ℕ) (c : ℝ) (hc : 0 ≤ c),
      (∫⁻ z in Q, ‖actualReferenceCoverTensorJet S hS s
        (actualTranslatedNormalTensor S side anchor c hc q₀ s T) j z‖ₑ ^ (2 : ℕ)) ≤
        (ENNReal.ofReal (B ^ tensorRank p j)) ^ (2 : ℕ) * L *
        ∫⁻ q, ‖weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) T j q‖ₑ ^ (2 : ℕ) ∂S.measure := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨B,hB,L,hL,hbound⟩ := actualTranslatedNormalTensor_jet_energy_uniform S hS
    side anchor q₀ s Q hQ hsub hend ht
  refine ⟨B,hB,L,hL,?_⟩
  intro p T hT j c hc
  exact (hbound p T hT j c hc).trans
    (_root_.mul_le_mul_right (setLIntegral_le_lintegral _ _)
      ((ENNReal.ofReal (B ^ tensorRank p j)) ^ (2 : ℕ) * L))

#print axioms actualOriginalSmoothJet_energy_measurable
#print axioms actualTranslatedNormalTensor_jet_energy_uniform
#print axioms actualTranslatedNormalTensor_jet_global_energy_uniform

end KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalJetEnergy
end
