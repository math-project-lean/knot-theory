import KnotHolonomy.ContractRevision20261030.ActualNormalCovariantOffAxisLocality
import KnotHolonomy.ContractRevision20261030.ActualTranslatedCovariantEnergyComparison
import KnotHolonomy.ContractRevision20261030.ActualTranslatedCanonicalH0Tests
import KnotHolonomy.ContractRevision20261021.ActualNativeGraphCoefficientBound

/-!
SOURCE_ONLY until a matching complete kernel-on receipt exists.

Actual tail consumer of off-axis distribution locality. The only smooth
input is the SAME original physical tensor. Its literal translated tensor
is smooth at every actual off-axis end point by the existing native
transport theorem; full-axis translated smoothness is neither asserted
nor assumed. The original null-axis theorem suffices for L2 energy.

The final canonical-H0 caller transports the existing physical realization
on the fixed outer compact and multiplies by the SAME cutoff. Thus the
retained Bessel array is not replaced. Every constant precedes shifts,
physical tensors and H0/Bessel values, and the RHS remains that same norm.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal BesselPotentialSpace

namespace KnotHolonomy.ContractRevision20261030.ActualTranslatedOffAxisJetEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFourierRegularity NativeModelScalarCoordinates
open NativeNormalCoverCovariantTensor NativeOriginalOrbifoldJetPropagation
open NativeNormalCoverAlmostEverywhere
open PositiveWeightSupply NativeEndReferenceCalculus NativeTranslatedCoverGradient
open NativeTranslatedCoverPatch NativeTranslatedNormalMeasure
open KnotHolonomy.ContractRevision20261021.ASDDomains (coefficientBasis coefficientDimension PhysicalRealization)
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261029
open ActualNormalJetGraphEstimate ActualTranslatedNormalTensorJet ActualTranslatedNormalIteratedJets
open ActualTranslatedNormalJetEnergy ActualCanonicalCoverTensorRellich
open ActualNormalCovariantSobolevOperator ActualNormalCovariantOffAxisLocality
open ActualTranslatedCovariantEnergyComparison ActualTranslatedCanonicalH0Tests

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS

/-- One cutoff and the same original smooth T suffice. The full-cover
energy follows from the actual off-axis smoothness and proved null axis;
there is no extra full-axis regularity premise for the translated field. -/
theorem actualTranslatedPhysicalJet_offAxis_cutoff_energy_uniform
    (s : Completion.Surface d) (U : Set (Model 4)) (hU : IsOpen U)
    (hsub : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (E : Set (Model 4)) (hE : IsCompact E) (hEU : E ⊆ U)
    (hsaturated : ASDGeometry.normalUniformizingCoordinates nu ⁻¹'
      (ASDGeometry.normalUniformizingCoordinates nu '' E) ⊆ E)
    (psi : ActualNormalCompactTest U)
    (hpsi : ∀ z ∈ E, psi.fn =ᶠ[𝓝 z] (fun _ => 1))
    (p k j : ℕ) (hj : j ≤ k) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (side : Bool) (anchor : endSource (G := S.completion) side)
      (q₀ : ASDGeometry.Complement S.completion)
      (hend : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
        z.val ∈ U → (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
      (ht : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
        z.val ∈ U → 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)
      (c : ℝ) (hc : 0 ≤ c) (T : CovariantTensor S.bundle p) (hT : SmoothTensor AdjointModel T)
      (b : ActualCovariantCoordinateArray p (H^{(k : ℝ)}(Model 4,ℂ))),
      (∀ index out, ∃ hLp : MemLp (fun z => psi.fn z*
        nativeModelScalarTensorCoefficient coefficientBasis
          (actualTranslatedNormalTensor S side anchor c hc q₀ s T) index out z) 2 volume,
        (b index out).toDistr=nativeRealL2Distribution _ hLp) →
      (∫⁻ q in nativeTranslatedNormalChart S.completion S.metricData side anchor c hc q₀ s ''
        nativeTranslatedCoverPatchSource S q₀ s E,
        ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
          AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
          (fun _ => 1) T j q‖ₑ^(2 : ℕ) ∂S.measure) ≤ C*‖b‖ₑ^(2 : ℕ) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  classical
  let V : Set (Model 4) := U ∩ ({z | ASDGeometry.normalProjection z ≠ 0} ∩
    interior {z | psi.fn z=1})
  have hV : IsOpen V := hU.inter
    ((isOpen_ne_fun ASDGeometry.normalProjection.continuous continuous_const).inter isOpen_interior)
  have hVU : V ⊆ U := inter_subset_left
  have hone : ∀ z ∈ V, psi.fn z=1 := fun _ hz =>
    interior_subset (s := {z : Model 4 | psi.fn z = 1}) hz.2.2
  have hEV : ∀ᵐ z ∂volume.restrict E, z ∈ V := by
    filter_upwards [ae_restrict_mem hE.measurableSet,
      ae_restrict_of_ae actualNormalProjection_ne_zero_ae] with z hz hn
    exact ⟨hEU hz,hn,mem_interior_iff_mem_nhds.mpr (hpsi z hz)⟩
  obtain ⟨B,hB,hphysical⟩ := actualTranslatedTensor_compact_physical_energy_bound
    S hS s E hE (tensorRank p j)
  obtain ⟨D,hD,hcoordinates⟩ := actualCoverTensor_coefficient_norm_sq_bound (tensorRank p j)
  obtain ⟨L,hL,hmeasure⟩ := actualTranslatedSaturatedPatch_reverse_lintegral S hS s E hE hsaturated
  obtain ⟨A,hA,hscalar⟩ := actualCoverCovariantJet_local_Bessel_L2_bound
    S hS s U hU hsub psi V hV hVU hone E hE.measurableSet hEV p k j hj
  let I := CoverTensorIndex (tensorRank p j)
  let C : ℝ≥0∞ := L*(ENNReal.ofReal B*ENNReal.ofReal D)*((Fintype.card I : ℝ≥0∞)*A)
  refine ⟨C,ENNReal.mul_lt_top
    (ENNReal.mul_lt_top hL (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
    (ENNReal.mul_lt_top (by simp) hA),?_⟩
  intro side anchor q₀ hend ht c hc T hT b hb
  let f := actualTranslatedNormalTensor S side anchor c hc q₀ s T
  have hf : ContDiffOn ℝ ∞ f V := by
    intro z hz
    let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart :=
      ⟨z,actualOffAxisSource_mem_of_normalProjection_ne_zero S.completion nu
        (S.atlas.charts s).chart z (hsub hz.1) hz.2.1⟩
    exact (actualTranslatedNormalTensor_contDiffAt S side anchor c hc q₀ s T zz
      (hend zz hz.1) hT).contDiffWithinAt
  let J := actualReferenceCoverTensorJet S hS s f j
  let g : I → Model 4 → ℝ≥0∞ := fun i z =>
    ‖nativeModelScalarTensorCoefficient coefficientBasis J i.1 i.2 z‖ₑ^2
  let F : ASDGeometry.Complement S.completion → ℝ≥0∞ := fun q =>
    ‖weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val
      coefficientBasis (fun _ => 1) T j q‖ₑ^2
  have hg (i : I) : AEMeasurable (g i) (volume.restrict E) :=
    (hscalar f hf psi hone b hb i.1 i.2).1.aestronglyMeasurable.enorm.pow_const (2 : ℕ)
  have hsum : (∫⁻ z in E, ∑ i : I, g i z) ≤ (Fintype.card I : ℝ≥0∞)*A*‖b‖ₑ^2 := by
    rw [lintegral_finsetSum' Finset.univ (fun i _ => hg i)]
    calc
      _ ≤ ∑ _i : I, A*‖b‖ₑ^2 := Finset.sum_le_sum fun i _ =>
        (hscalar f hf psi hone b hb i.1 i.2).2
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]
  have hpoint : ∀ᵐ z ∂volume.restrict E,
      F (nativeTranslatedCoverBase S side anchor c hc q₀ s z) ≤
        (ENNReal.ofReal B*ENNReal.ofReal D)*∑ i : I, g i z := by
    filter_upwards [ae_restrict_mem hE.measurableSet,
      ae_restrict_of_ae actualNormalProjection_ne_zero_ae] with z hz hn
    let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart :=
      ⟨z,actualOffAxisSource_mem_of_normalProjection_ne_zero S.completion nu
        (S.atlas.charts s).chart z (hsub (hEU hz)) hn⟩
    let Tj := (nativeSmoothTensorJet AdjointModel coefficientBasis S.metricData.metric
      S.nativeAdjoint.val S.nativeAdjoint.property.1 T hT j).val
    have hjet : J z=actualTranslatedNormalTensor S side anchor c hc q₀ s Tj z :=
      (actualTranslatedNormalTensor_jet_germ S hS side anchor c hc q₀ s T zz
        (hend zz (hEU hz)) (ht zz (hEU hz)) hT j).eq_of_nhds
    have hp := hphysical side anchor c hc q₀ Tj zz hz (hend zz (hEU hz)) (ht zz (hEU hz))
    dsimp only [Tj] at hp
    rw [nativeSmoothTensorJet_weighted_eq,← hjet] at hp
    have hd := hcoordinates (J z)
    change ‖J z‖^2 ≤ D*∑ index : Fin (tensorRank p j) → Fin 4,
      ∑ out : Fin coefficientDimension,
        ‖nativeModelScalarTensorCoefficient coefficientBasis J index out z‖^2 at hd
    have h := ENNReal.ofReal_le_ofReal (hp.trans (mul_le_mul_of_nonneg_left hd hB))
    rw [ENNReal.ofReal_mul hB,ENNReal.ofReal_mul hD,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at h
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _) 2,ofReal_norm] at h
    simpa only [F,g,I,Fintype.sum_prod_type,mul_assoc] using h
  have hlocal : (∫⁻ z in E, F (nativeTranslatedCoverBase S side anchor c hc q₀ s z)) ≤
      (ENNReal.ofReal B*ENNReal.ofReal D)*((Fintype.card I : ℝ≥0∞)*A*‖b‖ₑ^2) := by
    calc
      _ ≤ ∫⁻ z in E, (ENNReal.ofReal B*ENNReal.ofReal D)*∑ i : I, g i z :=
        lintegral_mono_ae hpoint
      _ = (ENNReal.ofReal B*ENNReal.ofReal D)*(∫⁻ z in E, ∑ i : I, g i z) :=
        lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      _ ≤ _ := _root_.mul_le_mul_right hsum _
  calc
    _ = ∫⁻ q in nativeTranslatedNormalChart S.completion S.metricData side anchor c hc q₀ s ''
        nativeTranslatedCoverPatchSource S q₀ s E,F q ∂S.measure := by
      apply lintegral_congr_ae
      exact Eventually.of_forall fun q => by
        have hn := KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet_norm_eq_original
          AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
          S.nativeAdjoint.property.1 (fun _ => 1) T hT j q
        simpa only [F,← ofReal_norm] using congrArg (fun r : ℝ => ENNReal.ofReal r^(2 : ℕ)) hn
    _ ≤ L*∫⁻ z in E, F (nativeTranslatedCoverBase S side anchor c hc q₀ s z) :=
      hmeasure side anchor q₀ (fun z hz => hend z (hEU hz)) (fun z hz => ht z (hEU hz))
        c hc F (actualOriginalSmoothJet_energy_measurable S T hT j)
    _ ≤ L*((ENNReal.ofReal B*ENNReal.ofReal D)*((Fintype.card I : ℝ≥0∞)*A*‖b‖ₑ^2)) :=
      _root_.mul_le_mul_right hlocal L
    _ = C*‖b‖ₑ^2 := by dsimp only [C]; ac_rfl

/-- The retained canonical-H0 cutoff witness is the same physical
witness, by actual AE transport on the original outer compact. Smooth T
and its PhysicalRealization are supplied for genuine forcing and for the
homogeneous kernel by the already proved CanonicalSmooth callers. -/
theorem actualTranslatedCanonicalPhysicalJet_offAxis_cutoff_energy_uniform
    (s : Completion.Surface d) (Q : Set (Model 4)) (hQ : IsCompact Q)
    (hQsub : Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (U : Set (Model 4)) (hU : IsOpen U) (hUQ : U ⊆ Q)
    (E : Set (Model 4)) (hE : IsCompact E) (hEU : E ⊆ U)
    (hsaturated : ASDGeometry.normalUniformizingCoordinates nu ⁻¹'
      (ASDGeometry.normalUniformizingCoordinates nu '' E) ⊆ E)
    (psi : ActualNormalCompactTest U)
    (hpsi : ∀ z ∈ E, psi.fn =ᶠ[𝓝 z] (fun _ => 1))
    (p k j : ℕ) (hj : j ≤ k) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (side : Bool) (anchor : endSource (G := S.completion) side)
      (q₀ : ASDGeometry.Complement S.completion)
      (hend : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
        z.val ∈ Q → (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
      (ht : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
        z.val ∈ Q → 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)
      (c : ℝ) (hc : 0 ≤ c) (v : OriginalTensorSobolevModule S p 0)
      (T : CovariantTensor S.bundle p) (hT : SmoothTensor AdjointModel T)
      (hphys : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p 0 (fun _ => 1) v T)
      (b : ActualCovariantCoordinateArray p (H^{(k : ℝ)}(Model 4,ℂ))),
      (∀ index out, ∃ hLp : MemLp (fun z => psi.fn z*
        nativeModelScalarTensorCoefficient coefficientBasis
          (actualTranslatedCanonicalH0Tensor S hS side anchor q₀ s c hc p v) index out z) 2 volume,
        (b index out).toDistr=nativeRealL2Distribution _ hLp) →
      (∫⁻ q in nativeTranslatedNormalChart S.completion S.metricData side anchor c hc q₀ s ''
        nativeTranslatedCoverPatchSource S q₀ s E,
        ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
          AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
          (fun _ => 1) T j q‖ₑ^(2 : ℕ) ∂S.measure) ≤ C*‖b‖ₑ^(2 : ℕ) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨C,hC,hbound⟩ := actualTranslatedPhysicalJet_offAxis_cutoff_energy_uniform
    S hS s U hU (hUQ.trans hQsub) E hE hEU hsaturated psi hpsi p k j hj
  refine ⟨C,hC,?_⟩
  intro side anchor q₀ hend ht c hc v T hT hphys b hb
  apply hbound side anchor q₀ (fun z hz => hend z (hUQ hz))
    (fun z hz => ht z (hUQ hz)) c hc T hT b
  have hAE := actualTranslatedCanonicalH0Tensor_physical_ae S hS side anchor q₀ s
    Q hQ hQsub hend ht c hc p v T hphys
  have hAE' := (ae_restrict_iff' hQ.measurableSet).mp hAE
  intro index out
  obtain ⟨hLp,hbi⟩ := hb index out
  have he : (fun z => psi.fn z*nativeModelScalarTensorCoefficient coefficientBasis
      (actualTranslatedCanonicalH0Tensor S hS side anchor q₀ s c hc p v) index out z)=ᵐ[volume]
      (fun z => psi.fn z*nativeModelScalarTensorCoefficient coefficientBasis
        (actualTranslatedNormalTensor S side anchor c hc q₀ s T) index out z) := by
    filter_upwards [hAE'] with z hz
    by_cases hzQ : z ∈ Q
    · exact congrArg (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel =>
        psi.fn z*coefficientBasis.repr
          (A (fun l => EuclideanSpace.basisFun (Fin 4) ℝ (index l))) out) (hz hzQ)
    · have hzero : psi.fn z=0 := image_eq_zero_of_notMem_tsupport
        (fun hz' => hzQ (hUQ (psi.subset hz')))
      simp only [hzero,zero_mul]
  have hLp' := (memLp_congr_ae he).mp hLp
  exact ⟨hLp',hbi.trans (nativeRealL2Distribution_ae_congr _ _ hLp hLp' he)⟩

#print axioms actualTranslatedPhysicalJet_offAxis_cutoff_energy_uniform
#print axioms actualTranslatedCanonicalPhysicalJet_offAxis_cutoff_energy_uniform
end KnotHolonomy.ContractRevision20261030.ActualTranslatedOffAxisJetEnergy
end
