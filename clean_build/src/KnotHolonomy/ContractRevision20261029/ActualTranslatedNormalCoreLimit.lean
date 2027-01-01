import KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalAEPullback
import KnotHolonomy.ContractRevision20261029.ActualEndTensorCoreLimit

/-!
The SAME original core tensors have the SAME actually transported normal
tensor as their L2 limit. Its vector measurability is proved from a genuine
AE-convergent original coefficient subsequence, not supplied as an extra
frame or weak-lift input.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalCoreLimit
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndPhysicalInverse
open NativeTranslatedCoverGradient NativeNormalCoverAlmostEverywhere
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.CoreApproximation
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.TensorReconstruction
open KnotHolonomy.ContractRevision20261021.ActualCurvaturePointwiseBound
open ActualTranslatedNormalTensorJet ActualTranslatedNormalJetNorm
open ActualTranslatedNormalAEPullback ActualEndTensorCoreLimit

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance (p : ℕ) : NormedAddCommGroup
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup

theorem actualTranslatedNormalTensor_sub {p : ℕ}
    (side : Bool) (anchor : endSource (G := S.completion) side) (c : ℝ) (hc : 0 ≤ c)
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (A B : CovariantTensor S.bundle p) :
    actualTranslatedNormalTensor S side anchor c hc q₀ s (A-B) =
      actualTranslatedNormalTensor S side anchor c hc q₀ s A -
        actualTranslatedNormalTensor S side anchor c hc q₀ s B := by
  funext z
  apply ContinuousMultilinearMap.ext
  intro v
  change actualTranslatedNormalFiberMap S side anchor c hc q₀ s z (_ - _) =
    actualTranslatedNormalFiberMap S side anchor c hc q₀ s z _ -
      actualTranslatedNormalFiberMap S side anchor c hc q₀ s z _
  exact map_sub _ _ _

theorem actualTranslatedNormalTensor_new_coefficient_norm_bound (hS : S.GeometryConditions)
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
        B ^ p * ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T
          (nativeTranslatedCoverBase S side anchor c hc q₀ s z.val)‖ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨B,hB,hbound⟩ := actualTranslatedNormalTensor_compact_norm_bound S hS s Q hQ
  refine ⟨B,hB,?_⟩
  intro p side anchor c hc q₀ T z hz hend ht
  simpa only [nativeTensorCoefficient_norm_eq_original] using
    hbound p side anchor c hc q₀ T z hz hend ht

variable (hS : S.GeometryConditions)
  (side : Bool) (anchor : endSource (G := S.completion) side)
  (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
  (Q : Set (Model 4)) (hQ : IsCompact Q)
  (hsub : Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
  (hend : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
    z.val ∈ Q → (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
  (ht : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
    z.val ∈ Q → 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)

include hQ hsub hend

theorem actualTranslatedNormalTensor_smooth_aestronglyMeasurable
    (c : ℝ) (hc : 0 ≤ c) {r : ℕ} (T : CovariantTensor S.bundle r)
    (hT : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel T) :
    AEStronglyMeasurable (actualTranslatedNormalTensor S side anchor c hc q₀ s T) (volume.restrict Q) := by
  let f := actualTranslatedNormalTensor S side anchor c hc q₀ s T
  let O := Q ∩ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart
  have hO : MeasurableSet O := hQ.measurableSet.inter (S.atlas.charts s).offAxis_open.measurableSet
  have hcont : ContinuousOn f O := by
    intro z hz
    exact (actualTranslatedNormalTensor_contDiffAt S side anchor c hc q₀ s T ⟨z,hz.2⟩
      (hend ⟨z,hz.2⟩ hz.1) hT).continuousAt.continuousWithinAt
  have hae : ∀ᵐ z ∂volume.restrict Q, z ∈ O := by
    filter_upwards [ae_restrict_mem hQ.measurableSet,
      ae_restrict_of_ae actualNormalProjection_ne_zero_ae] with z hz hn
    exact ⟨hz,actualOffAxisSource_mem_of_normalProjection_ne_zero S.completion nu
      (S.atlas.charts s).chart z (hsub hz) hn⟩
  have hm : AEStronglyMeasurable f ((volume.restrict Q).restrict O) := hcont.aestronglyMeasurable hO
  rwa [Measure.restrict_eq_self_of_ae_mem hae] at hm

include hS ht in
/-- The actual original physical coefficient limit forces strong
measurability of the literal transported tensor. No measurable normal
version is given as input or substituted for the original tensor. -/
theorem actualTranslatedNormalTensor_aestronglyMeasurable_of_limit
    (c : ℝ) (hc : 0 ≤ c) {r : ℕ}
    (sequence : ℕ → CovariantTensor S.bundle r) (T : CovariantTensor S.bundle r)
    (hs : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      ∀ N, SmoothTensor AdjointModel (sequence N))
    (hconv : Tendsto (fun N => eLpNorm
      (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric (sequence N) -
        nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T) 2 S.measure)
      atTop (𝓝 0)) :
    AEStronglyMeasurable (actualTranslatedNormalTensor S side anchor c hc q₀ s T) (volume.restrict Q) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨B,hB,hbound⟩ := actualTranslatedNormalTensor_new_coefficient_norm_bound S hS s Q hQ
  obtain ⟨ns,hns,hpoint⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hconv).exists_seq_tendsto_ae
  have hp := actualTranslatedNormalBase_ae_comp S hS side anchor q₀ s Q hQ hsub hend ht c hc _ hpoint
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (fun N => actualTranslatedNormalTensor_smooth_aestronglyMeasurable S side anchor q₀ s Q hQ hsub hend
      c hc (sequence (ns N)) (hs (ns N)))
  filter_upwards [hp,ae_restrict_mem hQ.measurableSet,
    ae_restrict_of_ae actualNormalProjection_ne_zero_ae] with z hpz hz hn
  let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart :=
    ⟨z,actualOffAxisSource_mem_of_normalProjection_ne_zero S.completion nu
      (S.atlas.charts s).chart z (hsub hz) hn⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hu : Tendsto (fun N => B ^ r *
      ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric (sequence (ns N))
          (nativeTranslatedCoverBase S side anchor c hc q₀ s z) -
        nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T
          (nativeTranslatedCoverBase S side anchor c hc q₀ s z)‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hpz).const_mul (B ^ r)
  apply squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hu
  have hb := hbound r side anchor c hc q₀ (sequence (ns N)-T) zz hz (hend zz hz) (ht zz hz)
  simpa only [actualTranslatedNormalTensor_sub,nativeTensorCoefficient,weightedTensor_sub,
    Pi.sub_apply] using hb

include hS ht in
/-- One finite constant, fixed before c and T, controls the new physical
coefficient carrier. In actual completion callers both measurability
facts are derived from the original realization and the preceding limit. -/
theorem actualTranslatedNormalTensor_compact_L2_bound (r : ℕ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (c : ℝ) (hc : 0 ≤ c) (T : CovariantTensor S.bundle r),
      AEStronglyMeasurable (actualTranslatedNormalTensor S side anchor c hc q₀ s T) (volume.restrict Q) →
      AEStronglyMeasurable (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T) S.measure →
      eLpNorm (actualTranslatedNormalTensor S side anchor c hc q₀ s T) 2 (volume.restrict Q) ≤
        C * eLpNorm (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T) 2 S.measure := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨B,hB,hpoint⟩ := actualTranslatedNormalTensor_new_coefficient_norm_bound S hS s Q hQ
  obtain ⟨L,hL,hmap⟩ := actualTranslatedNormalBase_map_le_uniform S hS
    side anchor q₀ s Q hQ hsub hend ht
  let A : NNReal := ⟨B ^ r,pow_nonneg hB.le _⟩
  let R : ℝ≥0∞ := L ^ (1 / (2 : ℝ≥0∞)).toReal
  have hR : R < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity) hL.ne
  refine ⟨(A : ℝ≥0∞) * R,ENNReal.mul_lt_top (by simp) hR,?_⟩
  intro c hc T hf hT
  let F := nativeTranslatedCoverBase S side anchor c hc q₀ s
  let N := nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T
  have hineq : ∀ᵐ z ∂volume.restrict Q,
      ‖actualTranslatedNormalTensor S side anchor c hc q₀ s T z‖₊ ≤ A * ‖(N ∘ F) z‖₊ := by
    filter_upwards [ae_restrict_mem hQ.measurableSet,
      ae_restrict_of_ae actualNormalProjection_ne_zero_ae] with z hz hn
    let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart :=
      ⟨z,actualOffAxisSource_mem_of_normalProjection_ne_zero S.completion nu
        (S.atlas.charts s).chart z (hsub hz) hn⟩
    exact_mod_cast hpoint r side anchor c hc q₀ T zz hz (hend zz hz) (ht zz hz)
  have hb := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul hf hineq 2
  have hb' : eLpNorm (actualTranslatedNormalTensor S side anchor c hc q₀ s T) 2 (volume.restrict Q) ≤
      (A : ℝ≥0∞) * eLpNorm (N ∘ F) 2 (volume.restrict Q) := by
    simpa only [ENNReal.smul_def,smul_eq_mul] using hb
  have hm := hT.mono_ac (Measure.absolutelyContinuous_of_le_smul (hmap c hc))
  rw [← eLpNorm_map_measure hm
    (actualTranslatedNormalBase_aemeasurable S side anchor q₀ s Q hQ hsub hend c hc)] at hb'
  have hN : eLpNorm N 2 ((volume.restrict Q).map F) ≤ R * eLpNorm N 2 S.measure := by
    simpa only [R,ENNReal.smul_def,smul_eq_mul] using
      (eLpNorm_le_of_measure_le_smul (f := N) (p := 2) (hmap c hc))
  exact hb'.trans ((mul_le_mul le_rfl hN bot_le bot_le).trans_eq (mul_assoc _ _ _).symm)

include hS ht in
/-- The original physical realization gives the SAME transported tensor
in compact normal L2, with a constant fixed before the outward shift and
before the completed physical tensor. No new norm bound is supplied. -/
theorem originalPhysical_translatedNormal_compact_L2_uniform (r k : ℕ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (c : ℝ) (hc : 0 ≤ c)
      (v : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint r k) (T : CovariantTensor S.bundle r),
      PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint r k (fun _ => 1) v T →
      MemLp (actualTranslatedNormalTensor S side anchor c hc q₀ s T) 2 (volume.restrict Q) ∧
      eLpNorm (actualTranslatedNormalTensor S side anchor c hc q₀ s T) 2 (volume.restrict Q) ≤
        C * ‖v.val‖ₑ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨C,hC,hbound⟩ := actualTranslatedNormalTensor_compact_L2_bound S hS
    side anchor q₀ s Q hQ hsub hend ht r
  refine ⟨C,hC,?_⟩
  intro c hc v T hT
  obtain ⟨b,hb⟩ := sobolev_core_sequence S r k v
  have hm := actualTranslatedNormalTensor_aestronglyMeasurable_of_limit S hS
    side anchor q₀ s Q hQ hsub hend ht c hc
    (fun N => (b N).val.val) T (fun N => (b N).val.property.1)
    (originalPhysical_core_zero_tendsto S r k v T hT b hb)
  have hphys := originalPhysical_coefficient_memLp_two S r k v T hT
  have hbnd := hbound c hc T hm hphys.aestronglyMeasurable
  have ha : nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T =ᵐ[S.measure]
      (v.val 0 : ASDGeometry.Complement S.completion → _) := by
    filter_upwards [hT] with q hq
    simpa only [nativeTensorCoefficient,zeroJet,one_smul] using hq
  have hn : eLpNorm (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T)
      2 S.measure ≤ ‖v.val‖ₑ := by
    rw [eLpNorm_congr_ae ha,← Lp.enorm_def]
    exact PiLp.enorm_apply_le v.val 0
  exact ⟨hbnd.trans_lt (ENNReal.mul_lt_top hC hphys),
    hbnd.trans (mul_le_mul le_rfl hn bot_le bot_le)⟩

include hS ht in
/-- Every given original smooth-core coefficient limit also converges
in the SAME transported normal tensor L2. The limit is never replaced
by a chart-dependent measurable representative. -/
theorem actualTranslatedNormalTensor_tendsto_eLpNorm
    (c : ℝ) (hc : 0 ≤ c) {r : ℕ}
    (sequence : ℕ → CovariantTensor S.bundle r) (T : CovariantTensor S.bundle r)
    (hs : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      ∀ N, SmoothTensor AdjointModel (sequence N))
    (hsLp : ∀ N, MemLp (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (sequence N)) 2 S.measure)
    (hTLp : MemLp (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T) 2 S.measure)
    (hconv : Tendsto (fun N => eLpNorm
      (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric (sequence N) -
        nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T) 2 S.measure)
      atTop (𝓝 0)) :
    Tendsto (fun N => eLpNorm
      (actualTranslatedNormalTensor S side anchor c hc q₀ s (sequence N) -
        actualTranslatedNormalTensor S side anchor c hc q₀ s T) 2 (volume.restrict Q))
      atTop (𝓝 0) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hm := actualTranslatedNormalTensor_aestronglyMeasurable_of_limit S hS
    side anchor q₀ s Q hQ hsub hend ht c hc sequence T hs hconv
  obtain ⟨C,hC,hbound⟩ := actualTranslatedNormalTensor_compact_L2_bound S hS
    side anchor q₀ s Q hQ hsub hend ht r
  have hbnd (N : ℕ) : eLpNorm
      (actualTranslatedNormalTensor S side anchor c hc q₀ s (sequence N) -
        actualTranslatedNormalTensor S side anchor c hc q₀ s T) 2 (volume.restrict Q) ≤
      C * eLpNorm
        (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric (sequence N) -
          nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T) 2 S.measure := by
    have hnormal := (actualTranslatedNormalTensor_smooth_aestronglyMeasurable S
      side anchor q₀ s Q hQ hsub hend c hc (sequence N) (hs N)).sub hm
    have hphysical := (hsLp N).aestronglyMeasurable.sub hTLp.aestronglyMeasurable
    rw [← actualTranslatedNormalTensor_sub] at hnormal ⊢
    have hcoefficient : nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (sequence N - T) = nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
          (sequence N) - nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T := by
      simp only [nativeTensorCoefficient,weightedTensor_sub]
    rw [← hcoefficient] at hphysical ⊢
    exact hbound c hc (sequence N - T) hnormal hphysical
  have hu : Tendsto (fun N => C * eLpNorm
      (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric (sequence N) -
        nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T) 2 S.measure)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hconv (Or.inr hC.ne)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => bot_le) hbnd

#print axioms actualTranslatedNormalTensor_smooth_aestronglyMeasurable
#print axioms actualTranslatedNormalTensor_aestronglyMeasurable_of_limit
#print axioms actualTranslatedNormalTensor_compact_L2_bound
#print axioms originalPhysical_translatedNormal_compact_L2_uniform
#print axioms actualTranslatedNormalTensor_tendsto_eLpNorm

end KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalCoreLimit
end
