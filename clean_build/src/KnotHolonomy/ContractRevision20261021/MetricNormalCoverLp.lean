import KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverTensorLp

/-! Quantitative control of the SAME actual normal-cover tensor lift,
including rough weak tensors. The measurable full-cover lift is controlled
by the NEW metric coordinate vector. No original selected-vector
measurability, eLpNorm equality, or smoothness of the rough lift is assumed.

This is a local estimate. Its lift measurability must be derived from the
actual weak tensor's local coefficients before use in a density proof; it
is not an added Raw premise or a substitute for that density proof. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261021.MetricNormalCoverLp
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverCompactLp
open KnotHolonomy.ContractRevision20261020.NativeNormalComplementChart

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS in
/-- The accepted intrinsic pointwise estimate, expressed in the E21
coefficient vector. This rewrite is scalar and pointwise only. -/
theorem actualNormalCoverTensor_compact_norm_bound
    (s : Completion.Surface d) (P : Set (Model 4)) (hP : IsCompact P) (p : ℕ) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ B : ℝ, 0 < B ∧ ∀ (T : CovariantTensor S.bundle p)
      (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel),
      (∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
        (v : Fin p → Model 4), f z.val v = (S.atlas.charts s).fiberIsometry z
          (T (coverPoint nu (S.atlas.charts s).chart z)
            (fun j => coverTangent nu (S.atlas.charts s).chart z (v j)))) →
      ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ P → ‖f z.val‖ ≤ B *
        ‖weightedTensor AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) T (coverPoint nu (S.atlas.charts s).chart z)‖ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨B,hB,hbound⟩ :=
    KnotHolonomy.ContractRevision20261020.NativeNormalCoverTensorLp.actualNormalCoverTensor_compact_norm_bound
      S hS s P hP p
  refine ⟨B,hB,?_⟩
  intro T f heq z hz
  have h := hbound T f heq z hz
  rw [← weightedTensor_norm_eq_original AdjointModel S.metricData.metric
    ASDDomains.coefficientBasis (fun _ => 1) T
    (coverPoint nu (S.atlas.charts s).chart z)] at h
  exact h

include hS in
/-- A full-cover measurable rough lift has its compact L² norm bounded
by the E21 physical coefficient vector on the exact projected set. -/
theorem actualNormalCoverTensor_compact_L2_bound
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (p : ℕ) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    letI : NormedAddCommGroup
        (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
      ContinuousMultilinearMap.normedAddCommGroup
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (T : CovariantTensor S.bundle p)
      (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel),
      AEStronglyMeasurable f (volume.restrict P) →
      (∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
        (v : Fin p → Model 4), f z.val v = (S.atlas.charts s).fiberIsometry z
          (T (coverPoint nu (S.atlas.charts s).chart z)
            (fun j => coverTangent nu (S.atlas.charts s).chart z (v j)))) →
      AEStronglyMeasurable (weightedTensor AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1) T)
        (S.measure.restrict (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀ ''
          actualCompactNormalCoordinates S.completion nu (S.atlas.charts s).chart q₀ P)) →
      eLpNorm f 2 (volume.restrict P) ≤ C *
        eLpNorm (weightedTensor AdjointModel S.metricData.metric
          ASDDomains.coefficientBasis (fun _ => 1) T) 2
          (S.measure.restrict (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀ ''
            actualCompactNormalCoordinates S.completion nu (S.atlas.charts s).chart q₀ P)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  obtain ⟨B,hB,hpoint⟩ := actualNormalCoverTensor_compact_norm_bound S hS s P hP p
  have hchart := hS.atlasReduction.1 s
  have hsub' : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.metricData.normalCharts s) := by
    simpa only [hchart] using hsub
  obtain ⟨c,hc,hLp⟩ := actualNormalCover_fullCompact_eLpNorm_bound
    (W := ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (V := EuclideanSpace ℝ ((Fin p → Fin 4) × Fin ASDDomains.coefficientDimension))
    S.completion nu hS.metric.1 S.metricData hS.metric.2.1 S.measure hS.volume q₀ s P hP hsub'
  rw [← hchart] at hLp
  let R : ℝ≥0∞ := ENNReal.ofReal c ^ (1 / (2 : ℝ≥0∞).toReal)
  have hR : 0 < R := ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hc) ENNReal.ofReal_ne_top
  refine ⟨R⁻¹ * ‖B‖ₑ,ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hR) (by simp),?_⟩
  intro T f hf heq hN
  have h := hLp 2 (by norm_num) (by norm_num) f hf
    (B • weightedTensor AdjointModel S.metricData.metric ASDDomains.coefficientBasis
      (fun _ => 1) T) (hN.const_smul B) (by
        intro z hz
        simpa only [Pi.smul_apply,norm_smul,Real.norm_of_nonneg hB.le] using
          hpoint T f heq z hz)
  rw [eLpNorm_const_smul] at h
  simpa only [R,mul_assoc] using h

include hS in
/-- Finite new global energy and separately derived lift measurability
supply actual full-cover L² membership, without smoothness of the lift. -/
theorem actualNormalCoverTensor_compact_memLp
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (p : ℕ) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    letI : NormedAddCommGroup
        (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
      ContinuousMultilinearMap.normedAddCommGroup
    ∀ (T : CovariantTensor S.bundle p)
      (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel),
      AEStronglyMeasurable f (volume.restrict P) →
      (∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
        (v : Fin p → Model 4), f z.val v = (S.atlas.charts s).fiberIsometry z
          (T (coverPoint nu (S.atlas.charts s).chart z)
            (fun j => coverTangent nu (S.atlas.charts s).chart z (v j)))) →
      MemLp (weightedTensor AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1) T) 2 S.measure →
      MemLp f 2 (volume.restrict P) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  intro T f hf heq hT
  obtain ⟨C,hC,hbound⟩ := actualNormalCoverTensor_compact_L2_bound S hS q₀ s P hP hsub p
  have h := hbound T f hf heq hT.aestronglyMeasurable.restrict
  have hglobal := h.trans (_root_.mul_le_mul_right
    (eLpNorm_mono_measure _ Measure.restrict_le_self) C)
  change eLpNorm f 2 (volume.restrict P) < ⊤
  exact hglobal.trans_lt (ENNReal.mul_lt_top hC hT)

#print axioms actualNormalCoverTensor_compact_norm_bound
#print axioms actualNormalCoverTensor_compact_L2_bound
#print axioms actualNormalCoverTensor_compact_memLp
end KnotHolonomy.ContractRevision20261021.MetricNormalCoverLp
