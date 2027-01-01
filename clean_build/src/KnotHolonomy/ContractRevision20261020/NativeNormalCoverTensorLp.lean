import KnotHolonomy.ContractRevision20261020.NativeMetricPullbackTensorUpperBound
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricGram
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverCompactLp
import KnotHolonomy.ContractRevision20261020.NativeReferenceCoverEnergy
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! Operator-norm L2 estimates for the SAME original tensor lift on
compact full covering sets, including the axis. All constants depend
only on the original geometry, the rank, and the compact set. The
physical right hand side is the scalar norm of the original weighted
tensor, so no measurability of an arbitrary preferred-frame array is
assumed. These estimates also apply to the literal differences of two
original tensors and their corresponding lifts. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalCoverTensorLp
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open NativeMetricPullbackTensorUpperBound NativeNormalCoverMetricGram
open NativeNormalCoverMetricRegularity NativeReferenceCoverEnergy
open NativeNormalCoverCompactLp NativeNormalComplementChart

private theorem pairing_le_opNorm_mul_sq
    (A : Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ) (B : ℝ) (hB : ‖A‖ ≤ B) (v : Model 4) :
    A v v ≤ B * ‖v‖ ^ 2 := by
  calc
    A v v ≤ ‖A v v‖ := le_abs_self _
    _ ≤ ‖A v‖ * ‖v‖ := (A v).le_opNorm v
    _ ≤ (‖A‖ * ‖v‖) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (A.le_opNorm v) (norm_nonneg _)
    _ ≤ (B * ‖v‖) * ‖v‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hB (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS in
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
  obtain ⟨A,hA,hbound⟩ := actualCoverMetricTensor_compact_opNorm_bound nu
    (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s)
    (hS.metric.2.1.2.1 s) P hP
  refine ⟨(4 : ℝ) ^ p * (Real.sqrt A) ^ p,
    mul_pos (pow_pos (by norm_num) _) (pow_pos (Real.sqrt_pos.mpr hA) _),?_⟩
  intro T f heq z hz
  apply actualTensorPullback_opNorm_le AdjointModel S.metricData.metric
    ASDDomains.coefficientBasis T (coverPoint nu (S.atlas.charts s).chart z)
    (coverTangent nu (S.atlas.charts s).chart z).toLinearMap
    ((S.atlas.charts s).fiberIsometry z) (f z.val) (heq z) A hA.le
  intro v
  change S.metricData.metric.tensor (coverPoint nu (S.atlas.charts s).chart z)
    (coverTangent nu (S.atlas.charts s).chart z v)
    (coverTangent nu (S.atlas.charts s).chart z v) ≤ A * ‖v‖ ^ 2
  rw [actualAtlasCover_metric S hS]
  exact pairing_le_opNorm_mul_sq _ A (hbound z.val hz) v

include hS in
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
      ContDiffOn ℝ ∞ f (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) →
      (∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
        (v : Fin p → Model 4), f z.val v = (S.atlas.charts s).fiberIsometry z
          (T (coverPoint nu (S.atlas.charts s).chart z)
            (fun j => coverTangent nu (S.atlas.charts s).chart z (v j)))) →
      AEStronglyMeasurable (fun q => ‖weightedTensor AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1) T q‖)
        (S.measure.restrict (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀ ''
          actualCompactNormalCoordinates S.completion nu (S.atlas.charts s).chart q₀ P)) →
      eLpNorm f 2 (volume.restrict P) ≤ C *
        eLpNorm (fun q => ‖weightedTensor AdjointModel S.metricData.metric
          ASDDomains.coefficientBasis (fun _ => 1) T q‖) 2
          (S.measure.restrict (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀ ''
            actualCompactNormalCoordinates S.completion nu (S.atlas.charts s).chart q₀ P)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  letI : NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  obtain ⟨B,hB,hpoint⟩ := actualNormalCoverTensor_compact_norm_bound S hS s P hP p
  have hchart := hS.atlasReduction.1 s
  have hsub' : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.metricData.normalCharts s) := by
    simpa only [hchart] using hsub
  obtain ⟨c,hc,hLp⟩ := actualNormalCover_fullCompact_eLpNorm_bound
    (W := ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) (V := ℝ)
    S.completion nu hS.metric.1 S.metricData hS.metric.2.1 S.measure hS.volume q₀ s P hP hsub'
  rw [← hchart] at hLp
  let R : ℝ≥0∞ := ENNReal.ofReal c ^ (1 / (2 : ℝ≥0∞).toReal)
  have hR : 0 < R := ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hc) ENNReal.ofReal_ne_top
  refine ⟨R⁻¹ * ‖B‖ₑ,ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hR) (by simp),?_⟩
  intro T f hf heq hN
  have hfm : AEStronglyMeasurable f (volume.restrict P) :=
    (hf.continuousOn.mono hsub).aestronglyMeasurable hP.measurableSet
  have h := hLp 2 (by norm_num) (by norm_num) f hfm
    (B • (fun q => ‖weightedTensor AdjointModel S.metricData.metric
      ASDDomains.coefficientBasis (fun _ => 1) T q‖)) (hN.const_smul B) (by
        intro z hz
        simpa only [Pi.smul_apply,norm_smul,Real.norm_of_nonneg hB.le,norm_norm] using
          hpoint T f heq z hz)
  rw [eLpNorm_const_smul] at h
  simpa only [R,mul_assoc] using h

#print axioms actualNormalCoverTensor_compact_norm_bound
#print axioms actualNormalCoverTensor_compact_L2_bound

end KnotHolonomy.ContractRevision20261020.NativeNormalCoverTensorLp
