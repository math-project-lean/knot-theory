import KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricGram
import KnotHolonomy.ContractRevision20261020.NativeMetricPullbackTensorNorm
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverAlmostEverywhere
import KnotHolonomy.ContractRevision20261020.NativeReferenceCoverEnergy
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! An original orbifold tensor has a scalar energy on the entire SAME
cover, defined from its actual smooth tensor lift and the inverse of
the actual covering metric. All covariant slots and the fiber use the
single original witness. The scalar agrees with the physical intrinsic
norm on the original off-axis source and is smooth through the axis. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalCoverScalarEnergy
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open NativeNormalCoverMetricGram NativeNormalCoverMetricRegularity
open NativeMetricPullbackTensorNorm NativeNormalCoverAlmostEverywhere
open NativeReferenceCoverEnergy

/-- Fixed evaluation of a genuine covering tensor, as one continuous
linear map on the original multilinear-map space. -/
def actualCoverTensorEvaluation {p : ℕ} (v : Fin p → Model 4) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel
      →L[ℝ] ASDAdjoint.AdjointModel where
  toFun C := C v
  map_add' C D := by simp only [ContinuousMultilinearMap.add_apply]
  map_smul' c C := by simp only [ContinuousMultilinearMap.smul_apply,RingHom.id_apply]
  cont := continuous_eval_const v

def actualCoverTensorEnergy {p : ℕ} (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4)
      ASDAdjoint.AdjointModel) (z : Model 4) : ℝ :=
  ∑ i : Fin p → Fin 4, ∑ k : Fin p → Fin 4,
    (∏ j : Fin p, (actualCoverMetricGram nu b a z)⁻¹ (i j) (k j)) *
      ⟪f z (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (i j)),
        f z (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (k j))⟫_ℝ

theorem actualCoverTensorEnergy_contDiffOn {p : ℕ} (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4)
      ASDAdjoint.AdjointModel) (U : Set (Model 4)) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (actualCoverTensorEnergy nu b a f) U := by
  letI : NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4)
      ASDAdjoint.AdjointModel) := ContinuousMultilinearMap.normedAddCommGroup
  letI : NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4)
      ASDAdjoint.AdjointModel) := ContinuousMultilinearMap.normedSpace
  have hEval (v : Fin p → Model 4) : ContDiffOn ℝ ∞ (fun z => f z v) U := by
    let L : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel
        →L[ℝ] ASDAdjoint.AdjointModel := actualCoverTensorEvaluation v
    have hL : ContDiff ℝ ∞ L := L.contDiff
    exact hL.comp_contDiffOn hf
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro k _
  have hG : ContDiffOn ℝ ∞
      (fun z => ∏ j : Fin p, (actualCoverMetricGram nu b a z)⁻¹ (i j) (k j)) U := by
    apply contDiffOn_prod
    intro j _
    exact (actualCoverInverseMetric_coefficient_contDiff nu b a ha (i j) (k j)).contDiffOn
  have hi := hEval (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (i j))
  have hk := hEval (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (k j))
  exact hG.mul (hi.inner ℝ hk)

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

include hS in
/-- The exact physical intrinsic norm uses the SAME tensor, the SAME
cover differential in every slot, and the SAME original fiber isometry. -/
theorem actualCoverTensorEnergy_eq_physical {p : ℕ} (s : Completion.Surface d) :
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle p)
      (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4)
        ASDAdjoint.AdjointModel),
      (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
        (v : Fin p → Model 4), f z.val v = (S.atlas.charts s).fiberIsometry z
          (T (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)
            (fun j => ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z (v j)))) →
      ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
        actualCoverTensorEnergy nu (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s) f z.val =
        ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
          ASDDomains.coefficientBasis (fun _ => 1) T
          (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)‖^2 := by
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro T f hf z
  let q := ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z
  let L := (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z).toLinearMap
  have hL : Bijective L := actualMetricPullback_bijective_of_positive
    S.metricData.metric q L (by
      intro v hv
      change 0 < S.metricData.metric.tensor
        (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)
        (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z v)
        (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z v)
      rw [actualAtlasCover_metric S hS]
      exact actualCoverMetricTensor_positive nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) z.val v hv)
  have hGram : actualTangentPullbackGram S.metricData.metric q L =
      actualCoverMetricGram nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) z.val := by
    ext i j
    exact actualAtlasCover_metric S hS s z _ _
  have h := actualWeightedTensor_norm_sq_of_pullback S.metricData.metric q
    ASDAdjoint.AdjointModel ASDDomains.coefficientBasis T L hL
    ((S.atlas.charts s).fiberIsometry z) (f z.val) (hf z)
  rw [hGram] at h
  exact h.symm

include hS in
theorem actualCoverTensorEnergy_nonneg {p : ℕ} (s : Completion.Surface d) :
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle p)
      (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4)
        ASDAdjoint.AdjointModel),
      ContDiffOn ℝ ∞ f (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) →
      (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
        (v : Fin p → Model 4), f z.val v = (S.atlas.charts s).fiberIsometry z
          (T (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)
            (fun j => ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z (v j)))) →
      ∀ z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart,
        0 ≤ actualCoverTensorEnergy nu (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s) f z := by
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro T f hfs hf
  apply actualCover_continuous_nonneg_of_offAxis S.completion nu (S.atlas.charts s).chart
  · exact (actualCoverTensorEnergy_contDiffOn nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hS.metric.2.1.2.1 s) f _ hfs).continuousOn
  · intro z
    rw [actualCoverTensorEnergy_eq_physical S hS s T f hf z]
    exact sq_nonneg _

#print axioms actualCoverTensorEnergy_contDiffOn
#print axioms actualCoverTensorEnergy_eq_physical
#print axioms actualCoverTensorEnergy_nonneg

end KnotHolonomy.ContractRevision20261020.NativeNormalCoverScalarEnergy
