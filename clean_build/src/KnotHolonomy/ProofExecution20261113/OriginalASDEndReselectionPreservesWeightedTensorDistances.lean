import KnotHolonomy.FullContracts20261013.ASDWeightedGauge
import KnotHolonomy.ProofExecution20261113.CFCMetricReadout

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false

open Bundle Manifold MeasureTheory
open scoped BigOperators Manifold ContDiff InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113.CFCMetricReadout
open KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric.PhysicalTangent

namespace KnotHolonomy.ProofExecution20261113.OriginalASDEndReselectionPreservesWeightedTensorDistances

universe u

/-- Changing the endomorphism bundle charts preserves the literal weighted coefficient
norms and distances of the same physical tensors, pointwise and in L². -/
theorem the_same_physical_weighted_end_tensor_keeps_its_pointwise_and_lp_distances :
    ∀ {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
      (E : FramedSU2Bundle.{u} disk G) (H₀ H₁ : ASDWeightedGauge.EndGeometry E),
      letI := G.ambientCharts
      letI := G.ambientManifold
      let P := ASDGeometry.Complement G
      letI : MeasurableSpace P := borel P
      ∀ (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (p : ℕ) (φ : P → ℝ),
        let read (H : ASDWeightedGauge.EndGeometry E)
            (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p) :=
          letI := H.fiberBundle
          letI := H.vectorBundle
          letI := H.smoothBundle
          CovariantWeakSobolev.weightedTensor ASDWeightedGauge.EndModel g
            ASDWeightedGauge.endCoefficientBasis φ T
        ∀ T U : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p,
          (∀ q, ‖read H₀ T q‖ = ‖read H₁ T q‖) ∧
          (∀ q, dist (read H₀ T q) (read H₀ U q) =
            dist (read H₁ T q) (read H₁ U q)) ∧
          (MemLp (read H₀ T) 2 μ → AEStronglyMeasurable (read H₁ T) μ →
            MemLp (read H₁ T) 2 μ) ∧
          ∀ (hT₀ : MemLp (read H₀ T) 2 μ) (hU₀ : MemLp (read H₀ U) 2 μ)
            (hT₁ : MemLp (read H₁ T) 2 μ) (hU₁ : MemLp (read H₁ U) 2 μ),
            dist (hT₀.toLp (read H₀ T)) (hU₀.toLp (read H₀ U)) =
              dist (hT₁.toLp (read H₁ T)) (hU₁.toLp (read H₁ U)) := by
  intro K disk G E H₀ H₁
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro P
  letI : MeasurableSpace P := borel P
  intro g μ p φ
  let original (H : ASDWeightedGauge.EndGeometry E) (q : P) :=
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    originalTensorReadout (V := ASDWeightedGauge.EndFiber E) (p := p)
      ASDWeightedGauge.EndModel g q ASDWeightedGauge.endCoefficientBasis
  intro read T U
  have read_eq (H : ASDWeightedGauge.EndGeometry E)
      (S : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p) (q : P) :
      read H S q = φ q • original H q (S q) := by
    ext i
    rfl
  -- The same tangent basis and the same pointwise fiber norm appear for both geometries.
  have original_norm_sq (H : ASDWeightedGauge.EndGeometry E)
      (S : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p) (q : P) :
      ‖original H q (S q)‖ ^ 2 =
        ∑ a : Fin p → Fin 4, ‖physicalTensor g q (S q)
          (fun j => originalMetricONB g q (a j))‖ ^ 2 := by
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    exact originalTensorReadout_norm_sq (V := ASDWeightedGauge.EndFiber E) ASDWeightedGauge.EndModel
      g q ASDWeightedGauge.endCoefficientBasis (originalMetricONB g q) (S q)
  have read_norm (S : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p)
      (q : P) : ‖read H₀ S q‖ = ‖read H₁ S q‖ := by
    rw [read_eq, read_eq, norm_smul, norm_smul]
    congr 1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((original_norm_sq H₀ S q).trans (original_norm_sq H₁ S q).symm)
  have read_sub (H : ASDWeightedGauge.EndGeometry E) (q : P) :
      read H T q - read H U q = read H (T - U) q := by
    simp only [read_eq, ← smul_sub, ← map_sub, Pi.sub_apply]
  have read_sub_norm (q : P) :
      ‖read H₀ T q - read H₀ U q‖ = ‖read H₁ T q - read H₁ U q‖ := by
    rw [read_sub, read_sub]
    exact read_norm (T - U) q
  refine ⟨read_norm T, fun q => ?_, ?_, ?_⟩
  · simpa only [dist_eq_norm] using read_sub_norm q
  · intro hT₀ hMeas
    exact hT₀.congr_norm hMeas (Filter.Eventually.of_forall (read_norm T))
  · intro hT₀ hU₀ hT₁ hU₁
    simp only [dist_eq_norm]
    rw [← MemLp.toLp_sub hT₀ hU₀, ← MemLp.toLp_sub hT₁ hU₁,
      MeasureTheory.Lp.norm_toLp, MeasureTheory.Lp.norm_toLp]
    congr 1
    exact eLpNorm_congr_norm_ae (hT₀.sub hU₀).aestronglyMeasurable
      (hT₁.sub hU₁).aestronglyMeasurable (Filter.Eventually.of_forall read_sub_norm)

#print axioms the_same_physical_weighted_end_tensor_keeps_its_pointwise_and_lp_distances

end KnotHolonomy.ProofExecution20261113.OriginalASDEndReselectionPreservesWeightedTensorDistances
