import KnotHolonomy.FullContracts20261013.ASDDomains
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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDAdjointReselectionPreservesWeightedTensorDistances

universe u

/-- Changing the adjoint bundle charts preserves the literal weighted coefficient
norms and distances of the same physical tensors, pointwise and in L². -/
theorem the_same_physical_weighted_tensor_keeps_its_pointwise_and_lp_distances :
    ∀ {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
      (E : FramedSU2Bundle.{u} disk G) (J₀ J₁ : ASDAdjoint.Geometry E),
      letI := G.ambientCharts
      letI := G.ambientManifold
      let P := ASDGeometry.Complement G
      letI : MeasurableSpace P := borel P
      ∀ (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (p : ℕ) (φ : P → ℝ),
        let read (J : ASDAdjoint.Geometry E)
            (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) :=
          letI := J.fiberBundle
          letI := J.vectorBundle
          letI := J.smoothBundle
          CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
            ASDDomains.coefficientBasis φ T
        ∀ T U : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p,
          (∀ q, ‖read J₀ T q‖ = ‖read J₁ T q‖) ∧
          (∀ q, dist (read J₀ T q) (read J₀ U q) =
            dist (read J₁ T q) (read J₁ U q)) ∧
          (MemLp (read J₀ T) 2 μ → AEStronglyMeasurable (read J₁ T) μ →
            MemLp (read J₁ T) 2 μ) ∧
          ∀ (hT₀ : MemLp (read J₀ T) 2 μ) (hU₀ : MemLp (read J₀ U) 2 μ)
            (hT₁ : MemLp (read J₁ T) 2 μ) (hU₁ : MemLp (read J₁ U) 2 μ),
            dist (hT₀.toLp (read J₀ T)) (hU₀.toLp (read J₀ U)) =
              dist (hT₁.toLp (read J₁ T)) (hU₁.toLp (read J₁ U)) := by
  intro K disk G E J₀ J₁
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro P
  letI : MeasurableSpace P := borel P
  intro g μ p φ
  let original (J : ASDAdjoint.Geometry E) (q : P) :=
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    originalTensorReadout (V := ASDAdjoint.Fiber E) (p := p)
      ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis
  intro read T U
  have read_eq (J : ASDAdjoint.Geometry E)
      (S : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (q : P) :
      read J S q = φ q • original J q (S q) := by
    ext i
    rfl
  -- The same tangent basis and the same pointwise fiber norm appear for both geometries.
  have original_norm_sq (J : ASDAdjoint.Geometry E)
      (S : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (q : P) :
      ‖original J q (S q)‖ ^ 2 =
        ∑ a : Fin p → Fin 4, ‖physicalTensor g q (S q)
          (fun j => originalMetricONB g q (a j))‖ ^ 2 := by
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    exact originalTensorReadout_norm_sq (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel
      g q ASDDomains.coefficientBasis (originalMetricONB g q) (S q)
  have read_norm (S : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (q : P) : ‖read J₀ S q‖ = ‖read J₁ S q‖ := by
    rw [read_eq, read_eq, norm_smul, norm_smul]
    congr 1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((original_norm_sq J₀ S q).trans (original_norm_sq J₁ S q).symm)
  have read_sub (J : ASDAdjoint.Geometry E) (q : P) :
      read J T q - read J U q = read J (T - U) q := by
    simp only [read_eq, ← smul_sub, ← map_sub, Pi.sub_apply]
  have read_sub_norm (q : P) :
      ‖read J₀ T q - read J₀ U q‖ = ‖read J₁ T q - read J₁ U q‖ := by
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

#print axioms the_same_physical_weighted_tensor_keeps_its_pointwise_and_lp_distances

end KnotHolonomy.ProofExecution20261113.OriginalASDAdjointReselectionPreservesWeightedTensorDistances
