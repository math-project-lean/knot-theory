import KnotHolonomy.ContractRevision20261020.NativeNormalCoverScalarGradient
import KnotHolonomy.ContractRevision20261020.NativeTensorKato

/-! Compact normal-cover derivatives of the actual regularized tensor
norm are controlled by the SAME original first covariant tensor. The
constant precedes the tensor and the regularization parameter. Only
the original tensor's full-cover scalar extension is needed; no lift
or additional regularity of the first tensor is assumed. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalCoverKato
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open NativeCovariantCalculus NativeNormalCoverScalarGradient

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

include hS in
theorem actualCover_regularizedNorm_compact_gradient_sq_bound
    (s : Completion.Surface d) (P : Set (Model 4)) (hP : IsCompact P) :
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ B : ℝ, 0 < B ∧ ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p)
      (hT : SmoothTensor ASDAdjoint.AdjointModel T) (epsilon : ℝ), 0 < epsilon →
      ∀ (F : Model 4 → ℝ),
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
        F z.val = nativeTensorRegularizedNorm S.bundle S.adjoint S.metricData.metric
          ASDDomains.coefficientBasis epsilon T
          (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)) →
      ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
        z.val ∈ P → ‖fderiv ℝ F z.val‖^2 ≤ B *
          ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
            (fun _ => 1) (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val T hT) (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)‖^2 := by
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨B,hB,hbound⟩ := actualCover_scalarExtension_compact_gradient_bound S hS s P hP
  refine ⟨B,hB,?_⟩
  intro p T hT epsilon hepsilon F hF z hz
  have hphi := ((nativeTensorRegularizedNorm_contMDiff S.bundle S.adjoint S.metricData.metric
    ASDDomains.coefficientBasis epsilon hepsilon T hT)
      (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)).mdifferentiableAt (by simp)
  have hcover := hbound _ F hF z hz hphi
  have hk := nativeTensorRegularizedNorm_metric_gradient_sq_bound S.bundle S.adjoint
    S.metricData.metric ASDDomains.coefficientBasis S.reference S.nativeAdjoint
    epsilon hepsilon T hT (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)
  exact hcover.trans (mul_le_mul_of_nonneg_left hk hB.le)

include hS in
/-- The finite coefficient is now in the form consumed by actual L2
norm comparison, uniformly for every rank and every positive epsilon. -/
theorem actualCover_regularizedNorm_compact_gradient_bound
    (s : Completion.Surface d) (P : Set (Model 4)) (hP : IsCompact P) :
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ B : ℝ, 0 < B ∧ ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p)
      (hT : SmoothTensor ASDAdjoint.AdjointModel T) (epsilon : ℝ), 0 < epsilon →
      ∀ (F : Model 4 → ℝ),
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
        F z.val = nativeTensorRegularizedNorm S.bundle S.adjoint S.metricData.metric
          ASDDomains.coefficientBasis epsilon T
          (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)) →
      ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
        z.val ∈ P → ‖fderiv ℝ F z.val‖ ≤ B *
          ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis
            (fun _ => 1) (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val T hT) (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)‖ := by
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨B,hB,hbound⟩ := actualCover_regularizedNorm_compact_gradient_sq_bound S hS s P hP
  refine ⟨Real.sqrt B,Real.sqrt_pos.mpr hB,?_⟩
  intro p T hT epsilon hepsilon F hF z hz
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt hB.le]
  exact hbound p T hT epsilon hepsilon F hF z hz

#print axioms actualCover_regularizedNorm_compact_gradient_sq_bound
#print axioms actualCover_regularizedNorm_compact_gradient_bound

end KnotHolonomy.ContractRevision20261020.NativeNormalCoverKato
