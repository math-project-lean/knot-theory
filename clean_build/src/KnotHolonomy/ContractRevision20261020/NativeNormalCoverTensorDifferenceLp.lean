import KnotHolonomy.ContractRevision20261020.NativeNormalCoverTensorLp
import KnotHolonomy.ContractRevision20261020.NativeRegularizedNormLimit
import KnotHolonomy.ContractRevision20261020.PositiveWeightTensorCoefficientAlgebra

/-! The quantitative estimate for the literal difference of two
original smooth tensors and their own SAME chart lifts. The physical
right hand side is their original global weighted-array difference.
Its scalar measurability is proved from actual tensor smoothness; no
preferred-frame selector measurability is introduced. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalCoverTensorDifferenceLp
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open NativeNormalCoverTensorLp NativeRegularizedNormLimit NativeMetricCoordinates

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

private theorem actualSmoothTensor_sub {p : ℕ} :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (T R : CovariantTensor S.bundle p), SmoothTensor AdjointModel T → SmoothTensor AdjointModel R →
      SmoothTensor AdjointModel (T-R) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro T R hT hR q index
  apply ((hT q index).sub (hR q index)).congr
  intro z hz
  simp only [Pi.sub_apply,ContinuousMultilinearMap.sub_apply]
  exact ((trivializationAt AdjointModel (Fiber S.bundle) q).toPretrivialization.linear ℝ hz.2).map_sub _ _

include hS in
theorem actualNormalCoverTensor_compact_difference_L2_bound
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (p : ℕ) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    letI : NormedAddCommGroup
        (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
      ContinuousMultilinearMap.normedAddCommGroup
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (T R : CovariantTensor S.bundle p),
      SmoothTensor AdjointModel T → SmoothTensor AdjointModel R →
      ∀ (f g : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel),
      ContDiffOn ℝ ∞ f (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) →
      ContDiffOn ℝ ∞ g (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) →
      (∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
        (v : Fin p → Model 4), f z.val v = (S.atlas.charts s).fiberIsometry z
          (T (coverPoint nu (S.atlas.charts s).chart z)
            (fun j => coverTangent nu (S.atlas.charts s).chart z (v j)))) →
      (∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
        (v : Fin p → Model 4), g z.val v = (S.atlas.charts s).fiberIsometry z
          (R (coverPoint nu (S.atlas.charts s).chart z)
            (fun j => coverTangent nu (S.atlas.charts s).chart z (v j)))) →
      eLpNorm (f-g) 2 (volume.restrict P) ≤ C *
        eLpNorm (fun q => ‖weightedTensor AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) T q - weightedTensor AdjointModel S.metricData.metric ASDDomains.coefficientBasis
          (fun _ => 1) R q‖) 2 S.measure := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  obtain ⟨C,hC,hbound⟩ := actualNormalCoverTensor_compact_L2_bound S hS q₀ s P hP hsub p
  refine ⟨C,hC,?_⟩
  intro T R hT hR f g hf hg heqf heqg
  have hsm := actualSmoothTensor_sub S T R hT hR
  have hn := actualAdjointTensorNorm_continuous S.bundle S.adjoint S.metricData.metric
    ASDDomains.coefficientBasis (T-R) hsm
  have heq : ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (v : Fin p → Model 4), (f-g) z.val v = (S.atlas.charts s).fiberIsometry z
        ((T-R) (coverPoint nu (S.atlas.charts s).chart z)
          (fun j => coverTangent nu (S.atlas.charts s).chart z (v j))) := by
    intro z v
    simp only [Pi.sub_apply,ContinuousMultilinearMap.sub_apply,heqf z v,heqg z v,map_sub]
  have h := hbound (T-R) (f-g) (hf.sub hg) heq hn.aestronglyMeasurable
  have hglobal := h.trans (mul_le_mul' le_rfl (eLpNorm_mono_measure _ Measure.restrict_le_self))
  simpa only [actualWeightedTensor_sub,Pi.sub_apply] using hglobal

#print axioms actualNormalCoverTensor_compact_difference_L2_bound

end KnotHolonomy.ContractRevision20261020.NativeNormalCoverTensorDifferenceLp
