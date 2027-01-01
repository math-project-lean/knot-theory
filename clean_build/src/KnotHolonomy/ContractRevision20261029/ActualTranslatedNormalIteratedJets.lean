import KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalTensorJet
import KnotHolonomy.ContractRevision20261020.NativeOriginalOrbifoldJetPropagation

/-!
Iteration uses one fixed normal reference connection and metric, one
actual translated parameter map, and the SAME recursively determined
original native tensor jets. Only the genuine off-axis tail is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalIteratedJets
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndPhysicalInverse
open NativeOrbifoldBaseDifferential NativeTranslatedCoverGradient NativeCovariantCalculus
open NativeCoverCoefficientCurvature NativeRiemannianParameterGram NativeNormalCoverCovariantTensor
open NativeModelCovariantTensor NativeOriginalOrbifoldJetPropagation
open ActualTranslatedNormalTensorJet

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

theorem actualReferenceCoverCovariantTensor_eventuallyEq (hS : S.GeometryConditions) {p : ℕ}
    (s : Completion.Surface d)
    (a b : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (z : Model 4) (h : a =ᶠ[𝓝 z] b) :
    actualReferenceCoverCovariantTensor S hS s a =ᶠ[𝓝 z]
      actualReferenceCoverCovariantTensor S hS s b := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  unfold actualReferenceCoverCovariantTensor actualModelCovariantTensor actualModelCovariantCoefficient
  rw [hy.fderiv_eq,hy.eq_of_nhds]

private theorem actualNormalTail_eventually
    (side : Bool) (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val) :
    ∀ᶠ y in 𝓝 z.val, ∃ hy : y ∈ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      (coverPoint nu (S.atlas.charts s).chart ⟨y,hy⟩).val ∈ actualEndOpen S.completion side ∧
      1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart ⟨y,hy⟩).val := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let C := S.atlas.charts s
  let q := coverPoint nu C.chart z
  let f := coverBaseExtension S.bundle C q
  have hf : ContinuousAt f z.val := (coverBaseExtension_contMDiffAt S.bundle C q z).continuousAt
  have hfz : f z.val = q := coverBaseExtension_apply S.bundle C q z
  have hval : ContinuousAt (fun y => (f y).val) z.val := continuous_subtype_val.continuousAt.comp hf
  have hend' : (f z.val).val ∈ actualEndOpen S.completion side := by rw [hfz]; exact hend
  have ht' : 1 < actualAttachedTime d (f z.val).val := by rw [hfz]; exact ht
  filter_upwards [C.offAxis_open.mem_nhds z.property,
    hval.eventually ((actualEndOpen S.completion side).isOpen.mem_nhds hend'),
    ((actualAttachedTime_continuous d).continuousAt.comp hval).eventually (Ioi_mem_nhds ht')]
    with y hy he htime
  refine ⟨hy,?_⟩
  have hfy : f y = coverPoint nu C.chart ⟨y,hy⟩ := coverBaseExtension_apply S.bundle C q ⟨y,hy⟩
  change (f y).val ∈ actualEndOpen S.completion side at he
  change 1 < actualAttachedTime d (f y).val at htime
  rw [hfy] at he htime
  exact ⟨he,htime⟩

theorem actualTranslatedNormalTensor_covariant_germ (hS : S.GeometryConditions) {p : ℕ}
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d) (T : CovariantTensor S.bundle p)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ hT : SmoothTensor AdjointModel T,
      actualReferenceCoverCovariantTensor S hS s (actualTranslatedNormalTensor S side anchor c hc q₀ s T)
        =ᶠ[𝓝 z.val] actualTranslatedNormalTensor S side anchor c hc q₀ s
          (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro hT
  filter_upwards [actualNormalTail_eventually S side s z hend ht] with y hy
  obtain ⟨hyo,hye,hyt⟩ := hy
  apply ContinuousMultilinearMap.ext
  intro v
  exact actualTranslatedNormalTensor_covariant_eq S hS side anchor c hc q₀ s T ⟨y,hyo⟩ hye hyt hT v

/-- One fixed normal covariant recursion agrees, as a germ at every
actual tail point, with the same original physical native jets after
the same actual translation. This includes orders one and two. -/
theorem actualTranslatedNormalTensor_jet_germ (hS : S.GeometryConditions) {p : ℕ}
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d) (T : CovariantTensor S.bundle p)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (hT : SmoothTensor AdjointModel T) (j : ℕ),
      actualReferenceCoverTensorJet S hS s (actualTranslatedNormalTensor S side anchor c hc q₀ s T) j
        =ᶠ[𝓝 z.val] actualTranslatedNormalTensor S side anchor c hc q₀ s
          (nativeSmoothTensorJet AdjointModel ASDDomains.coefficientBasis S.metricData.metric
            S.nativeAdjoint.val S.nativeAdjoint.property.1 T hT j).val := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro hT j
  induction j with
  | zero => exact Filter.Eventually.of_forall (fun _ => rfl)
  | succ j ih =>
      have h1 := actualReferenceCoverCovariantTensor_eventuallyEq S hS s _ _ z.val ih
      have h2 := actualTranslatedNormalTensor_covariant_germ S hS side anchor c hc q₀ s
        (nativeSmoothTensorJet AdjointModel ASDDomains.coefficientBasis S.metricData.metric
          S.nativeAdjoint.val S.nativeAdjoint.property.1 T hT j).val z hend ht
        (nativeSmoothTensorJet AdjointModel ASDDomains.coefficientBasis S.metricData.metric
          S.nativeAdjoint.val S.nativeAdjoint.property.1 T hT j).property
      exact h1.trans h2

/-- The normal jet reads the literal original jetAt at the literal
translated physical point, with the actual translated tangent map. -/
theorem actualTranslatedNormalTensor_jet_eq_jetAt (hS : S.GeometryConditions) {p : ℕ}
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d) (T : CovariantTensor S.bundle p)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (hT : SmoothTensor AdjointModel T) (j : ℕ) (v : Fin (tensorRank p j) → Model 4),
      actualReferenceCoverTensorJet S hS s (actualTranslatedNormalTensor S side anchor c hc q₀ s T) j z.val v =
        actualTranslatedNormalFiberMap S side anchor c hc q₀ s z.val
          (jetAt AdjointModel S.metricData.metric S.nativeAdjoint.val T j
            (nativeTranslatedCoverBase S side anchor c hc q₀ s z.val)
            (fun l => actualParameterTangent S.completion
              (nativeTranslatedCoverBase S side anchor c hc q₀ s) z.val (v l))) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro hT j v
  rw [(actualTranslatedNormalTensor_jet_germ S hS side anchor c hc q₀ s T z hend ht hT j).eq_of_nhds]
  change actualTranslatedNormalFiberMap S side anchor c hc q₀ s z.val
    ((nativeSmoothTensorJet AdjointModel ASDDomains.coefficientBasis S.metricData.metric
      S.nativeAdjoint.val S.nativeAdjoint.property.1 T hT j).val
      (nativeTranslatedCoverBase S side anchor c hc q₀ s z.val) _) = _
  rw [nativeSmoothTensorJet_eq_jetAt]
  rfl

theorem actualTranslatedNormalTensor_jet_contDiffAt (hS : S.GeometryConditions) {p : ℕ}
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d) (T : CovariantTensor S.bundle p)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (hT : SmoothTensor AdjointModel T) (j : ℕ),
      ContDiffAt ℝ ∞ (actualReferenceCoverTensorJet S hS s
        (actualTranslatedNormalTensor S side anchor c hc q₀ s T) j) z.val := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro hT j
  exact (actualTranslatedNormalTensor_contDiffAt S side anchor c hc q₀ s
    (nativeSmoothTensorJet AdjointModel ASDDomains.coefficientBasis S.metricData.metric
      S.nativeAdjoint.val S.nativeAdjoint.property.1 T hT j).val z hend
    (nativeSmoothTensorJet AdjointModel ASDDomains.coefficientBasis S.metricData.metric
      S.nativeAdjoint.val S.nativeAdjoint.property.1 T hT j).property).congr_of_eventuallyEq
        (actualTranslatedNormalTensor_jet_germ S hS side anchor c hc q₀ s T z hend ht hT j)

#print axioms actualTranslatedNormalTensor_jet_germ
#print axioms actualTranslatedNormalTensor_jet_eq_jetAt
#print axioms actualTranslatedNormalTensor_jet_contDiffAt

end KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalIteratedJets
end
