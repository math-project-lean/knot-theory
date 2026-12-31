import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeVanishingJets
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Pro002Resume.ProductL2Profile

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherNativeVanishingJets
open scoped Topology ContDiff Manifold ENNReal BigOperators Classical
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace Pro002V004.OriginalSupportedEndReadNorm
universe u

/-- Restricting to the same almost-everywhere support does not change a
global Lp norm. -/
private theorem same_ae_supported_read_has_its_global_eLpNorm
    {A F : Type*} [MeasurableSpace A] [NormedAddCommGroup F]
    (μ : Measure A) (s : Set A) (hs : MeasurableSet s) (p : ENNReal)
    (v : A → F) (hZero : ∀ᵐ q ∂μ, q ∉ s → v q = 0) :
    eLpNorm v p (μ.restrict s) = eLpNorm v p μ := by
  classical
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hs]
  apply eLpNorm_congr_ae
  filter_upwards [hZero] with q hq
  by_cases h : q ∈ s
  · exact Set.indicator_of_mem h v
  · simp only [Set.indicator_of_notMem h,hq h]

/-- The same measure-preserving map and pointwise norm equality identify
the global norms of the supported reads. The map may be the published
piecewise extension of a partial time translation. -/
theorem same_supported_measured_read_has_the_same_global_eLpNorm
    {A B F H : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [NormedAddCommGroup F] [NormedAddCommGroup H]
    (μ : Measure A) (ν : Measure B) (s : Set A) (t : Set B)
    (hs : MeasurableSet s) (ht : MeasurableSet t) (f : A → B)
    (hMap : MeasurePreserving f (μ.restrict s) (ν.restrict t))
    (v : A → F) (w : B → H) (hv : AEStronglyMeasurable v μ)
    (hw : AEStronglyMeasurable w ν)
    (hZeroV : ∀ᵐ q ∂μ, q ∉ s → v q = 0)
    (hZeroW : ∀ᵐ q ∂ν, q ∉ t → w q = 0)
    (hNorm : ∀ᵐ q ∂μ.restrict s, ‖w (f q)‖ = ‖v q‖) (p : ENNReal) :
    eLpNorm w p ν = eLpNorm v p μ := by
  rw [← same_ae_supported_read_has_its_global_eLpNorm ν t ht p w hZeroW,
    ← same_ae_supported_read_has_its_global_eLpNorm μ s hs p v hZeroV,
    ← eLpNorm_comp_measurePreserving hw.restrict hMap]
  exact eLpNorm_congr_norm_ae (hw.restrict.comp_measurePreserving hMap) hv.restrict hNorm

/-- Every jet of the same smooth native tensor is zero almost everywhere
outside any set on which that tensor is supported. -/
theorem same_supported_native_tensor_keeps_all_its_original_jet_supports
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let P := ASDGeometry.Complement S.completion
    ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (U : Set P), (∀ q ∉ U, T q = 0) →
      ∀ᵐ q ∂S.measure, q ∉ U → ∀ j : ℕ,
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j q = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro P p T hT U hZero
  filter_upwards [same_original_weighted_jets_vanish_ae_on_original_zero_jet_set
    S hGeom p T hT (fun _ => 1)] with q hq
  intro hqU j
  apply hq ?_ j
  rw [same_original_weighted_jet_is_its_same_native_tensor_read S p T hT,
    AdjointHigherCovariantJets.smoothJetTensor_zero,one_smul]
  simp only [sameNativeTensorRead,hZero q hqU,map_zero]


end Pro002V004.OriginalSupportedEndReadNorm
