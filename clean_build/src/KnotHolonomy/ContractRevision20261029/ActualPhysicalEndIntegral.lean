import KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-! Integral transport on the SAME physical product tail.  The original
MetricVolumeCondition supplies the measure identity.  Fubini retains the
original patched-cone spatial measure and the original positive time;
no end-volume or trace assumption is introduced. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualPhysicalEndIntegral
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (Complement S.completion) := borel (Complement S.completion)
local instance : BorelSpace (Complement S.completion) := ⟨rfl⟩

include hS in
theorem actualPhysicalTail_integral (z₀ : Circle) (side : Bool)
    (f : Complement S.completion → ℝ) :
    (∫ q in nativeProductEndPoint S.completion side '' nativeProductEndTail K side,
      f q ∂S.measure) =
      ∫ p, f (nativeProductEndPoint S.completion side p)
        ∂nativeProductEndTailMeasure K (nu : ℝ) side := by
  exact ((nativeProductEndPoint_tail_measurePreserving S.completion nu S.metricData
    hS.metric S.measure hS.volume z₀ side).integral_comp
      (nativeProductEndPoint_isOpenEmbedding S.completion side).measurableEmbedding f).symm

include hS in
theorem actualPhysicalTail_integrable_iff (z₀ : Circle) (side : Bool)
    (f : Complement S.completion → ℝ) :
    IntegrableOn f
      (nativeProductEndPoint S.completion side '' nativeProductEndTail K side) S.measure ↔
    Integrable (fun p => f (nativeProductEndPoint S.completion side p))
      (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  exact ((nativeProductEndPoint_tail_measurePreserving S.completion nu S.metricData
    hS.metric S.measure hS.volume z₀ side).integrable_comp_emb
      (nativeProductEndPoint_isOpenEmbedding S.completion side).measurableEmbedding).symm

include hS in
theorem actualPhysicalTail_fubini (z₀ : Circle) (side : Bool)
    (f : Complement S.completion → ℝ)
    (hf : IntegrableOn f
      (nativeProductEndPoint S.completion side '' nativeProductEndTail K side) S.measure) :
    (∫ q in nativeProductEndPoint S.completion side '' nativeProductEndTail K side,
      f q ∂S.measure) =
      ∫ t, ∫ x, f (nativeProductEndPoint S.completion side (x,t))
        ∂patchedConeMeasure (endKnot (K := K) side) (nu : ℝ)
        ∂nativeEndTailTimeMeasure := by
  rw [actualPhysicalTail_integral S hS z₀ side]
  exact integral_prod_symm _ ((actualPhysicalTail_integrable_iff S hS z₀ side f).mp hf)

/-- Literal zero extension of a positive-time scalar function. -/
def positiveTimeScalarExtension (f : Completion.PositiveTime → ℝ) (t : ℝ) : ℝ :=
  if ht : 0 < t then f ⟨t,ht⟩ else 0

theorem nativeEndTailTime_integral_real (f : Completion.PositiveTime → ℝ) :
    (∫ t, f t ∂nativeEndTailTimeMeasure) =
      ∫ t in Ioi (1 : ℝ), positiveTimeScalarExtension f t := by
  have hMP : MeasurePreserving (Subtype.val : Completion.PositiveTime → ℝ)
      nativeEndTailTimeMeasure ((volume : Measure ℝ).restrict (Ioi 1)) :=
    ⟨measurable_subtype_coe,nativeEndTailTimeMeasure_map⟩
  have h := hMP.integral_comp
    Completion.positiveTimeOpen.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
    (positiveTimeScalarExtension f)
  calc
    (∫ t, f t ∂nativeEndTailTimeMeasure) =
        ∫ t, positiveTimeScalarExtension f t.val ∂nativeEndTailTimeMeasure := by
      apply integral_congr_ae
      filter_upwards [] with t
      have ht : 0 < t.val := t.property
      simp only [positiveTimeScalarExtension,dite_eq_left ht]
    _ = _ := h

include hS in
theorem actualPhysicalTail_fubini_realTime (z₀ : Circle) (side : Bool)
    (f : Complement S.completion → ℝ)
    (hf : IntegrableOn f
      (nativeProductEndPoint S.completion side '' nativeProductEndTail K side) S.measure) :
    (∫ q in nativeProductEndPoint S.completion side '' nativeProductEndTail K side,
      f q ∂S.measure) =
      ∫ t in Ioi (1 : ℝ), positiveTimeScalarExtension
        (fun s => ∫ x, f (nativeProductEndPoint S.completion side (x,s))
          ∂patchedConeMeasure (endKnot (K := K) side) (nu : ℝ)) t := by
  rw [actualPhysicalTail_fubini S hS z₀ side f hf,nativeEndTailTime_integral_real]

#print axioms actualPhysicalTail_integral
#print axioms actualPhysicalTail_integrable_iff
#print axioms actualPhysicalTail_fubini
#print axioms nativeEndTailTime_integral_real
#print axioms actualPhysicalTail_fubini_realTime
end KnotHolonomy.ContractRevision20261029.ActualPhysicalEndIntegral
end
