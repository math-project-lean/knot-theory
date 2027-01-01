import KnotHolonomy.ContractRevision20261020.NativeReverseChartRestrictedLp
import KnotHolonomy.ContractRevision20261020.NativeFixedChartReconstruction
import KnotHolonomy.ContractRevision20261020.PositiveWeightTensorCoefficientAlgebra
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Actual fixed-chart tensor coefficients converge from convergence of the
SAME weighted tensor differences on the literal original compact chart
restriction. No preferred array of either individual tensor is assumed
measurable. A subsequence and the genuine pointwise tensor reconstruction
first establish measurability of the SAME fixed-chart limit coefficient. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open CovariantSobolev CovariantWeakSobolev
open NativeMetricVolume NativeMetricCoordinates

universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
local instance nativeRestrictedAdjointLimitsMeasurable :
    MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance nativeRestrictedAdjointLimitsBorel :
    BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

/-- The actual limit coefficient in a fixed chart is measurable by its
actual pointwise limit along one weighted-array subsequence. -/
theorem nativeRestrictedAdjointChartCoefficient_measurable_of_weighted_difference
    (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    {r : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {p : ℕ} (sequence : ℕ → Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (a : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (q : ASDGeometry.Complement G) (index : Fin p → Fin 4) (out : Fin r)
      (C : Set (Model 4)), IsCompact C →
      C ⊆ chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q →
      (∀ N, AEStronglyMeasurable
        (tensorCoefficient ASDAdjoint.AdjointModel b (sequence N) q index out)
        (volume.restrict C)) →
      Tendsto (fun N => eLpNorm
        (CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) (sequence N) -
          CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a)
        2 ((μ.restrict (extChartAt (𝓡 4) q).source).restrict
          ((extChartAt (𝓡 4) q) ⁻¹' C))) atTop (𝓝 0) →
      AEStronglyMeasurable (tensorCoefficient ASDAdjoint.AdjointModel b a q index out)
        (volume.restrict C) := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro p sequence a q index out C hC hCU hsequence hconv
  have hpull := actualCompactChart_pullback_native_restrict_tendsto G g μ hμ q C hC
    (fun z hz => (hCU hz).1) 2
    (fun N => CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
      (sequence N) - CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b
        (fun _ => 1) a) hconv
  have hmeasure : TendstoInMeasure (volume.restrict C)
      (fun N z => CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
        (sequence N) ((extChartAt (𝓡 4) q).symm z)) atTop
      (fun z => CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
        a ((extChartAt (𝓡 4) q).symm z)) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hpull
  obtain ⟨ns,hns,hpoint⟩ := hmeasure.exists_seq_tendsto_ae
  have hcoef : ∀ᵐ z ∂volume.restrict C,
      Tendsto (fun N => tensorCoefficient ASDAdjoint.AdjointModel b (sequence (ns N))
        q index out z) atTop (𝓝 (tensorCoefficient ASDAdjoint.AdjointModel b a q index out z)) := by
    filter_upwards [hpoint, ae_restrict_mem hC.measurableSet] with z hz hzC
    exact nativeFixedChartCoefficient_tendsto_of_weightedTensor ASDAdjoint.AdjointModel g b
      (fun N => sequence (ns N)) a q z (hCU hzC) index out hz
  exact aestronglyMeasurable_of_tendsto_ae atTop (fun N => hsequence (ns N)) hcoef

/-- Restricted convergence of the actual metric-weighted differences
controls every scalar coefficient difference in the SAME fixed chart.
Only the approximating scalar coefficients are assumed measurable; the
limit measurability is proved above from the actual convergence itself. -/
theorem nativeRestrictedAdjointChartCoefficient_tendsto_of_weighted_difference
    (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    {r : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {p : ℕ} (sequence : ℕ → Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (a : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (q : ASDGeometry.Complement G) (index : Fin p → Fin 4) (out : Fin r)
      (C : Set (Model 4)), IsCompact C →
      C ⊆ chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q →
      (∀ N, AEStronglyMeasurable
        (tensorCoefficient ASDAdjoint.AdjointModel b (sequence N) q index out)
        (volume.restrict C)) →
      Tendsto (fun N => eLpNorm
        (CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) (sequence N) -
          CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a)
        2 ((μ.restrict (extChartAt (𝓡 4) q).source).restrict
          ((extChartAt (𝓡 4) q) ⁻¹' C))) atTop (𝓝 0) →
      Tendsto (fun N => eLpNorm
        (tensorCoefficient ASDAdjoint.AdjointModel b (sequence N) q index out -
          tensorCoefficient ASDAdjoint.AdjointModel b a q index out)
        2 (volume.restrict C)) atTop (𝓝 0) := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro p sequence a q index out C hC hCU hsequence hconv
  have haMeas := nativeRestrictedAdjointChartCoefficient_measurable_of_weighted_difference
    G g μ E J hμ b sequence a q index out C hC hCU hsequence hconv
  have hpull := actualCompactChart_pullback_native_restrict_tendsto G g μ hμ q C hC
    (fun z hz => (hCU hz).1) 2
    (fun N => CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
      (sequence N) - CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b
        (fun _ => 1) a) hconv
  obtain ⟨B,hB,hbound⟩ :=
    actualAdjointTensorCoefficient_compact_bound E J g b q p C hC hCU
  have hcomparison (N : ℕ) :
      eLpNorm (tensorCoefficient ASDAdjoint.AdjointModel b (sequence N) q index out -
        tensorCoefficient ASDAdjoint.AdjointModel b a q index out) 2 (volume.restrict C) ≤
      ENNReal.ofReal B * eLpNorm
        (fun z => (CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
          (sequence N) - CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b
            (fun _ => 1) a) ((extChartAt (𝓡 4) q).symm z)) 2 (volume.restrict C) := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hsequence N).sub haMeas)
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hzC
    have h := hbound z hzC (sequence N - a) index out
    rw [actualTensorCoefficient_sub ASDAdjoint.AdjointModel b q z (hCU hzC)
      (sequence N) a index out, actualWeightedTensor_sub] at h
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using h
  have hright : Tendsto (fun N => ENNReal.ofReal B * eLpNorm
      (fun z => (CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
        (sequence N) - CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b
          (fun _ => 1) a) ((extChartAt (𝓡 4) q).symm z)) 2 (volume.restrict C)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hpull (Or.inr ENNReal.ofReal_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hright
    (fun _ => bot_le) hcomparison

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
