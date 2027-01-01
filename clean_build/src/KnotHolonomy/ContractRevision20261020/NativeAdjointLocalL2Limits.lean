import KnotHolonomy.ContractRevision20261020.NativeMetricLimitMeasurability
import KnotHolonomy.ContractRevision20261020.PositiveWeightCompactChartLp
import KnotHolonomy.ContractRevision20261020.PositiveWeightTensorCoefficientAlgebra

/-! Strong convergence of the ORIGINAL adjoint metric-weighted arrays gives
local L² convergence of the SAME tensors' ORIGINAL fixed-chart coefficients.
The finite comparison constant comes from the actual metric, bundle geometry
and volume condition. Limit measurability is proved by the original tensor
reconstruction, and fixed-chart subtraction is used only inside its domain. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261020.NativeMetricVolume

universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

/-- The actual global L² convergence controls every compact fixed-chart
coefficient difference of the same original adjoint tensors. No local norm
comparison or limit-measurability conclusion is assumed. -/
theorem nativeAdjointChartCoefficient_tendsto_of_weightedTensor
    (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    {r : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel) :
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ {p : ℕ} (sequence : ℕ → Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (a : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
      (∀ (N : ℕ) (q : ASDGeometry.Complement G) (index : Fin p → Fin 4) (out : Fin r),
        LocallyL2 (chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q)
          (tensorCoefficient ASDAdjoint.AdjointModel b (sequence N) q index out)) →
      (∀ N, MemLp (CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b
        (fun _ => 1) (sequence N)) 2 μ) →
      MemLp (CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b
        (fun _ => 1) a) 2 μ →
      Tendsto (fun N => eLpNorm
        (CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) (sequence N) -
          CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a)
        2 μ) atTop (𝓝 0) →
      ∀ (q : ASDGeometry.Complement G) (index : Fin p → Fin 4) (out : Fin r)
        (C : Set (Model 4)), IsCompact C →
        C ⊆ chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q →
        Tendsto (fun N => eLpNorm
          (tensorCoefficient ASDAdjoint.AdjointModel b (sequence N) q index out -
            tensorCoefficient ASDAdjoint.AdjointModel b a q index out)
          2 (volume.restrict C)) atTop (𝓝 0) := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro p sequence a hsequenceLocal hsequenceLp haLp hconv q index out C hC hCU
  have haMeas := nativeChartCoefficient_aestronglyMeasurable_of_weightedTensor_limit
    G g μ ASDAdjoint.AdjointModel b hμ sequence a hsequenceLocal hconv q index out C hC hCU
  obtain ⟨L, hL, hbound⟩ := actualAdjointTensorCoefficient_eLpNorm_compact_bound
    G g μ E J hμ b q p C hC hCU
  have hcoefficient (N : ℕ) :
      tensorCoefficient ASDAdjoint.AdjointModel b (sequence N - a) q index out =ᵐ[volume.restrict C]
        tensorCoefficient ASDAdjoint.AdjointModel b (sequence N) q index out -
          tensorCoefficient ASDAdjoint.AdjointModel b a q index out := by
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
    exact actualTensorCoefficient_sub ASDAdjoint.AdjointModel b q z (hCU hz)
      (sequence N) a index out
  have hcomparison (N : ℕ) :
      eLpNorm (tensorCoefficient ASDAdjoint.AdjointModel b (sequence N) q index out -
        tensorCoefficient ASDAdjoint.AdjointModel b a q index out) 2 (volume.restrict C) ≤
      L * eLpNorm
        (CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) (sequence N) -
          CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a) 2 μ := by
    have hwMeas : AEStronglyMeasurable
        (CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
          (sequence N - a)) μ := by
      rw [actualWeightedTensor_sub]
      exact (hsequenceLp N).aestronglyMeasurable.sub haLp.aestronglyMeasurable
    have hcMeas : AEStronglyMeasurable
        (tensorCoefficient ASDAdjoint.AdjointModel b (sequence N - a) q index out)
        (volume.restrict C) :=
      ((hsequenceLocal N q index out C hC hCU).aestronglyMeasurable.sub haMeas).congr
        (hcoefficient N).symm
    have h := hbound (sequence N - a) index out hwMeas hcMeas
    rw [eLpNorm_congr_ae (hcoefficient N), actualWeightedTensor_sub] at h
    exact h
  have hupper : Tendsto (fun N => L * eLpNorm
      (CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) (sequence N) -
        CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a)
      2 μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hconv (Or.inr hL)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ => bot_le) hcomparison

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
