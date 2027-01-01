import KnotHolonomy.ContractRevision20261020.NativeAdjointLocalSobolev
import KnotHolonomy.ContractRevision20261020.NativeAdjointReverseChartLp

/-! Local L4 control of the literal ORIGINAL weighted tensor array. The
coefficient estimate is transferred back by the verified reverse frame
bound, using the same actual native zero/first covariant tensors. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeMetricVolume
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
local instance nativeWeightedSobolevMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)
local instance nativeWeightedSobolevBorel : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

theorem actualCompactChart_pullback_memLp_two
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) (q : ASDGeometry.Complement G)
    (C : Set (Model 4)) (hC : IsCompact C) (hsub : C ⊆ (extChartAt (𝓡 4) q).target)
    {B : Type*} [NormedAddCommGroup B] (f : ASDGeometry.Complement G → B)
    (hf : MemLp f 2 μ) :
    MemLp (fun z => f ((extChartAt (𝓡 4) q).symm z)) 2 (volume.restrict C) := by
  obtain ⟨L, hL, hbound⟩ := actualCompactChart_eLpNorm_pullback_le G g μ hμ q C hC hsub (B := B)
  exact (hbound f hf.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hL) hf)

variable (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)

/-- Uniform local L4 bound on the exact array used by the original domain
and actual curvature. Membership assumptions are the original finite-norm
core conditions, not added regularity of a newly chosen tensor. -/
theorem nativeAdjointWeightedTensor_L4_compact_bound
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) :
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (A : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)),
      CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
      ∀ (q : ASDGeometry.Complement G) (p : ℕ) (C : Set (Model 4)), IsCompact C →
      C ⊆ chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q →
      ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ (a : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
        (ha : SmoothTensor ASDAdjoint.AdjointModel a),
        MemLp (weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a) 2 μ →
        MemLp (weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
          (nativeCovariantTensor ASDAdjoint.AdjointModel g A a ha)) 2 μ →
        eLpNorm (fun z => weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a
          ((extChartAt (𝓡 4) q).symm z)) 4 (volume.restrict C) ≤
        L * (eLpNorm (weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a) 2 μ +
          eLpNorm (weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
            (nativeCovariantTensor ASDAdjoint.AdjointModel g A a ha)) 2 μ) := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro A hA q p C hC hCU
  obtain ⟨L0, hL0, hcoef⟩ := nativeAdjointTensorCoefficient_L4_compact_bound
    G g μ E J b hμ A hA q p C hC hCU
  obtain ⟨LR, hLR, hreverse⟩ :=
    NativeMetricCoordinates.actualAdjointWeightedTensor_eLpNorm_chart_reverse_bound
      E J g b q p C hC hCU
  have hfinite : (∑ _index : Fin p → Fin 4, ∑ _out : Fin r, L0) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.sum_ne_top.mpr (fun _ _ => hL0))
  refine ⟨LR * (∑ _index : Fin p → Fin 4, ∑ _out : Fin r, L0),
    ENNReal.mul_ne_top hLR hfinite, ?_⟩
  intro a ha hwa hwd
  have hma := (actualCompactChart_pullback_memLp_two G g μ hμ q C hC
    (fun z hz => (hCU hz).1) _ hwa).aestronglyMeasurable
  have hmc (index : Fin p → Fin 4) (out : Fin r) :
      AEStronglyMeasurable (tensorCoefficient ASDAdjoint.AdjointModel b a q index out)
        (volume.restrict C) :=
    ((nativeSmoothTensorCoefficient_contDiffOn ASDAdjoint.AdjointModel b a ha q index out).continuousOn.mono
      hCU).aestronglyMeasurable hC.measurableSet
  let Y := eLpNorm (weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a) 2 μ +
    eLpNorm (weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
      (nativeCovariantTensor ASDAdjoint.AdjointModel g A a ha)) 2 μ
  calc
    _ ≤ LR * ∑ index : Fin p → Fin 4, ∑ out : Fin r,
        eLpNorm (tensorCoefficient ASDAdjoint.AdjointModel b a q index out)
          4 (volume.restrict C) := hreverse a 4 (by norm_num) hma hmc
    _ ≤ LR * ∑ _index : Fin p → Fin 4, ∑ _out : Fin r, (L0 * Y) := by
      apply mul_le_mul_right
      apply Finset.sum_le_sum
      intro index hi
      apply Finset.sum_le_sum
      intro out ho
      exact hcoef a ha hwa.aestronglyMeasurable hwd.aestronglyMeasurable index out
    _ = _ := by simp only [Finset.sum_mul, mul_assoc, Y]

end KnotHolonomy.ContractRevision20261020.NativeMetricVolume
