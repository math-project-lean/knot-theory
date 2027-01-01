import KnotHolonomy.ContractRevision20261020.NativeAdjointPartialPointwiseBound
import KnotHolonomy.ContractRevision20261020.PositiveWeightCompactChartLp
import KnotHolonomy.ContractRevision20261020.NativeSmoothCoreWeakAdmission
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Uniform local L² bounds for the literal original coordinate partials
by the SAME original zero and first covariant jets. The inverse-chart measure
comparison is proved for the actual metric volume; local derivative
measurability comes from actual tensor smoothness on the actual common chart. -/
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

universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
local instance nativeAdjointPartialLpMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)
local instance nativeAdjointPartialLpBorel : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

variable (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)

/-- A finite constant, fixed before the actual tensor, bounds every
literal scalar partial by its actual native zero/first tensor L² norms. -/
theorem nativeAdjointTensor_partial_eLpNorm_compact_bound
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
        AEStronglyMeasurable (weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a) μ →
        AEStronglyMeasurable (weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
          (nativeCovariantTensor ASDAdjoint.AdjointModel g A a ha)) μ →
        ∀ (i : Fin 4) (index : Fin p → Fin 4) (out : Fin r),
          eLpNorm (fun z => fderiv ℝ (tensorCoefficient ASDAdjoint.AdjointModel b a q index out) z
            (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 (volume.restrict C) ≤
          L * (eLpNorm (weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a) 2 μ +
            eLpNorm (weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
              (nativeCovariantTensor ASDAdjoint.AdjointModel g A a ha)) 2 μ) := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro A hA q p C hC hsub
  obtain ⟨B, hB, hbound⟩ := nativeAdjointTensor_partial_uniformCompact_bound E J g b
    A hA q p C hC hsub
  obtain ⟨L, hL, hpull⟩ := NativeMetricVolume.actualCompactChart_eLpNorm_pullback_le
    G g μ hμ q C hC (fun z hz => (hsub hz).1) (B := ℝ)
  refine ⟨ENNReal.ofReal B * L, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL, ?_⟩
  intro a ha hwa hwd i index out
  let wa := weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a
  let wd := weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
    (nativeCovariantTensor ASDAdjoint.AdjointModel g A a ha)
  let f : ASDGeometry.Complement G → ℝ := fun x => ‖wa x‖ + ‖wd x‖
  have hf : AEStronglyMeasurable f μ := hwa.norm.add hwd.norm
  have hcoef := nativeSmoothTensorCoefficient_contDiffOn ASDAdjoint.AdjointModel b a ha q index out
  have hpartial : AEStronglyMeasurable
      (fun z => fderiv ℝ (tensorCoefficient ASDAdjoint.AdjointModel b a q index out) z
        (EuclideanSpace.basisFun (Fin 4) ℝ i)) (volume.restrict C) :=
    ((((hcoef.continuousOn_fderiv_of_isOpen
      (nativeWeakChartDomain_isOpen (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q)
      (by simp)).clm_apply continuousOn_const).mono hsub).aestronglyMeasurable hC.measurableSet)
  have hsum : eLpNorm f 2 μ ≤ eLpNorm wa 2 μ + eLpNorm wd 2 μ := by
    calc
      _ ≤ eLpNorm (fun x => ‖wa x‖) 2 μ + eLpNorm (fun x => ‖wd x‖) 2 μ :=
        eLpNorm_add_le (by norm_num)
      _ = _ := by rw [eLpNorm_norm _ hwa, eLpNorm_norm _ hwd]
  calc
    _ ≤ ENNReal.ofReal B *
        eLpNorm (fun z => f ((extChartAt (𝓡 4) q).symm z)) 2 (volume.restrict C) := by
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul hpartial
      filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
      rw [Real.norm_eq_abs]
      rw [Real.norm_of_nonneg (show 0 ≤ f ((extChartAt (𝓡 4) q).symm z) from
        add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact hbound a ha i index out z hz
    _ ≤ ENNReal.ofReal B * (L * eLpNorm f 2 μ) := mul_le_mul_right (hpull f hf) _
    _ ≤ ENNReal.ofReal B * (L * (eLpNorm wa 2 μ + eLpNorm wd 2 μ)) :=
      mul_le_mul_right (mul_le_mul_right hsum L) (ENNReal.ofReal B)
    _ = (ENNReal.ofReal B * L) * (eLpNorm wa 2 μ + eLpNorm wd 2 μ) := (mul_assoc _ _ _).symm

/-- The estimate stated with the literal original weightedJet at orders
zero and one. Equality of those jets with the SAME two native tensors is
proved, and neither first-jet tensor nor coordinate formula is an input. -/
theorem nativeAdjointJet_partial_eLpNorm_compact_bound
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
        AEStronglyMeasurable (weightedJet ASDAdjoint.AdjointModel g A b (fun _ => 1) a 0) μ →
        AEStronglyMeasurable (weightedJet ASDAdjoint.AdjointModel g A b (fun _ => 1) a 1) μ →
        ∀ (i : Fin 4) (index : Fin p → Fin 4) (out : Fin r),
          eLpNorm (fun z => fderiv ℝ (tensorCoefficient ASDAdjoint.AdjointModel b a q index out) z
            (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 (volume.restrict C) ≤
          L * (eLpNorm (weightedJet ASDAdjoint.AdjointModel g A b (fun _ => 1) a 0) 2 μ +
            eLpNorm (weightedJet ASDAdjoint.AdjointModel g A b (fun _ => 1) a 1) 2 μ) := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro A hA q p C hC hsub
  obtain ⟨L, hL, hbound⟩ := nativeAdjointTensor_partial_eLpNorm_compact_bound
    G g μ E J b hμ A hA q p C hC hsub
  refine ⟨L, hL, ?_⟩
  intro a ha hw0 hw1 i index out
  have h0 : weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a =
      weightedJet ASDAdjoint.AdjointModel g A b (fun _ => 1) a 0 :=
    nativeSmoothTensorJet_weighted_eq ASDAdjoint.AdjointModel b g A hA a ha (fun _ => 1) 0
  have h1 : weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
      (nativeCovariantTensor ASDAdjoint.AdjointModel g A a ha) =
      weightedJet ASDAdjoint.AdjointModel g A b (fun _ => 1) a 1 :=
    nativeSmoothTensorJet_weighted_eq ASDAdjoint.AdjointModel b g A hA a ha (fun _ => 1) 1
  have hwa : AEStronglyMeasurable (weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a) μ := by
    rw [h0]
    exact hw0
  have hwd : AEStronglyMeasurable (weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
      (nativeCovariantTensor ASDAdjoint.AdjointModel g A a ha)) μ := by
    rw [h1]
    exact hw1
  simpa only [h0, h1] using hbound a ha hwa hwd i index out

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
