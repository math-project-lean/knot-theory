import KnotHolonomy.ContractRevision20261020.NativeCompactCutoffs
import KnotHolonomy.ContractRevision20261020.NativeAdjointPartialLpBound

/-! The local four-dimensional Sobolev estimate for the ORIGINAL adjoint
tensor, in terms of its SAME actual native zero and first covariant tensors.
The compact cutoff, chart constants and final constant precede the tensor. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev

universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
local instance nativeAdjointSobolevMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)
local instance nativeAdjointSobolevBorel : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
variable (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)

theorem nativeAdjointTensorCoefficient_L4_compact_bound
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
        ∀ (index : Fin p → Fin 4) (out : Fin r),
          eLpNorm (tensorCoefficient ASDAdjoint.AdjointModel b a q index out)
            4 (volume.restrict C) ≤
          L * (eLpNorm (weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a) 2 μ +
            eLpNorm (weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
              (nativeCovariantTensor ASDAdjoint.AdjointModel g A a ha)) 2 μ) := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro A hA q p C hC hCU
  let U := chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q
  have hU : IsOpen U := nativeWeakChartDomain_isOpen (n := 4) ASDAdjoint.AdjointModel
    (V := ASDAdjoint.Fiber E) q
  obtain ⟨D, hD, hDU, LS, hLS, hsob⟩ := nativeCompact_local_L4_bound C U hC hU hCU
  obtain ⟨L0, hL0, hzero⟩ := NativeMetricVolume.actualAdjointTensorCoefficient_eLpNorm_compact_bound
    G g μ E J hμ b q p D hD hDU
  obtain ⟨L1, hL1, hfirst⟩ := nativeAdjointTensor_partial_eLpNorm_compact_bound
    G g μ E J b hμ A hA q p D hD hDU
  refine ⟨LS * (4 * (L1 + L0)), ENNReal.mul_ne_top hLS
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨hL1,hL0⟩)), ?_⟩
  intro a ha hwa hwd index out
  let f := tensorCoefficient ASDAdjoint.AdjointModel b a q index out
  have hf : ContDiffOn ℝ ∞ f U :=
    nativeSmoothTensorCoefficient_contDiffOn ASDAdjoint.AdjointModel b a ha q index out
  have hm : AEStronglyMeasurable f (volume.restrict D) :=
    (hf.continuousOn.mono hDU).aestronglyMeasurable hD.measurableSet
  let Y := eLpNorm (weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a) 2 μ +
    eLpNorm (weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
      (nativeCovariantTensor ASDAdjoint.AdjointModel g A a ha)) 2 μ
  have h0 : eLpNorm f 2 (volume.restrict D) ≤ L0 * Y := by
    apply (hzero a index out hwa hm).trans
    exact mul_le_mul_right le_self_add _
  have h1 (i : Fin 4) :
      eLpNorm (fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i))
        2 (volume.restrict D) ≤ L1 * Y := hfirst a ha hwa hwd i index out
  calc
    _ ≤ LS * ∑ i : Fin 4,
        (eLpNorm (fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i))
          2 (volume.restrict D) + eLpNorm f 2 (volume.restrict D)) := hsob f hf
    _ ≤ LS * ∑ _i : Fin 4, ((L1 + L0) * Y) := by
      apply mul_le_mul_right
      apply Finset.sum_le_sum
      intro i hi
      exact (add_le_add (h1 i) h0).trans_eq (add_mul L1 L0 Y).symm
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, mul_assoc, Y]

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
