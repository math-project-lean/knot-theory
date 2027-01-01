import KnotHolonomy.ContractRevision20261020.NativeAdjointPartialLpBound
import KnotHolonomy.ContractRevision20261020.NativeLocalizedChartLp
import KnotHolonomy.ContractRevision20261020.NativeCompactCutoffs
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import KnotHolonomy.ContractRevision20261021.PhysicalNormTransfer


/-!
E21 DRAFT: actual local and global Sobolev estimate with new Borel coefficient
vectors. The unchanged physical local tensor, native derivative, metric measure
and orbifold regularity are retained. Pointwise scalar norm identities alone
transfer old estimates. Every vector-valued eLpNorm in this module refers to
the new E21 representation and carries its own measurability proof.
This source is not adopted until its exact source and fresh audit both pass.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261021.LocalizedChartSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261020.NativeMetricVolume

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open CovariantSobolev CovariantWeakSobolev ASDSectors ASDAdjoint

universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
local instance nativeAdjointLocalizedSobolevMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)
local instance nativeAdjointLocalizedSobolevBorel : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

variable (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)


theorem nativeAdjointTensorCoefficient_eLpNorm_compact_local_bound
    (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    {r : ℕ} (b : Module.Basis (Fin r) ℝ AdjointModel) :
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (q : ASDGeometry.Complement G) (p : ℕ) (C : Set (Model 4)),
      IsCompact C → C ⊆ CovariantWeakSobolev.chartDomain AdjointModel (V := Fiber E) q →
      ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ (a : KnotHolonomy.FullContracts20261013.CovariantSobolev.Tensor (n := 4) (V := Fiber E) p)
        (index : Fin p → Fin 4) (out : Fin r),
        AEStronglyMeasurable (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor AdjointModel g b (fun _ => 1) a) μ →
        AEStronglyMeasurable (CovariantWeakSobolev.tensorCoefficient AdjointModel b a q index out)
          (volume.restrict C) →
        eLpNorm (CovariantWeakSobolev.tensorCoefficient AdjointModel b a q index out) 2
          (volume.restrict C) ≤
          L * eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor AdjointModel g b (fun _ => 1) a) 2 (μ.restrict ((extChartAt (𝓡 4) q).symm '' C)) := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro q p C hC hsub
  obtain ⟨B, hB, hbound⟩ :=
    KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates.actualAdjointTensorCoefficient_compact_bound E J g b q p C hC hsub
  obtain ⟨L, hL, hpull⟩ := KnotHolonomy.ContractRevision20261020.NativeMetricVolume.actualCompactChart_eLpNorm_pullback_le_local G g μ hμ q C hC
    (fun z hz => (hsub hz).1) (B := EuclideanSpace ℝ ((Fin p → Fin 4) × Fin r))
  refine ⟨ENNReal.ofReal B * L, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL, ?_⟩
  intro a index out ha hcoef
  have hpoint : ∀ᵐ z ∂volume.restrict C,
      ‖CovariantWeakSobolev.tensorCoefficient AdjointModel b a q index out z‖ ≤
        B * ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor AdjointModel g b (fun _ => 1) a
          ((extChartAt (𝓡 4) q).symm z)‖ := by
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
    simpa only [Real.norm_eq_abs, KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor_norm_eq_original] using hbound z hz a index out
  calc
    _ ≤ ENNReal.ofReal B *
        eLpNorm (fun z => KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor AdjointModel g b (fun _ => 1) a
          ((extChartAt (𝓡 4) q).symm z)) 2 (volume.restrict C) :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul hcoef hpoint 2
    _ ≤ ENNReal.ofReal B * (L *
        eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor AdjointModel g b (fun _ => 1) a) 2 (μ.restrict ((extChartAt (𝓡 4) q).symm '' C))) :=
      mul_le_mul_right (hpull _ ha) _
    _ = _ := (mul_assoc _ _ _).symm


theorem nativeAdjointTensor_partial_eLpNorm_compact_local_bound
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) :
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (A : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)),
      CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
      ∀ (q : ASDGeometry.Complement G) (p : ℕ) (C : Set (Model 4)), IsCompact C →
      C ⊆ KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q →
      ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ (a : KnotHolonomy.FullContracts20261013.CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
        (ha : KnotHolonomy.FullContracts20261013.CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a),
        AEStronglyMeasurable (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a) μ →
        AEStronglyMeasurable (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
          (nativeCovariantTensor ASDAdjoint.AdjointModel g A a ha)) μ →
        ∀ (i : Fin 4) (index : Fin p → Fin 4) (out : Fin r),
          eLpNorm (fun z => fderiv ℝ (KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b a q index out) z
            (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 (volume.restrict C) ≤
          L * (eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a) 2 (μ.restrict ((extChartAt (𝓡 4) q).symm '' C)) +
            eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
              (nativeCovariantTensor ASDAdjoint.AdjointModel g A a ha)) 2 (μ.restrict ((extChartAt (𝓡 4) q).symm '' C))) := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro A hA q p C hC hsub
  obtain ⟨B, hB, hbound⟩ := nativeAdjointTensor_partial_uniformCompact_bound E J g b
    A hA q p C hC hsub
  obtain ⟨L, hL, hpull⟩ := KnotHolonomy.ContractRevision20261020.NativeMetricVolume.actualCompactChart_eLpNorm_pullback_le_local
    G g μ hμ q C hC (fun z hz => (hsub hz).1) (B := ℝ)
  refine ⟨ENNReal.ofReal B * L, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL, ?_⟩
  intro a ha hwa hwd i index out
  let wa := KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a
  let wd := KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
    (nativeCovariantTensor ASDAdjoint.AdjointModel g A a ha)
  let f : ASDGeometry.Complement G → ℝ := fun x => ‖wa x‖ + ‖wd x‖
  have hf : AEStronglyMeasurable f μ := hwa.norm.add hwd.norm
  have hcoef := nativeSmoothTensorCoefficient_contDiffOn ASDAdjoint.AdjointModel b a ha q index out
  have hpartial : AEStronglyMeasurable
      (fun z => fderiv ℝ (KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b a q index out) z
        (EuclideanSpace.basisFun (Fin 4) ℝ i)) (volume.restrict C) :=
    ((((hcoef.continuousOn_fderiv_of_isOpen
      (nativeWeakChartDomain_isOpen (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q)
      (by simp)).clm_apply continuousOn_const).mono hsub).aestronglyMeasurable hC.measurableSet)
  have hsum : eLpNorm f 2 (μ.restrict ((extChartAt (𝓡 4) q).symm '' C)) ≤ eLpNorm wa 2 (μ.restrict ((extChartAt (𝓡 4) q).symm '' C)) + eLpNorm wd 2 (μ.restrict ((extChartAt (𝓡 4) q).symm '' C)) := by
    calc
      _ ≤ eLpNorm (fun x => ‖wa x‖) 2 (μ.restrict ((extChartAt (𝓡 4) q).symm '' C)) + eLpNorm (fun x => ‖wd x‖) 2 (μ.restrict ((extChartAt (𝓡 4) q).symm '' C)) :=
        eLpNorm_add_le (by norm_num)
      _ = _ := by rw [eLpNorm_norm _ hwa.restrict, eLpNorm_norm _ hwd.restrict]
  calc
    _ ≤ ENNReal.ofReal B *
        eLpNorm (fun z => f ((extChartAt (𝓡 4) q).symm z)) 2 (volume.restrict C) := by
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul hpartial
      filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
      rw [Real.norm_eq_abs]
      rw [Real.norm_of_nonneg (show 0 ≤ f ((extChartAt (𝓡 4) q).symm z) from
        add_nonneg (norm_nonneg _) (norm_nonneg _))]
      simpa only [f, wa, wd, KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor_norm_eq_original] using hbound a ha i index out z hz
    _ ≤ ENNReal.ofReal B * (L * eLpNorm f 2 (μ.restrict ((extChartAt (𝓡 4) q).symm '' C))) := mul_le_mul_right (hpull f hf) _
    _ ≤ ENNReal.ofReal B * (L * (eLpNorm wa 2 (μ.restrict ((extChartAt (𝓡 4) q).symm '' C)) + eLpNorm wd 2 (μ.restrict ((extChartAt (𝓡 4) q).symm '' C)))) :=
      mul_le_mul_right (mul_le_mul_right hsum L) (ENNReal.ofReal B)
    _ = (ENNReal.ofReal B * L) * (eLpNorm wa 2 (μ.restrict ((extChartAt (𝓡 4) q).symm '' C)) + eLpNorm wd 2 (μ.restrict ((extChartAt (𝓡 4) q).symm '' C))) := (mul_assoc _ _ _).symm


theorem nativeAdjointTensorCoefficient_L4_compact_local_bound
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) :
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (A : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)),
      CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
      ∀ (q : ASDGeometry.Complement G) (p : ℕ) (C : Set (Model 4)), IsCompact C →
      C ⊆ KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q →
      ∃ D : Set (Model 4), IsCompact D ∧
        D ⊆ KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q ∧
      ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ (a : KnotHolonomy.FullContracts20261013.CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
        (ha : KnotHolonomy.FullContracts20261013.CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a),
        AEStronglyMeasurable (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a) μ →
        AEStronglyMeasurable (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
          (nativeCovariantTensor ASDAdjoint.AdjointModel g A a ha)) μ →
        ∀ (index : Fin p → Fin 4) (out : Fin r),
          eLpNorm (KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b a q index out)
            4 (volume.restrict C) ≤
          L * (eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a) 2 (μ.restrict ((extChartAt (𝓡 4) q).symm '' D)) +
            eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
              (nativeCovariantTensor ASDAdjoint.AdjointModel g A a ha)) 2 (μ.restrict ((extChartAt (𝓡 4) q).symm '' D))) := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro A hA q p C hC hCU
  let U := KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q
  have hU : IsOpen U := nativeWeakChartDomain_isOpen (n := 4) ASDAdjoint.AdjointModel
    (V := ASDAdjoint.Fiber E) q
  obtain ⟨D, hD, hDU, LS, hLS, hsob⟩ := nativeCompact_local_L4_bound C U hC hU hCU
  obtain ⟨L0, hL0, hzero⟩ := KnotHolonomy.ContractRevision20261021.LocalizedChartSobolev.nativeAdjointTensorCoefficient_eLpNorm_compact_local_bound
    G g μ E J hμ b q p D hD hDU
  obtain ⟨L1, hL1, hfirst⟩ := KnotHolonomy.ContractRevision20261021.LocalizedChartSobolev.nativeAdjointTensor_partial_eLpNorm_compact_local_bound
    G g μ E J b hμ A hA q p D hD hDU
  refine ⟨D, hD, hDU, LS * (4 * (L1 + L0)), ENNReal.mul_ne_top hLS
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨hL1,hL0⟩)), ?_⟩
  intro a ha hwa hwd index out
  let f := KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b a q index out
  have hf : ContDiffOn ℝ ∞ f U :=
    nativeSmoothTensorCoefficient_contDiffOn ASDAdjoint.AdjointModel b a ha q index out
  have hm : AEStronglyMeasurable f (volume.restrict D) :=
    (hf.continuousOn.mono hDU).aestronglyMeasurable hD.measurableSet
  let Y := eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a) 2 (μ.restrict ((extChartAt (𝓡 4) q).symm '' D)) +
    eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
      (nativeCovariantTensor ASDAdjoint.AdjointModel g A a ha)) 2 (μ.restrict ((extChartAt (𝓡 4) q).symm '' D))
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


#print axioms nativeAdjointTensorCoefficient_eLpNorm_compact_local_bound
#print axioms nativeAdjointTensor_partial_eLpNorm_compact_local_bound
#print axioms nativeAdjointTensorCoefficient_L4_compact_local_bound

end KnotHolonomy.ContractRevision20261021.LocalizedChartSobolev
