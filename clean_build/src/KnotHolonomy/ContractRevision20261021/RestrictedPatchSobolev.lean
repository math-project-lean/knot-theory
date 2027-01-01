import KnotHolonomy.ContractRevision20261021.LocalizedChartSobolev
import KnotHolonomy.ContractRevision20261021.ReverseChartLp
import KnotHolonomy.ContractRevision20261020.NativeCompactChartPullbackMeasurable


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
open scoped Topology ContDiff Manifold ENNReal BigOperators
namespace KnotHolonomy.ContractRevision20261021.RestrictedPatchSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261020.NativeMetricVolume

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates KnotHolonomy.ContractRevision20261020.NativeMetricVolume

universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
local instance nativeRestrictedPatchMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)
local instance nativeRestrictedPatchBorel : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

theorem nativeAdjointTensorCoefficient_L4_compact_within
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) :
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (A : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)),
      CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
      ∀ (q : ASDGeometry.Complement G) (p : ℕ) (C U : Set (Model 4)),
      IsCompact C → IsOpen U → C ⊆ U →
      U ⊆ KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q →
      ∃ D : Set (Model 4), IsCompact D ∧ D ⊆ U ∧
        ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ (a : KnotHolonomy.FullContracts20261013.CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
          (ha : KnotHolonomy.FullContracts20261013.CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a),
          AEStronglyMeasurable (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a) μ →
          AEStronglyMeasurable (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
            (nativeCovariantTensor ASDAdjoint.AdjointModel g A a ha)) μ →
          ∀ (index : Fin p → Fin 4) (out : Fin r),
            eLpNorm (KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b a q index out) 4 (volume.restrict C) ≤
              L * (eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a) 2
                (μ.restrict ((extChartAt (𝓡 4) q).symm '' D)) +
                eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
                  (nativeCovariantTensor ASDAdjoint.AdjointModel g A a ha)) 2
                    (μ.restrict ((extChartAt (𝓡 4) q).symm '' D))) := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro A hA q p C U hC hU hCU hchart
  obtain ⟨D,hD,hDU,LS,hLS,hsob⟩ := nativeCompact_local_L4_bound C U hC hU hCU
  obtain ⟨L0,hL0,hzero⟩ := KnotHolonomy.ContractRevision20261021.LocalizedChartSobolev.nativeAdjointTensorCoefficient_eLpNorm_compact_local_bound
    G g μ E J hμ b q p D hD (hDU.trans hchart)
  obtain ⟨L1,hL1,hfirst⟩ := KnotHolonomy.ContractRevision20261021.LocalizedChartSobolev.nativeAdjointTensor_partial_eLpNorm_compact_local_bound
    G g μ E J b hμ A hA q p D hD (hDU.trans hchart)
  refine ⟨D,hD,hDU,LS*(4*(L1+L0)),ENNReal.mul_ne_top hLS
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨hL1,hL0⟩)),?_⟩
  intro a ha hwa hwd index out
  let f := KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b a q index out
  have hf : ContDiffOn ℝ ∞ f U :=
    (nativeSmoothTensorCoefficient_contDiffOn ASDAdjoint.AdjointModel b a ha q index out).mono hchart
  have hm : AEStronglyMeasurable f (volume.restrict D) :=
    (hf.continuousOn.mono hDU).aestronglyMeasurable hD.measurableSet
  let Y := eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a) 2
      (μ.restrict ((extChartAt (𝓡 4) q).symm '' D)) +
    eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
      (nativeCovariantTensor ASDAdjoint.AdjointModel g A a ha)) 2
        (μ.restrict ((extChartAt (𝓡 4) q).symm '' D))
  have h0 : eLpNorm f 2 (volume.restrict D) ≤ L0*Y :=
    (hzero a index out hwa hm).trans (mul_le_mul_right le_self_add _)
  have h1 (i : Fin 4) :
      eLpNorm (fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2
        (volume.restrict D) ≤ L1*Y := hfirst a ha hwa hwd i index out
  calc
    _ ≤ LS * ∑ i : Fin 4,
        (eLpNorm (fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i))
          2 (volume.restrict D) + eLpNorm f 2 (volume.restrict D)) := hsob f hf
    _ ≤ LS * ∑ _i : Fin 4, ((L1+L0)*Y) := by
      apply mul_le_mul_right
      exact Finset.sum_le_sum (fun i _ =>
        (add_le_add (h1 i) h0).trans_eq (add_mul L1 L0 Y).symm)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_ofNat,mul_assoc,Y]

theorem nativeAdjointTensor_L4_compact_within
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) :
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (A : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)),
      CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
      ∀ (q : ASDGeometry.Complement G) (p : ℕ) (C U : Set (Model 4)),
      IsCompact C → IsOpen U → C ⊆ U →
      U ⊆ KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q →
      ∃ D : Set (Model 4), IsCompact D ∧ D ⊆ U ∧
        ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ (a : KnotHolonomy.FullContracts20261013.CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
          (ha : KnotHolonomy.FullContracts20261013.CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a),
          AEStronglyMeasurable (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a) μ →
          AEStronglyMeasurable (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
            (nativeCovariantTensor ASDAdjoint.AdjointModel g A a ha)) μ →
          eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a) 4
              (μ.restrict ((extChartAt (𝓡 4) q).symm '' C)) ≤
            L * (eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a) 2
              (μ.restrict ((extChartAt (𝓡 4) q).symm '' D)) +
              eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
                (nativeCovariantTensor ASDAdjoint.AdjointModel g A a ha)) 2
                  (μ.restrict ((extChartAt (𝓡 4) q).symm '' D))) := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro A hA q p C U hC hU hCU hchart
  have hCC := hCU.trans hchart
  have hCt : C ⊆ (extChartAt (𝓡 4) q).target := fun z hz => (hCC hz).1
  obtain ⟨D,hD,hDU,LS,hLS,hcoef⟩ :=
    KnotHolonomy.ContractRevision20261021.RestrictedPatchSobolev.nativeAdjointTensorCoefficient_L4_compact_within G g μ E J b hμ A hA q p C U hC hU hCU hchart
  obtain ⟨LR,hLR,hreverse⟩ := KnotHolonomy.ContractRevision20261021.ReverseChartLp.actualAdjointWeightedTensor_eLpNorm_chart_reverse_bound
    E J g b q p C hC hCC
  obtain ⟨LM,hLM,hmeasure⟩ := actualCompactChart_eLpNorm_native_restrict_bound
    G g μ hμ q C hC hCt 4
      (B := EuclideanSpace ℝ ((Fin p → Fin 4) × Fin r))
  let LC : ℝ≥0∞ := ∑ _i : Fin p → Fin 4, ∑ _j : Fin r, LS
  have hLC : LC < ⊤ := ENNReal.sum_lt_top.mpr (fun _ _ =>
    ENNReal.sum_lt_top.mpr (fun _ _ => lt_top_iff_ne_top.mpr hLS))
  refine ⟨D,hD,hDU,LM*(LR*LC),ENNReal.mul_ne_top hLM
    (ENNReal.mul_ne_top hLR hLC.ne),?_⟩
  intro a ha hwa hwd
  let wa := KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a
  let Y := eLpNorm wa 2 (μ.restrict ((extChartAt (𝓡 4) q).symm '' D)) +
    eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
      (nativeCovariantTensor ASDAdjoint.AdjointModel g A a ha)) 2
        (μ.restrict ((extChartAt (𝓡 4) q).symm '' D))
  have hm := actualCompactChart_pullback_aestronglyMeasurable G g μ hμ q C hC hCt wa hwa
  have hc (index : Fin p → Fin 4) (out : Fin r) :
      AEStronglyMeasurable (KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b a q index out)
        (volume.restrict C) :=
    ((nativeSmoothTensorCoefficient_contDiffOn ASDAdjoint.AdjointModel b a ha q index out).continuousOn.mono
      hCC).aestronglyMeasurable hC.measurableSet
  have hs : (∑ index : Fin p → Fin 4, ∑ out : Fin r,
      eLpNorm (KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b a q index out) 4 (volume.restrict C)) ≤ LC*Y := by
    calc
      _ ≤ ∑ _index : Fin p → Fin 4, ∑ _out : Fin r, LS*Y :=
        Finset.sum_le_sum (fun index _ => Finset.sum_le_sum (fun out _ => hcoef a ha hwa hwd index out))
      _ = _ := by simp only [LC,Finset.sum_mul]
  calc
    _ = eLpNorm wa 4 ((μ.restrict (extChartAt (𝓡 4) q).source).restrict
        ((extChartAt (𝓡 4) q) ⁻¹' C)) := by rw [actualInverseChart_image_restrict_eq G μ q C hCt]
    _ ≤ LM * eLpNorm (fun z => wa ((extChartAt (𝓡 4) q).symm z)) 4 (volume.restrict C) :=
      hmeasure wa hwa
    _ ≤ LM * (LR * ∑ index : Fin p → Fin 4, ∑ out : Fin r,
        eLpNorm (KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel b a q index out) 4 (volume.restrict C)) :=
      mul_le_mul_right (hreverse a 4 (by norm_num) hm hc) LM
    _ ≤ LM * (LR * (LC*Y)) := mul_le_mul_right (mul_le_mul_right hs LR) LM
    _ = _ := by simp only [mul_assoc,Y,wa]

#print axioms nativeAdjointTensorCoefficient_L4_compact_within
#print axioms nativeAdjointTensor_L4_compact_within

end KnotHolonomy.ContractRevision20261021.RestrictedPatchSobolev
