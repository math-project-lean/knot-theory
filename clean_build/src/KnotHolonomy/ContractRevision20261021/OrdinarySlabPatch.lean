import KnotHolonomy.ContractRevision20261021.OrdinaryPatchSobolev
import KnotHolonomy.ContractRevision20261020.NativeLocalSobolevEnergy
import KnotHolonomy.ContractRevision20261020.NativeTimeSlabCover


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
namespace KnotHolonomy.ContractRevision20261021.OrdinarySlabPatch
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261020.NativeMetricVolume

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates KnotHolonomy.ContractRevision20261020.NativeMetricVolume KnotHolonomy.ContractRevision20261020.NativeTimeSlabCover
open KnotHolonomy.ContractRevision20261020.NativeLocalSobolevEnergy KnotHolonomy.ContractRevision20261020.PositiveWeightSupply

universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
local instance nativeOrdinarySlabMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)
local instance nativeOrdinarySlabBorel : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

theorem nativeAdjointTensor_ordinary_slab_patch
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) :
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (A : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)),
      CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
      ∀ (q : ASDGeometry.Complement G) (p n : ℕ), q ∈ actualTimeSlab G n →
      ∃ (V : Set (Completion.Ambient d)) (L : ℝ≥0∞),
        IsOpen V ∧ q.val ∈ V ∧ L < ⊤ ∧
        ∀ (a : KnotHolonomy.FullContracts20261013.CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
          (ha : KnotHolonomy.FullContracts20261013.CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a),
          AEStronglyMeasurable (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a) μ →
          AEStronglyMeasurable (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
            (nativeCovariantTensor ASDAdjoint.AdjointModel g A a ha)) μ →
          (∫⁻ x in Subtype.val ⁻¹' V ∩ actualTimeSlab G n,
            ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a x‖ₑ^4 ∂μ) ≤
              L * (∫⁻ x in actualExpandedTimeSlab G n,
                ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a x‖ₑ^2 +
                ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
                  (nativeCovariantTensor ASDAdjoint.AdjointModel g A a ha) x‖ₑ^2 ∂μ)^2 := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro A hA q p n hq
  let W : Set (ASDGeometry.Complement G) :=
    (fun x => actualAttachedTime d x.val) ⁻¹' Ioo ((n : ℝ)-1) ((n : ℝ)+2)
  have hW : IsOpen W := isOpen_Ioo.preimage
    ((actualAttachedTime_continuous d).comp continuous_subtype_val)
  have hqW : q ∈ W := by
    change (n : ℝ) ≤ actualAttachedTime d q.val ∧
      actualAttachedTime d q.val ≤ (n : ℝ)+1 at hq
    change (n : ℝ)-1 < actualAttachedTime d q.val ∧
      actualAttachedTime d q.val < (n : ℝ)+2
    constructor <;> linarith [hq.1,hq.2]
  have hWX : W ⊆ actualExpandedTimeSlab G n := fun _ hx => ⟨hx.1.le,hx.2.le⟩
  obtain ⟨U,hU,hqU,hUW,C,hC,hbound⟩ := KnotHolonomy.ContractRevision20261021.OrdinaryPatchSobolev.nativeAdjointTensor_L4_neighborhood_within
    G g μ E J b hμ A hA q p W hW hqW
  let V := (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) '' U
  have hV : IsOpen V := G.complementOpen.isOpen.isOpenMap_subtype_val U hU
  have hpre : (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) ⁻¹' V = U := by
    ext x
    constructor
    · rintro ⟨y,hy,hyx⟩
      exact (Subtype.val_injective hyx) ▸ hy
    · intro hx
      exact ⟨x,hx,rfl⟩
  refine ⟨V,16 * C ^ 4,hV,⟨q,hqU,rfl⟩,
    nativeLocalEnergyConstant_lt_top C (lt_top_iff_ne_top.mpr hC),?_⟩
  intro a ha hwa hwd
  have hnorm : eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a) 4
      (μ.restrict U) ≤ C *
        (eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a) 2
          (μ.restrict (actualExpandedTimeSlab G n)) +
          eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
            (nativeCovariantTensor ASDAdjoint.AdjointModel g A a ha)) 2
              (μ.restrict (actualExpandedTimeSlab G n))) :=
    (hbound a ha hwa hwd).trans (mul_le_mul_right (add_le_add
      (eLpNorm_mono_measure _ (Measure.restrict_mono_set μ hWX))
      (eLpNorm_mono_measure _ (Measure.restrict_mono_set μ hWX))) C)
  have henergy := nativeLocalEnergy_bound_of_L4_norm_bound μ
    (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a)
    (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1)
      (nativeCovariantTensor ASDAdjoint.AdjointModel g A a ha))
    hwa hwd U (actualExpandedTimeSlab G n) C hnorm
  exact (lintegral_mono_set (by rw [hpre]; exact inter_subset_left)).trans henergy

#print axioms nativeAdjointTensor_ordinary_slab_patch

end KnotHolonomy.ContractRevision20261021.OrdinarySlabPatch
