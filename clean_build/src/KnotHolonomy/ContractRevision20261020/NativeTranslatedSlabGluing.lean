import KnotHolonomy.ContractRevision20261020.NativeCompactSlabGluing
import KnotHolonomy.ContractRevision20261020.NativeEndTranslationSlabs

/-! A finite cover is selected in one genuine compact ambient baseline
slab, including its surface. Every later integral is on the image of that
SAME baseline set under the actual translation. Thus the finite cover
constant precedes every translation and every tensor. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
open scoped Topology ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeTranslatedSlabGluing
open NativeCompactSlabGluing

theorem nativeCompact_translated_patch_integral_bound
    {X Y A I : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    (μ : Measure X) (embed : X → Y) (K : Set Y) (hK : IsCompact K)
    (U : Set X) (hUK : embed '' U ⊆ K) (translate : I → X → X)
    (f : A → X → ℝ≥0∞) (energy : I → A → ℝ≥0∞)
    (hlocal : ∀ y ∈ K, ∃ (V : Set Y) (C : ℝ≥0∞),
      IsOpen V ∧ y ∈ V ∧ C < ⊤ ∧ ∀ i a,
        (∫⁻ x in translate i '' (embed ⁻¹' V), f a x ∂μ) ≤ C * (energy i a) ^ (2 : ℕ)) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ i a,
      (∫⁻ x in translate i '' U, f a x ∂μ) ≤ C * (energy i a) ^ (2 : ℕ) := by
  classical
  choose V C hVo hmem hC hbound using (fun y : K => hlocal y.val y.property)
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover V hVo (by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,hmem ⟨y,hy⟩⟩)
  refine ⟨∑ y ∈ s, C y,ENNReal.sum_lt_top.mpr (fun y _ => hC y),?_⟩
  intro i a
  have hcover : translate i '' U ⊆ ⋃ y ∈ s, translate i '' (embed ⁻¹' V y) := by
    rintro x ⟨q,hq,rfl⟩
    obtain ⟨y,hys,hy⟩ := mem_iUnion₂.mp (hs (hUK ⟨q,hq,rfl⟩))
    exact mem_iUnion₂.mpr ⟨y,hys,⟨q,hy,rfl⟩⟩
  calc
    _ ≤ ∫⁻ x in ⋃ y ∈ s, translate i '' (embed ⁻¹' V y), f a x ∂μ :=
      lintegral_mono_set hcover
    _ ≤ ∑ y ∈ s, ∫⁻ x in translate i '' (embed ⁻¹' V y), f a x ∂μ :=
      nativeLIntegral_finite_union_le μ (f a) s _
    _ ≤ ∑ y ∈ s, C y * (energy i a) ^ (2 : ℕ) :=
      Finset.sum_le_sum (fun y _ => hbound y i a)
    _ = _ := (Finset.sum_mul _ _ _).symm

open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open PositiveWeightSupply NativeEndTranslationSlabs

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

def nativeAmbientEndTimeSlab (side : Bool) (a b : ℝ) : Set (Completion.Ambient d) :=
  {q | q ∈ actualEndOpen G side ∧ actualAttachedTime d q ∈ Icc a b}

/-- Compactness includes the SAME actual surface points. It comes from
the original closed time interval and the original sphere end map. -/
theorem nativeAmbientEndTimeSlab_isCompact (side : Bool) (a b : ℝ) (ha : 0 < a) :
    IsCompact (nativeAmbientEndTimeSlab G side a b) := by
  let f : UnitS3 × Icc a b → Completion.Ambient d := fun p =>
    ASDGeometry.openEndMap (d := d) side (p.1,⟨p.2.val,lt_of_lt_of_le ha p.2.property.1⟩)
  have hf : Continuous f := (actualOpenEnd_isOpenEmbedding G side).continuous.comp
    (continuous_fst.prodMk (continuous_snd.subtype_val.subtype_mk
      (fun p : UnitS3 × Icc a b => lt_of_lt_of_le ha p.2.property.1)))
  have heq : range f = nativeAmbientEndTimeSlab G side a b := by
    ext q
    constructor
    · rintro ⟨p,rfl⟩
      refine ⟨⟨(p.1,⟨p.2.val,lt_of_lt_of_le ha p.2.property.1⟩),rfl⟩,?_⟩
      change actualAttachedTime d (ASDGeometry.openEndMap (d := d) side
        (p.1,⟨p.2.val,lt_of_lt_of_le ha p.2.property.1⟩)) ∈ Icc a b
      rw [actualAttachedTime_openEnd_all]
      exact p.2.property
    · rintro ⟨⟨p,rfl⟩,hp⟩
      have hpt : p.2.val ∈ Icc a b := by
        simpa only [actualAttachedTime_openEnd_all] using hp
      refine ⟨(p.1,⟨p.2.val,hpt⟩),?_⟩
      rfl
  rw [← heq]
  exact isCompact_range hf

theorem nativePhysicalEndTimeSlab_val_image_subset (side : Bool) (a b : ℝ) :
    (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) ''
      nativePhysicalEndTimeSlab G side a b ⊆ nativeAmbientEndTimeSlab G side a b := by
  rintro p ⟨q,hq,rfl⟩
  exact hq

end KnotHolonomy.ContractRevision20261020.NativeTranslatedSlabGluing
