import KnotHolonomy.ContractRevision20261020.NativeOriginalSlabSobolev

/-! Compactness of the literal ambient time slab, including the removed
surface, turns uniform local patch inequalities into one slab inequality.
Every constant is chosen before the tensor. No compactness of the punctured
complement and no uniformity of infinitely many unrelated charts is used. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped Topology ENNReal
namespace KnotHolonomy.ContractRevision20261020.NativeCompactSlabGluing

theorem nativeLIntegral_finite_union_le
    {X ι : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ≥0∞) (s : Finset ι) (V : ι → Set X) :
    (∫⁻ x in ⋃ i ∈ s, V i, f x ∂μ) ≤ ∑ i ∈ s, ∫⁻ x in V i, f x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    exact (lintegral_union_le f (V i) (⋃ j ∈ s, V j)).trans (add_le_add le_rfl ih)

theorem nativeCompact_uniform_patch_integral_bound
    {X Y A : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    (μ : Measure X) (embed : X → Y) (K : Set Y) (hK : IsCompact K)
    (U : Set X) (hUK : embed '' U ⊆ K)
    (f : A → X → ℝ≥0∞) (energy : A → ℝ≥0∞)
    (hlocal : ∀ y ∈ K, ∃ (V : Set Y) (C : ℝ≥0∞),
      IsOpen V ∧ y ∈ V ∧ C < ⊤ ∧
      ∀ a, (∫⁻ x in embed ⁻¹' V ∩ U, f a x ∂μ) ≤ C * (energy a)^2) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ a, (∫⁻ x in U, f a x ∂μ) ≤ C * (energy a)^2 := by
  classical
  choose V C hVo hmem hC hbound using (fun y : K => hlocal y.val y.property)
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover V hVo (by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,hmem ⟨y,hy⟩⟩)
  refine ⟨∑ y ∈ s, C y,ENNReal.sum_lt_top.mpr (fun y _ => hC y),?_⟩
  intro a
  have hcover : U ⊆ ⋃ y ∈ s, (embed ⁻¹' V y ∩ U) := by
    intro x hx
    obtain ⟨y,hys,hy⟩ := mem_iUnion₂.mp (hs (hUK ⟨x,hx,rfl⟩))
    exact mem_iUnion₂.mpr ⟨y,hys,hy,hx⟩
  calc
    _ ≤ ∫⁻ x in ⋃ y ∈ s, (embed ⁻¹' V y ∩ U), f a x ∂μ := lintegral_mono_set hcover
    _ ≤ ∑ y ∈ s, ∫⁻ x in embed ⁻¹' V y ∩ U, f a x ∂μ :=
      nativeLIntegral_finite_union_le μ (f a) s _
    _ ≤ ∑ y ∈ s, C y * (energy a)^2 := Finset.sum_le_sum (fun y _ => hbound y a)
    _ = _ := (Finset.sum_mul _ _ _).symm

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open NativeTimeSlabCover NativeCovariantCalculus PositiveWeightSupply

variable {K : Representative} (d : ImmersedDisk K)

theorem actualAmbientTimeSlab_isCompact (n : ℕ) :
    IsCompact (nativeTimeSlab (actualAttachedTime d) n) := by
  apply (nativeAttachedTime_sublevel_isCompact d ((n : ℝ)+1)).of_isClosed_subset
  · exact isClosed_Icc.preimage (actualAttachedTime_continuous d)
  · intro p hp
    exact hp.2

variable {d} (G : Completion.Geometry d)
local instance nativeCompactSlabMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)

theorem actualTimeSlab_uniform_integral_bound
    {A : Type*} (μ : ASDGeometry.VolumeMeasure G) (n : ℕ)
    (f : A → ASDGeometry.Complement G → ℝ≥0∞) (energy : A → ℝ≥0∞)
    (hlocal : ∀ p ∈ nativeTimeSlab (actualAttachedTime d) n,
      ∃ (V : Set (Completion.Ambient d)) (C : ℝ≥0∞),
        IsOpen V ∧ p ∈ V ∧ C < ⊤ ∧
        ∀ a, (∫⁻ x in Subtype.val ⁻¹' V ∩ actualTimeSlab G n, f a x ∂μ) ≤
          C * (energy a)^2) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ a, (∫⁻ x in actualTimeSlab G n, f a x ∂μ) ≤ C * (energy a)^2 := by
  exact nativeCompact_uniform_patch_integral_bound μ
    (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d)
    (nativeTimeSlab (actualAttachedTime d) n) (actualAmbientTimeSlab_isCompact d n)
    (actualTimeSlab G n) (by rintro p ⟨q,hq,rfl⟩; exact hq) f energy hlocal

theorem nativeUniformSlabConstant_of_initial_and_tail
    {A : Type*} (lhs energy : ℕ → A → ℝ≥0∞)
    (C0 C1 Ct : ℝ≥0∞) (hC0 : C0 < ⊤) (hC1 : C1 < ⊤) (hCt : Ct < ⊤)
    (h0 : ∀ a, lhs 0 a ≤ C0 * (energy 0 a)^2)
    (h1 : ∀ a, lhs 1 a ≤ C1 * (energy 1 a)^2)
    (ht : ∀ n, 2 ≤ n → ∀ a, lhs n a ≤ Ct * (energy n a)^2) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ n a, lhs n a ≤ C * (energy n a)^2 := by
  refine ⟨C0+C1+Ct,ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨hC0,hC1⟩,hCt⟩,?_⟩
  intro n a
  rcases n with _ | _ | n
  · exact (h0 a).trans (mul_le_mul_left
      ((show C0 ≤ C0+C1 from le_self_add).trans le_self_add) _)
  · exact (h1 a).trans (mul_le_mul_left
      ((show C1 ≤ C0+C1 from le_add_self).trans le_self_add) _)
  · exact (ht (n+2) (by omega) a).trans (mul_le_mul_left
      (show Ct ≤ C0+C1+Ct from le_add_self) _)

end KnotHolonomy.ContractRevision20261020.NativeCompactSlabGluing
