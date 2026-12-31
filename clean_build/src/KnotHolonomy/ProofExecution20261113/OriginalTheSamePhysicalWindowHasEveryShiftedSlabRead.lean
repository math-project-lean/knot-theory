import KnotHolonomy.ProofExecution20261113.OriginalEveryUncutEndWindowHasTheSamePhysicalProductMeasure

noncomputable section

open Set Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise

set_option autoImplicit false
set_option Elab.async false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

open OriginalEveryUncutEndWindowHasTheSamePhysicalProductMeasure

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalWindowHasEveryShiftedSlabRead

universe u

private theorem translate_the_product_window
    {Y : Type*} [MeasurableSpace Y] (σ : Measure Y) [SFinite σ]
    (s : ℝ) (D : Set (ℝ × Y)) :
    let τ := fun p : ℝ × Y => (p.1 + s, p.2)
    let μ := (volume : Measure ℝ).prod σ
    Measurable τ ∧ Measure.map τ (μ.restrict D) = μ.restrict (τ '' D) := by
  intro τ μ
  have he : MeasurableEmbedding τ :=
    ((MeasurableEquiv.addRight s).prodCongr (MeasurableEquiv.refl Y)).measurableEmbedding
  have hp : MeasurePreserving τ μ μ :=
    (measurePreserving_add_right (volume : Measure ℝ) s).prod (MeasurePreserving.id σ)
  have h := he.restrict_map μ (τ '' D)
  rw [hp.map_eq, he.injective.preimage_image D] at h
  exact ⟨he.measurable, h.symm⟩

private theorem restrict_to_containing_slab
    {Y : Type*} [MeasurableSpace Y] (σ : Measure Y) [SFinite σ]
    (a b : ℝ) (D : Set (ℝ × Y)) (hD : D ⊆ Icc a b ×ˢ univ) :
    ((volume : Measure ℝ).prod σ).restrict D =
      (((volume : Measure ℝ).restrict (Icc a b)).prod σ).restrict D := by
  rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_restrict_of_subset hD]

/-- The same physical coordinate works before each time translation.
    Only containment of the translated image in the slab is needed. -/
theorem the_same_physical_window_has_every_shifted_slab_read :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    S.GeometryConditions →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      ActualUncutEndRead S e c →
      let j := fun x : NativeEndCylinder K e => (c x).val
      let d := endTimeProduct K e
      let U := nativeEndRegion S.completion e
      ∃ θ : NativeP S → ℝ × EndBase K e,
        Measurable θ ∧ (∀ x, θ (j x) = d x) ∧
        ∀ W : Set (NativeP S), W ⊆ U → ∀ s a b : ℝ,
          let τ := fun p : ℝ × EndBase K e => (p.1 + s, p.2)
          let ξ := τ ∘ θ
          let slabMeasure := ((volume : Measure ℝ).restrict (Icc a b)).prod (endBaseVolume K ν e)
          ξ '' W ⊆ Icc a b ×ˢ univ →
            Measure.map ξ (S.measure.restrict W) = slabMeasure.restrict (ξ '' W) ∧
            Measure.map ξ (S.measure.restrict W) ≤ slabMeasure := by
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro hS e c hc j d U
  obtain ⟨z⟩ := KnotHolonomy.Family.KnotComplement.complement_nonempty
    (ASDGeometry.endKnot (K := K) e)
  obtain ⟨θ, hm, hread, _, _, hwindow⟩ :=
    (every_uncut_end_window_has_the_same_physical_product_measure S hS e c hc).2 (0, z)
  refine ⟨θ, hm, hread, ?_⟩
  intro W hW s a b τ ξ slabMeasure hslab
  let σ := endBaseVolume K ν e
  letI : SFinite σ := by
    dsimp [σ, endBaseVolume]
    infer_instance
  let μ := (volume : Measure ℝ).prod σ
  have hθ : Measure.map θ (S.measure.restrict W) = μ.restrict (θ '' W) :=
    (hwindow W hW).2.2.2
  obtain ⟨hτ, hshift⟩ := translate_the_product_window σ s (θ '' W)
  have him : τ '' (θ '' W) = ξ '' W := Set.image_image τ θ W
  have heq : Measure.map ξ (S.measure.restrict W) = slabMeasure.restrict (ξ '' W) := by
    calc
      Measure.map ξ (S.measure.restrict W) =
          Measure.map τ (Measure.map θ (S.measure.restrict W)) :=
        (Measure.map_map hτ hm).symm
      _ = Measure.map τ (μ.restrict (θ '' W)) := congrArg (Measure.map τ) hθ
      _ = μ.restrict (τ '' (θ '' W)) := hshift
      _ = μ.restrict (ξ '' W) := congrArg (fun D => μ.restrict D) him
      _ = slabMeasure.restrict (ξ '' W) := restrict_to_containing_slab σ a b _ hslab
  exact ⟨heq, heq.le.trans Measure.restrict_le_self⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    S.GeometryConditions →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      ActualUncutEndRead S e c →
      let j := fun x : NativeEndCylinder K e => (c x).val
      let d := endTimeProduct K e
      let U := nativeEndRegion S.completion e
      ∃ θ : NativeP S → ℝ × EndBase K e,
        Measurable θ ∧ (∀ x, θ (j x) = d x) ∧
        ∀ W : Set (NativeP S), W ⊆ U → ∀ s a b : ℝ,
          let τ := fun p : ℝ × EndBase K e => (p.1 + s, p.2)
          let ξ := τ ∘ θ
          let slabMeasure := ((volume : Measure ℝ).restrict (Icc a b)).prod (endBaseVolume K ν e)
          ξ '' W ⊆ Icc a b ×ˢ univ →
            Measure.map ξ (S.measure.restrict W) = slabMeasure.restrict (ξ '' W) ∧
            Measure.map ξ (S.measure.restrict W) ≤ slabMeasure := the_same_physical_window_has_every_shifted_slab_read.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalWindowHasEveryShiftedSlabRead
