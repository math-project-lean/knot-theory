import KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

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

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryUncutEndWindowHasTheSamePhysicalProductMeasure

universe u

open private original_b2238_regions_supply_their_actual_uncut_b2481_reads from
  KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

/- The measurable extension is global, but both injectivity and change of
   variables will be used only on the actual region. In particular the
   exterior value need not avoid the image of the cylinder. -/
section Coordinates

variable {C P Y : Type*} [MeasurableSpace C] [MeasurableSpace P] [MeasurableSpace Y]
  {j : C → P} {d : C → Y} {U : Set P}

private theorem extension_on_the_region
    (hj : MeasurableEmbedding j)
    (hd : MeasurableEmbedding d)
    (hr : Set.range j = U)
    (y₀ : Y) :
    ∃ θ : P → Y,
      Measurable θ ∧
      (∀ x, θ (j x) = d x) ∧
      (∀ q, q ∉ U → θ q = y₀) ∧
      Set.InjOn θ U := by
  let fallback : P → Y := fun _ => y₀
  let θ := Function.extend j d fallback
  have hm : Measurable θ :=
    hj.measurable_extend hd.measurable measurable_const
  have hread (x : C) : θ (j x) = d x :=
    hj.injective.extend_apply d fallback x
  have hoff (q : P) (hq : q ∉ U) : θ q = y₀ := by
    have hn : q ∉ Set.range j := by
      rw [hr]
      exact hq
    exact Function.extend_apply' d fallback q hn
  refine ⟨θ, hm, hread, hoff, ?_⟩
  intro q hq r hr' heq
  rw [← hr] at hq hr'
  obtain ⟨x, rfl⟩ := hq
  obtain ⟨y, rfl⟩ := hr'
  have hdxy : d x = d y :=
    (hread x).symm.trans (heq.trans (hread y))
  exact congrArg j (hd.injective hdxy)

/- Only surjectivity onto U is used here. In the reverse inclusion there
   is no reason to inspect the extension outside U. -/
omit [MeasurableSpace C] [MeasurableSpace P] [MeasurableSpace Y] in
private theorem image_in_cylinder_coordinates
    (hr : Set.range j = U)
    {θ : P → Y} (hread : ∀ x, θ (j x) = d x)
    {W : Set P} (hW : W ⊆ U) :
    θ '' W = d '' (j ⁻¹' W) := by
  apply Set.Subset.antisymm
  · rintro p ⟨q, hq, rfl⟩
    have hqj : q ∈ Set.range j := by
      rw [hr]
      exact hW hq
    obtain ⟨x, rfl⟩ := hqj
    exact ⟨x, hq, (hread x).symm⟩
  · rintro p ⟨x, hx, rfl⟩
    exact ⟨j x, hx, hread x⟩

/- Pull the restriction back through j before changing coordinates.
   The embedding form of restrict_map is essential for arbitrary W. -/
private theorem physical_window_as_cylinder_restriction
    (hj : MeasurableEmbedding j)
    {ρ : Measure C} {η : Measure P}
    (hpush : Measure.map j ρ = η.restrict U)
    {W : Set P} (hW : W ⊆ U) :
    η.restrict W = Measure.map j (ρ.restrict (j ⁻¹' W)) := by
  calc
    η.restrict W = (η.restrict U).restrict W :=
      (Measure.restrict_restrict_of_subset hW).symm
    _ = (Measure.map j ρ).restrict W :=
      congrArg (fun m : Measure P => m.restrict W) hpush.symm
    _ = Measure.map j (ρ.restrict (j ⁻¹' W)) :=
      hj.restrict_map ρ W

/- The second restriction lives in the full target measure. The image
   is contained in V pointwise, even for a nonmeasurable cylinder set. -/
private theorem cylinder_window_as_target_restriction
    (hd : MeasurableEmbedding d)
    {ρ : Measure C} {μ : Measure Y} {V : Set Y}
    (hpush : Measure.map d ρ = μ.restrict V)
    (A : Set C) (hA : d '' A ⊆ V) :
    Measure.map d (ρ.restrict A) = μ.restrict (d '' A) := by
  have hpre : d ⁻¹' (d '' A) = A :=
    hd.injective.preimage_image A
  have hemb := hd.restrict_map ρ (d '' A)
  rw [hpre] at hemb
  calc
    Measure.map d (ρ.restrict A) = (Measure.map d ρ).restrict (d '' A) :=
      hemb.symm
    _ = (μ.restrict V).restrict (d '' A) :=
      congrArg (fun m : Measure Y => m.restrict (d '' A)) hpush
    _ = μ.restrict (d '' A) :=
      Measure.restrict_restrict_of_subset hA

private theorem transport_between_the_two_embeddings
    (hj : MeasurableEmbedding j)
    (hd : MeasurableEmbedding d)
    {ρ : Measure C} {η : Measure P} {μ : Measure Y} {V : Set Y}
    (hjρ : Measure.map j ρ = η.restrict U)
    (hdρ : Measure.map d ρ = μ.restrict V)
    {θ : P → Y} (hm : Measurable θ)
    (hread : ∀ x, θ (j x) = d x)
    {W : Set P} (hW : W ⊆ U)
    (him : θ '' W = d '' (j ⁻¹' W))
    (hV : θ '' W ⊆ V) :
    Measure.map θ (η.restrict W) = μ.restrict (θ '' W) := by
  let A := j ⁻¹' W
  have hA : d '' A ⊆ V := by
    rw [him] at hV
    exact hV
  have hcomp : θ ∘ j = d := funext hread
  have hsource : η.restrict W = Measure.map j (ρ.restrict A) :=
    physical_window_as_cylinder_restriction hj hjρ hW
  have htarget : Measure.map d (ρ.restrict A) = μ.restrict (d '' A) :=
    cylinder_window_as_target_restriction hd hdρ A hA
  calc
    Measure.map θ (η.restrict W) =
        Measure.map θ (Measure.map j (ρ.restrict A)) :=
      congrArg (Measure.map θ) hsource
    _ = Measure.map (θ ∘ j) (ρ.restrict A) :=
      Measure.map_map hm hj.measurable
    _ = Measure.map d (ρ.restrict A) :=
      congrArg (fun f : C → Y => Measure.map f (ρ.restrict A)) hcomp
    _ = μ.restrict (d '' A) := htarget
    _ = μ.restrict (θ '' W) :=
      congrArg (fun B : Set Y => μ.restrict B) him.symm

end Coordinates

/- The chart supplied by the geometry and the requested chart agree as
   maps to the complement. Comparing the ambient points first avoids
   any choice of a new parametrization of the base. -/
private theorem same_native_end_points
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (e : Bool)
    (c c' : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e))
    (hc : ActualUncutEndRead S e c)
    (hc' : ActualUncutEndRead S e c') :
    (fun x => (c x).val) = (fun x => (c' x).val) := by
  funext x
  apply Subtype.ext
  exact (hc.1 x).trans (hc'.1 x).symm

private theorem range_of_native_coordinates
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (e : Bool)
    (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)) :
    Set.range (fun x => (c x).val) = nativeEndRegion S.completion e := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    exact (c x).property
  · intro hq
    let z : ↥(nativeEndRegion S.completion e) := ⟨q, hq⟩
    refine ⟨c.symm z, ?_⟩
    exact congrArg Subtype.val (c.apply_symm_apply z)

/- The actual end measure has the time restriction on its first
   factor. This is also a restriction of the full product on the
   original real line, with the entire knot complement as second factor. -/
private theorem uncut_product_support
    (K : Representative) (ν : ℕ) (e : Bool) :
    uncutRealTimeProduct K ν e =
      ((volume : Measure ℝ).prod (endBaseVolume K ν e)).restrict
        (Ioi (1 : ℝ) ×ˢ (univ : Set (EndBase K e))) := by
  letI : SFinite (endBaseVolume K ν e) := by
    dsimp [endBaseVolume]
    infer_instance
  unfold uncutRealTimeProduct
  rw [Measure.restrict_prod_eq_prod_univ]

private theorem physical_time_of_window
    {K : Representative} {e : Bool}
    {P : Type*} {θ : P → ℝ × EndBase K e} {W : Set P}
    {A : Set (NativeEndCylinder K e)}
    (him : θ '' W = endTimeProduct K e '' A) :
    θ '' W ⊆ Ioi (1 : ℝ) ×ˢ (univ : Set (EndBase K e)) := by
  rw [him]
  rintro p ⟨x, _, rfl⟩
  exact ⟨x.2.property, Set.mem_univ _⟩

/-- A single measurable coordinate reads every window of the given
physical end, with the exact product restriction on its image. -/
theorem every_uncut_end_window_has_the_same_physical_product_measure :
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
      let μ := (volume : Measure ℝ).prod (endBaseVolume K ν e)
      let U := nativeEndRegion S.completion e
      IsOpen U ∧ ∀ y₀ : ℝ × EndBase K e, ∃ θ : NativeP S → ℝ × EndBase K e,
        Measurable θ ∧ (∀ x, θ (j x) = d x) ∧ (∀ q, q ∉ U → θ q = y₀) ∧
        Set.InjOn θ U ∧
        ∀ W : Set (NativeP S), W ⊆ U →
          θ '' W = d '' (j ⁻¹' W) ∧ (∀ p ∈ θ '' W, 1 < p.1) ∧
          (MeasurableSet W → MeasurableSet (θ '' W)) ∧
          Measure.map θ (S.measure.restrict W) = μ.restrict (θ '' W) := by
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro hS e c hc j d μ U
  obtain ⟨hopen, _, c', hread'⟩ :=
    original_b2238_regions_supply_their_actual_uncut_b2481_reads S hS
  have hjj : j = (fun x => (c' e x).val) :=
    same_native_end_points S e c (c' e) hc (hread' e)
  have hr : Set.range j = U :=
    range_of_native_coordinates S e c
  let ρ := nativeEndCylinderVolume K ν e
  let V := Ioi (1 : ℝ) ×ˢ (univ : Set (EndBase K e))
  have hj : MeasurableEmbedding j := hc.2.2.1
  have hd : MeasurableEmbedding d := hc.2.1
  have hjρ : Measure.map j ρ = S.measure.restrict U := by
    rw [hjj]
    exact (hread' e).2.2.2.2
  have hdρ : Measure.map d ρ = μ.restrict V :=
    hc.2.2.2.1.trans (uncut_product_support K ν e)
  refine ⟨hopen e, ?_⟩
  intro y₀
  obtain ⟨θ, hm, hread, hoff, hinj⟩ :=
    extension_on_the_region hj hd hr y₀
  refine ⟨θ, hm, hread, hoff, hinj, ?_⟩
  intro W hW
  have him : θ '' W = d '' (j ⁻¹' W) :=
    image_in_cylinder_coordinates hr hread hW
  have hV : θ '' W ⊆ V :=
    physical_time_of_window (K := K) (e := e) (A := j ⁻¹' W) him
  refine ⟨him, ?_, ?_, ?_⟩
  · intro p hp
    exact (hV hp).1
  · intro hmeas
    rw [him]
    exact hd.measurableSet_image.mpr (hj.measurable hmeas)
  · exact transport_between_the_two_embeddings hj hd hjρ hdρ hm hread hW him hV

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
      let μ := (volume : Measure ℝ).prod (endBaseVolume K ν e)
      let U := nativeEndRegion S.completion e
      IsOpen U ∧ ∀ y₀ : ℝ × EndBase K e, ∃ θ : NativeP S → ℝ × EndBase K e,
        Measurable θ ∧ (∀ x, θ (j x) = d x) ∧ (∀ q, q ∉ U → θ q = y₀) ∧
        Set.InjOn θ U ∧
        ∀ W : Set (NativeP S), W ⊆ U →
          θ '' W = d '' (j ⁻¹' W) ∧ (∀ p ∈ θ '' W, 1 < p.1) ∧
          (MeasurableSet W → MeasurableSet (θ '' W)) ∧
          Measure.map θ (S.measure.restrict W) = μ.restrict (θ '' W) := every_uncut_end_window_has_the_same_physical_product_measure.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryUncutEndWindowHasTheSamePhysicalProductMeasure
