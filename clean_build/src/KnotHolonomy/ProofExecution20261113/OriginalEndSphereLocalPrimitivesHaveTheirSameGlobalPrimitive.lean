import KnotHolonomy.ProofExecution20261021.Task0304ExteriorCircleRealLift

noncomputable section

open Set Function Topology
open scoped ContinuousMap
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalEndSphereLocalPrimitivesHaveTheirSameGlobalPrimitive

universe u

/-- Globalize the same continuous local primitives on the underlying original end sphere.
The overlap condition is local on the actual intersection, including its components. -/
def ExpectedWholeB2335 : Prop :=
  let Y := KnotHolonomy.Unknotting.SphereChart.S3
  ∀ (I : Type u) (U : I → Set Y) (f : I → Y → ℝ) (p₀ : Y),
    (∀ i, IsOpen (U i)) →
    (∀ p : Y, ∃ i, p ∈ U i) →
    (∀ i, ContinuousOn (f i) (U i)) →
    (∀ i j (p : Y), p ∈ U i ∩ U j →
      ∃ W : Set Y, IsOpen W ∧ p ∈ W ∧ W ⊆ U i ∩ U j ∧
        ∀ q ∈ W, f i q - f j q = f i p - f j p) →
    ∃! g : C(Y, ℝ), g p₀ = 0 ∧
      ∀ i (p : Y), p ∈ U i →
        ∃ W : Set Y, IsOpen W ∧ p ∈ W ∧ W ⊆ U i ∧
          ∀ q ∈ W, g q - f i q = g p - f i p


private abbrev EndSphere := KnotHolonomy.Unknotting.SphereChart.S3

private structure PrimitivePoint {Y : Type*} {I : Type*} (U : I → Set Y) (f : I → Y → ℝ) where
  base : Y
  value : ℝ

section Covering

variable {Y : Type*} [TopologicalSpace Y] {I : Type*}
variable (U : I → Set Y) (f : I → Y → ℝ)

private def sheet (i : I) (c : ℝ) : Set (PrimitivePoint U f) :=
  {x | x.base ∈ U i ∧ x.value = f i x.base + c}

private def generators : Set (Set (PrimitivePoint U f)) :=
  {s | ∃ W : Set Y, IsOpen W ∧ s = PrimitivePoint.base ⁻¹' W} ∪
    range (fun ic : I × ℝ => sheet U f ic.1 ic.2)

private instance : TopologicalSpace (PrimitivePoint U f) :=
  TopologicalSpace.generateFrom (generators U f)

private theorem continuous_base : Continuous (PrimitivePoint.base : PrimitivePoint U f → Y) :=
  continuous_def.mpr fun W hW =>
    TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨W, hW, rfl⟩)

private theorem isOpen_sheet (i : I) (c : ℝ) : IsOpen (sheet U f i c) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨(i, c), rfl⟩)

private theorem continuous_sheet_section
    (hOverlap : ∀ i j (p : Y), p ∈ U i ∩ U j →
      ∃ W : Set Y, IsOpen W ∧ p ∈ W ∧ W ⊆ U i ∩ U j ∧
        ∀ q ∈ W, f i q - f j q = f i p - f j p)
    (i : I) (c : ℝ) :
    Continuous (fun p : U i => (⟨p.val, f i p.val + c⟩ : PrimitivePoint U f)) := by
  apply continuous_generateFrom_iff.mpr
  rintro V (⟨W, hW, rfl⟩ | ⟨⟨j, d⟩, rfl⟩)
  · exact hW.preimage continuous_subtype_val
  · apply isOpen_iff_forall_mem_open.mpr
    intro p hp
    change p.val ∈ U j ∧ f i p.val + c = f j p.val + d at hp
    obtain ⟨W, hW, hpW, hSub, hConst⟩ := hOverlap i j p.val ⟨p.property, hp.1⟩
    refine ⟨Subtype.val ⁻¹' W, ?_, hW.preimage continuous_subtype_val, hpW⟩
    intro q hq
    change q.val ∈ U j ∧ f i q.val + c = f j q.val + d
    exact ⟨(hSub hq).2, by linarith only [hConst q.val hq, hp.2]⟩

/-- Each chart gives an evenly covered neighborhood with one sheet per real shift. -/
private theorem covering_base
    (hOpen : ∀ i, IsOpen (U i))
    (hCover : ∀ p : Y, ∃ i, p ∈ U i)
    (hOverlap : ∀ i j (p : Y), p ∈ U i ∩ U j →
      ∃ W : Set Y, IsOpen W ∧ p ∈ W ∧ W ⊆ U i ∩ U j ∧
        ∀ q ∈ W, f i q - f j q = f i p - f j p) :
    IsCoveringMap (PrimitivePoint.base : PrimitivePoint U f → Y) := by
  let Shift := WithTopology ℝ (⊥ : TopologicalSpace ℝ)
  let : DiscreteTopology Shift := ⟨rfl⟩
  let : Nonempty Shift := ⟨WithTopology.toTopology _ 0⟩
  intro p
  obtain ⟨i, hp⟩ := hCover p
  let sheets (c : Shift) := sheet U f i c.ofTopology
  have hOpenIff (c : Shift) {W : Set Y} (hWU : W ⊆ U i) :
      IsOpen W ↔ IsOpen (PrimitivePoint.base ⁻¹' W ∩ sheets c) := by
    refine ⟨fun hW => (hW.preimage (continuous_base U f)).inter
      (isOpen_sheet U f i c.ofTopology), ?_⟩
    intro hW
    let s (q : U i) : PrimitivePoint U f := ⟨q.val, f i q.val + c.ofTopology⟩
    have hPre : IsOpen (s ⁻¹' (PrimitivePoint.base ⁻¹' W ∩ sheets c)) :=
      hW.preimage (continuous_sheet_section U f hOverlap i c.ofTopology)
    have hImage := (hOpen i).isOpenMap_subtype_val _ hPre
    have hEq : Subtype.val '' (s ⁻¹' (PrimitivePoint.base ⁻¹' W ∩ sheets c)) = W := by
      ext q
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx.1
      · intro hq
        exact ⟨⟨q, hWU hq⟩, ⟨hq, hWU hq, rfl⟩, rfl⟩
    exact hEq ▸ hImage
  have hInj (c : Shift) : (sheets c).InjOn PrimitivePoint.base := by
    rintro ⟨p₁, a₁⟩ h₁ ⟨p₂, a₂⟩ h₂ (hBase : p₁ = p₂)
    subst p₂
    change p₁ ∈ U i ∧ a₁ = f i p₁ + c.ofTopology at h₁
    change p₁ ∈ U i ∧ a₂ = f i p₁ + c.ofTopology at h₂
    rw [h₁.2, h₂.2]
  have hSurj (c : Shift) : (sheets c).SurjOn PrimitivePoint.base (U i) :=
    fun q hq => ⟨⟨q, f i q + c.ofTopology⟩, ⟨hq, rfl⟩, rfl⟩
  have hDisjoint : Pairwise (Disjoint on sheets) := by
    intro a b hab
    refine Set.disjoint_left.mpr fun x ha hb => hab ?_
    exact (WithTopology.ofTopology_injective _)
      (add_left_cancel (ha.2.symm.trans hb.2))
  have hExhaustive : PrimitivePoint.base ⁻¹' U i ⊆ ⋃ c : Shift, sheets c := by
    intro x hx
    refine mem_iUnion.mpr ⟨WithTopology.toTopology _ (x.value - f i x.base), hx, ?_⟩
    change x.value = f i x.base + (x.value - f i x.base)
    ring
  let : Nonempty (Y → PrimitivePoint U f) := ⟨fun q => ⟨q, 0⟩⟩
  let t := (hOpen i).trivializationDiscrete sheets (U i) hOpenIff hInj hSurj hDisjoint hExhaustive
  have hpBase : p ∈ t.baseSet := by
    simpa only [t, IsOpen.trivializationDiscrete_baseSet] using hp
  exact (IsEvenlyCovered.of_trivialization hpBase).to_isEvenlyCovered_preimage

end Covering

/-- The same local potentials determine one normalized global primitive on the actual end sphere. -/
theorem the_same_original_end_sphere_local_primitives_have_their_same_global_primitive :
    ExpectedWholeB2335.{u} := by
  change ∀ (I : Type u) (U : I → Set EndSphere) (f : I → EndSphere → ℝ) (p₀ : EndSphere), _
  intro I U f p₀ hOpen hCover hContinuous hOverlap
  let : SimplyConnectedSpace EndSphere :=
    KnotHolonomy.ProofExecution20261021.Task0304ExteriorCircleRealLift.unitS3_simplyConnected
  let : LocallyPathConnectedSpace EndSphere :=
    ChartedSpace.locallyPathConnectedSpace
      (KnotHolonomy.Unknotting.SphereChart.E3) EndSphere
  obtain ⟨L, ⟨hL₀, hLift⟩, hUnique⟩ :=
    (covering_base U f hOpen hCover hOverlap).existsUnique_continuousMap_lifts
      (ContinuousMap.id EndSphere) p₀ (⟨p₀, 0⟩ : PrimitivePoint U f) rfl
  have hBase (p : EndSphere) : (L p).base = p := congr_fun hLift p
  let primitive (p : EndSphere) := (L p).value
  have hLocal (i : I) (p : EndSphere) (hp : p ∈ U i) :
      ∃ W : Set EndSphere, IsOpen W ∧ p ∈ W ∧ W ⊆ U i ∧
        ∀ q ∈ W, primitive q - f i q = primitive p - f i p := by
    let c := primitive p - f i p
    let W := L ⁻¹' sheet U f i c
    have hW : IsOpen W := (isOpen_sheet U f i c).preimage L.continuous
    refine ⟨W, hW, ?_, ?_, ?_⟩
    · change (L p).base ∈ U i ∧ (L p).value = f i (L p).base + c
      rw [hBase p]
      exact ⟨hp, by dsimp only [c, primitive]; ring⟩
    · intro q hq
      change (L q).base ∈ U i ∧ (L q).value = f i (L q).base + c at hq
      simpa only [hBase q] using hq.1
    · intro q hq
      change (L q).base ∈ U i ∧ (L q).value = f i (L q).base + c at hq
      rw [hBase q] at hq
      change (L q).value - f i q = c
      linarith only [hq.2]
  have hCont : Continuous primitive := by
    apply continuous_iff_continuousAt.mpr
    intro p
    obtain ⟨i, hp⟩ := hCover p
    obtain ⟨W, hW, hpW, _, hEq⟩ := hLocal i p hp
    have hAt := (hContinuous i p hp).continuousAt ((hOpen i).mem_nhds hp)
    refine (hAt.add (continuousAt_const (y := primitive p - f i p))).congr ?_
    filter_upwards [hW.mem_nhds hpW] with q hq
    change f i q + (primitive p - f i p) = primitive q
    linarith only [hEq q hq]
  let g : C(EndSphere, ℝ) := ⟨primitive, hCont⟩
  refine ⟨g, ⟨congr_arg PrimitivePoint.value hL₀, hLocal⟩, ?_⟩
  rintro k ⟨hk₀, hkLocal⟩
  let graph (p : EndSphere) : PrimitivePoint U f := ⟨p, k p⟩
  have hGraph : Continuous graph := by
    apply continuous_generateFrom_iff.mpr
    rintro V (⟨W, hW, rfl⟩ | ⟨⟨i, c⟩, rfl⟩)
    · exact hW
    · apply isOpen_iff_forall_mem_open.mpr
      intro p hp
      change p ∈ U i ∧ k p = f i p + c at hp
      obtain ⟨W, hW, hpW, hSub, hEq⟩ := hkLocal i p hp.1
      refine ⟨W, ?_, hW, hpW⟩
      intro q hq
      change q ∈ U i ∧ k q = f i q + c
      exact ⟨hSub hq, by linarith only [hEq q hq, hp.2]⟩
  let K : C(EndSphere, PrimitivePoint U f) := ⟨graph, hGraph⟩
  have hK : K = L := hUnique K ⟨by change graph p₀ = _; simp only [graph, hk₀], rfl⟩
  apply ContinuousMap.ext
  intro p
  exact congr_arg (fun H : C(EndSphere, PrimitivePoint U f) => (H p).value) hK

end KnotHolonomy.ProofExecution20261113.OriginalEndSphereLocalPrimitivesHaveTheirSameGlobalPrimitive

end