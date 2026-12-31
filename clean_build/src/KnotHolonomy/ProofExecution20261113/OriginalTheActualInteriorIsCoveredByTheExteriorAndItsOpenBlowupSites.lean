import KnotHolonomy.ProofExecution20261113.CompletionAmbientSmoothAtlas

noncomputable section
open Set Function Manifold
open scoped Classical _root_.Topology Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.CompletionSeamTopology
open KnotHolonomy.ProofExecution20261113.CompletionAmbientSmoothAtlas
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualInteriorIsCoveredByTheExteriorAndItsOpenBlowupSites

private theorem open_into_subtype {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {f : Y → Z} (hf : _root_.Topology.IsOpenEmbedding f)
    (s : Set Z) (hs : ∀ y, f y ∈ s) :
    _root_.Topology.IsOpenEmbedding (fun y => (⟨f y, hs y⟩ : s)) := by
  exact .of_continuous_injective_isOpenMap (hf.continuous.codRestrict hs)
    (fun _ _ h => hf.injective (congrArg Subtype.val h)) (hf.isOpenMap.codRestrict hs)

private theorem exterior_interior {K : Representative} (d : ImmersedDisk K)
    (q : globalExteriorOpen d) :
    (𝓡∂ 4).IsInteriorPoint (globalExteriorInclusion d q) ↔
      q.val.val ∈ interior (PuncturedSpace d) := by
  rw [(𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint, globalExterior_boundary_iff,
    ← (𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint, oldShell_interior_iff]

private theorem lift_into_core {K : Representative} (d : ImmersedDisk K)
    {Y : Type} [TopologicalSpace Y] (f : Y → GlobalBlowup d)
    (hf : _root_.Topology.IsOpenEmbedding f)
    (hi : ∀ y, (𝓡∂ 4).IsInteriorPoint (f y)) :
    _root_.Topology.IsOpenEmbedding (fun y => Completion.ambientCore d (f y)) ∧
      Set.range (fun y => Completion.ambientCore d (f y)) ⊆ Set.range (ambientInteriorMap d) := by
  have h := open_into_subtype hf {p : GlobalBlowup d | (𝓡∂ 4).IsInteriorPoint p} hi
  refine ⟨(ambientInteriorMap_open d).comp h, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact ⟨⟨f y, hi y⟩, rfl⟩

theorem the_actual_interior_is_covered_by_the_exterior_and_its_open_blowup_sites :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let X := Completion.Ambient d
    let U := Set.range (CompletionAmbientSmoothAtlas.ambientInteriorMap d)
    let A := interior (PuncturedSpace d) \ ⋃ y : ActualDoublePoint d, gluingInnerClosed d y
    let gi : ↥A → X := fun x => Completion.ambientCore d
      (globalExteriorInclusion d ⟨⟨x.val, interior_subset x.property.1⟩, x.property.2⟩)
    let gj : (y : ActualDoublePoint d) → globalLocalOpen d y → X :=
      fun y z => Completion.ambientCore d (globalLocalSiteInclusion d y z)
    let W := Set.range gi
    let V := fun y => Set.range (gj y)
    IsOpen A ∧ _root_.Topology.IsOpenEmbedding gi ∧
    (∀ y, _root_.Topology.IsOpenEmbedding (gj y)) ∧
    Pairwise (fun i j => Disjoint (V i) (V j)) ∧
    (∀ x ∈ U, x ∈ W ∨ ∃ y, x ∈ V y) ∧ W ⊆ U ∧ (∀ y, V y ⊆ U) := by
  intro K d X U A gi gj W V
  have hA : IsOpen A :=
    isOpen_interior.sdiff (isCompact_iUnion (fun y => gluingInnerClosed_isCompact d y)).isClosed
  let exterior : ↥A → globalExteriorOpen d :=
    fun x => ⟨⟨x.val, interior_subset x.property.1⟩, x.property.2⟩
  have hShell := open_into_subtype hA.isOpenEmbedding_subtypeVal (PuncturedSpace d)
    (fun x => interior_subset x.property.1)
  have hExterior : _root_.Topology.IsOpenEmbedding exterior :=
    open_into_subtype hShell (globalExteriorOpen d : Set (PuncturedSpace d))
      (fun x => x.property.2)
  have hW : _root_.Topology.IsOpenEmbedding gi ∧ W ⊆ U :=
    lift_into_core d (globalExteriorInclusion d ∘ exterior)
      ((globalExteriorInclusion_isOpenEmbedding d).comp hExterior)
      (fun x => (exterior_interior d (exterior x)).mpr x.property.1)
  have hV : ∀ y, _root_.Topology.IsOpenEmbedding (gj y) ∧ V y ⊆ U :=
    fun y => lift_into_core d (globalLocalSiteInclusion d y)
      (globalLocalSiteInclusion_isOpenEmbedding d y) (globalLocalSite_interior d y)
  refine ⟨hA, hW.1, fun y => (hV y).1, ?_, ?_, hW.2, fun y => (hV y).2⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    have eq : globalLocalInclusion d ⟨j, w⟩ = globalLocalInclusion d ⟨i, z⟩ :=
      (completion_core_embeddings d).1.injective hw
    have he : (⟨j, w⟩ : GlobalLocalPieces d) = ⟨i, z⟩ :=
      globalLocalInclusion_injective d eq
    exact hij (congrArg Sigma.fst he.symm)
  · rintro _ ⟨p, rfl⟩
    obtain ⟨q, hq⟩ := globalBlowupQuotient_surjective d p.val
    cases q with
    | inl a =>
      change globalExteriorInclusion d a = p.val at hq
      have hi : (𝓡∂ 4).IsInteriorPoint (globalExteriorInclusion d a) := hq.symm ▸ p.property
      let x : ↥A := ⟨a.val.val, (exterior_interior d a).mp hi, a.property⟩
      exact Or.inl ⟨x, congrArg (Completion.ambientCore d) hq⟩
    | inr b =>
      obtain ⟨y, z⟩ := b
      exact Or.inr ⟨y, z, congrArg (Completion.ambientCore d) hq⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let X := Completion.Ambient d
    let U := Set.range (CompletionAmbientSmoothAtlas.ambientInteriorMap d)
    let A := interior (PuncturedSpace d) \ ⋃ y : ActualDoublePoint d, gluingInnerClosed d y
    let gi : ↥A → X := fun x => Completion.ambientCore d
      (globalExteriorInclusion d ⟨⟨x.val, interior_subset x.property.1⟩, x.property.2⟩)
    let gj : (y : ActualDoublePoint d) → globalLocalOpen d y → X :=
      fun y z => Completion.ambientCore d (globalLocalSiteInclusion d y z)
    let W := Set.range gi
    let V := fun y => Set.range (gj y)
    IsOpen A ∧ _root_.Topology.IsOpenEmbedding gi ∧
    (∀ y, _root_.Topology.IsOpenEmbedding (gj y)) ∧
    Pairwise (fun i j => Disjoint (V i) (V j)) ∧
    (∀ x ∈ U, x ∈ W ∨ ∃ y, x ∈ V y) ∧ W ⊆ U ∧ (∀ y, V y ⊆ U) := the_actual_interior_is_covered_by_the_exterior_and_its_open_blowup_sites

end KnotHolonomy.ProofExecution20261113.OriginalTheActualInteriorIsCoveredByTheExteriorAndItsOpenBlowupSites
