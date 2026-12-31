import KnotHolonomy.ProofExecution20261113.CompletionAttachTopology
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Maps.Basic

noncomputable section
open Set Function Filter Topology TopologicalSpace
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113.CompletionAttachTopology
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.CompletionSurfaceTopology
run_cmd do let e ← IO.getStderr; e.putStrLn "B75:BEGIN:NOT_PASS"; e.flush

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
local instance : Fact (Module.finrank ℝ E2 = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩

private theorem boundary_closed_embedding {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    {A : Set M} {B : Set N} {f : M → N} (hf : IsClosedEmbedding f)
    (hA : IsClosed A) (hAB : MapsTo f A B) :
    IsClosedEmbedding (Subtype.map f hAB) := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
  · exact hf.continuous.subtype_map hAB
  · intro x y h
    apply Subtype.ext
    exact hf.injective (congrArg Subtype.val h)
  · exact hf.isClosedMap.subtype_map hA hAB

run_cmd do let e ← IO.getStderr; e.putStrLn "B75:BOUNDARY_MAP:NOT_PASS"; e.flush

private theorem pieces_continuous {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    {A : Set M} {B : Set N} {f : M → N} (hf : Continuous f) (hAB : MapsTo f A B) :
    Continuous (Completion.piecesMap f hAB) := by
  have he : Completion.piecesMap f hAB =
      Sum.map f (Prod.map (Subtype.map f hAB) (id : Completion.EndTime → Completion.EndTime)) := by
    funext x
    cases x with
    | inl x => rfl
    | inr p => cases p; rfl
  rw [he]
  exact hf.sumMap ((hf.subtype_map hAB).prodMap continuous_id)

private theorem pieces_closed {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    {A : Set M} {B : Set N} {f : M → N} (hf : IsClosedEmbedding f)
    (hA : IsClosed A) (hAB : MapsTo f A B) : IsClosedMap (Completion.piecesMap f hAB) := by
  have he : Completion.piecesMap f hAB =
      Sum.map f (Prod.map (Subtype.map f hAB) (id : Completion.EndTime → Completion.EndTime)) := by
    funext x
    cases x with
    | inl x => rfl
    | inr p => cases p; rfl
  rw [he]
  exact hf.isClosedMap.sumMap (((boundary_closed_embedding hf hA hAB).prodMap
    IsClosedEmbedding.id).isClosedMap)

private theorem pieces_reflect_relation {M N : Type} {A : Set M} {B : Set N}
    {f : M → N} (hf : Injective f) (hAB : MapsTo f A B)
    (x y : Completion.Pieces M A)
    (h : (Completion.seamSetoid B).r (Completion.piecesMap f hAB x)
      (Completion.piecesMap f hAB y)) : (Completion.seamSetoid A).r x y := by
  apply (seamSetoid_iff M A x y).2
  rcases (seamSetoid_iff N B _ _).1 h with he | hs | hs
  · left
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        apply congrArg Sum.inl
        apply hf
        exact Sum.inl.inj he
      | inr y => cases he
    | inr x =>
      cases y with
      | inl y => cases he
      | inr y =>
        apply congrArg Sum.inr
        have hp := Sum.inr.inj he
        apply Prod.ext
        · apply Subtype.ext
          apply hf
          exact congrArg Subtype.val (congrArg Prod.fst hp)
        · exact congrArg (fun p : B × Completion.EndTime => p.2) hp
  · right; left
    rcases hs with ⟨b, hx, hy⟩
    cases x with
    | inr x => cases hx
    | inl x =>
      cases y with
      | inl y => cases hy
      | inr y =>
        have hb : (Subtype.map f hAB y.1) = b := congrArg Prod.fst (Sum.inr.inj hy)
        have ht : y.2 = Completion.endTimeZero := congrArg Prod.snd (Sum.inr.inj hy)
        have hxy : x = y.1.val := hf (by
          have h1 := Sum.inl.inj hx
          have h2 := congrArg Subtype.val hb
          exact h1.trans h2.symm)
        exact ⟨y.1, by simp [hxy], congrArg Sum.inr (Prod.ext rfl ht)⟩
  · right; right
    rcases hs with ⟨b, hy, hx⟩
    cases y with
    | inr y => cases hy
    | inl y =>
      cases x with
      | inl x => cases hx
      | inr x =>
        have hb : (Subtype.map f hAB x.1) = b := congrArg Prod.fst (Sum.inr.inj hx)
        have ht : x.2 = Completion.endTimeZero := congrArg Prod.snd (Sum.inr.inj hx)
        have hyx : y = x.1.val := hf (by
          have h1 := Sum.inl.inj hy
          have h2 := congrArg Subtype.val hb
          exact h1.trans h2.symm)
        exact ⟨x.1, by simp [hyx], congrArg Sum.inr (Prod.ext rfl ht)⟩

run_cmd do let e ← IO.getStderr; e.putStrLn "B75:PIECES:NOT_PASS"; e.flush

private theorem attach_closed_embedding {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [T2Space N] {A : Set M} {B : Set N} {f : M → N} (hf : IsClosedEmbedding f)
    (hA : IsClosed A) (hB : IsClosed B) (hAB : MapsTo f A B) :
    IsClosedEmbedding (Completion.attachMap f hAB) := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
  · change Continuous (Quotient.map (Completion.piecesMap f hAB) _)
    exact (pieces_continuous hf.continuous hAB).quotient_map' _
  · intro x y h
    obtain ⟨x, rfl⟩ := Quotient.exists_rep x
    obtain ⟨y, rfl⟩ := Quotient.exists_rep y
    apply Quotient.sound
    apply pieces_reflect_relation hf.injective hAB
    exact Quotient.exact h
  · intro C hC
    let qS : Completion.Pieces M A → Completion.Attach M A := Quotient.mk (Completion.seamSetoid A)
    let qT : Completion.Pieces N B → Completion.Attach N B := Quotient.mk (Completion.seamSetoid B)
    have hc : IsClosed (qS ⁻¹' C) := hC.preimage continuous_quotient_mk'
    have hp : IsClosed (Completion.piecesMap f hAB '' (qS ⁻¹' C)) := pieces_closed hf hA hAB _ hc
    have hq := attach_quotient_closed N B hB _ hp
    have heq : qT '' (Completion.piecesMap f hAB '' (qS ⁻¹' C)) =
        Completion.attachMap f hAB '' C := by
      ext z
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨qS x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨x, rfl⟩ := Quotient.exists_rep x
        exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact heq ▸ hq

run_cmd do let e ← IO.getStderr; e.putStrLn "B75:CLOSED_EMBEDDING:NOT_PASS"; e.flush

theorem completion_surface_closed_embedding :
    ∀ {K : Representative} (d : ImmersedDisk K), IsClosedEmbedding (Completion.surfaceMap d) := by
  intro K d
  exact attach_closed_embedding (globalProperTransform_isClosedEmbedding d)
    ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp))
    ((𝓡∂ 4).isClosed_boundary (n := ∞) (by simp))
    (Completion.properTransform_maps_boundary d)

run_cmd do let e ← IO.getStderr; e.putStrLn "B75:PREIMAGE:NOT_PASS"; e.flush

private theorem positive_end_rep {M N : Type} {A : Set M} {B : Set N}
    {f : M → N} (hAB : MapsTo f A B) (x : Completion.Pieces M A)
    (b : B) (t : Completion.EndTime) (ht : t ≠ Completion.endTimeZero)
    (h : Completion.attachMap f hAB (Quotient.mk (Completion.seamSetoid A) x) =
      Completion.endMap B (b, t)) :
    ∃ a : A, Subtype.map f hAB a = b := by
  have hr := Quotient.exact h
  rcases (seamSetoid_iff N B _ _).1 hr with he | hs | hs
  · cases x with
    | inl x => cases he
    | inr p =>
      have hp := Sum.inr.inj he
      exact ⟨p.1, congrArg Prod.fst hp⟩
  · rcases hs with ⟨a, _, hy⟩
    have ht' : t = Completion.endTimeZero := congrArg Prod.snd (Sum.inr.inj hy)
    exact (ht ht').elim
  · rcases hs with ⟨a, hx, _⟩
    cases hx

private theorem boundary_source_cases {K : Representative} (d : ImmersedDisk K)
    (a : Completion.SourceBoundary d) :
    (∃ z, a = Completion.outerSourceBoundary d z) ∨
    (∃ z, a = Completion.innerSourceBoundary d z) := by
  have ha := a.property
  change a.val ∈ (𝓡∂ 2).boundary (PuncturedSource d) at ha
  rw [← source_boundary_parametrizations] at ha
  rcases ha with ⟨z, hz⟩ | ⟨z, hz⟩
  · left; exact ⟨z, Subtype.ext hz.symm⟩
  · right; exact ⟨z, Subtype.ext hz.symm⟩

private theorem outer_boundary_injective {K : Representative} (d : ImmersedDisk K) :
    Injective (Completion.outerBoundary d) := by
  intro x y h
  have hh := (globalOuterCollar_isOpenEmbedding d).injective (congrArg Subtype.val h)
  exact congrArg Prod.fst hh

private theorem inner_boundary_injective {K : Representative} (d : ImmersedDisk K) :
    Injective (Completion.innerBoundary d) := by
  intro x y h
  have hh := (globalInnerCollar_isOpenEmbedding d).injective (congrArg Subtype.val h)
  exact congrArg Prod.fst hh

private theorem boundary_sides_ne {K : Representative} (d : ImmersedDisk K)
    (x y : UnitS3) : Completion.outerBoundary d x ≠ Completion.innerBoundary d y := by
  intro h
  apply Set.disjoint_left.mp (global_collar_ranges_disjoint d)
    ⟨(x, globalCollarTimeZero d), rfl⟩
  exact ⟨(y, globalCollarTimeZero d), (congrArg Subtype.val h).symm⟩

theorem completion_end_surface_preimages :
    ∀ {K : Representative} (d : ImmersedDisk K), Completion.outerOpenEnd d ⁻¹' range (Completion.surfaceMap d) = {p | p.1 ∈ range K} ∧ Completion.innerOpenEnd d ⁻¹' range (Completion.surfaceMap d) = {p | p.1 ∈ range unknotRepresentative} := by
  intro K d
  constructor
  · ext p
    constructor
    · rintro ⟨q, hq⟩
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      have ht : Completion.positiveTimeToEndTime p.2 ≠ Completion.endTimeZero := by
        intro h
        have hh := congrArg Subtype.val h
        have hp := p.2.property
        change (0 : ℝ) < (p.2 : ℝ) at hp
        change (p.2 : ℝ) = 0 at hh
        linarith
      obtain ⟨a, ha⟩ := positive_end_rep (Completion.properTransform_maps_boundary d) x
        (Completion.outerBoundary d p.1) (Completion.positiveTimeToEndTime p.2) ht hq
      rcases boundary_source_cases d a with ⟨z, rfl⟩ | ⟨z, rfl⟩
      · have hb : Completion.outerBoundary d (K z) = Completion.outerBoundary d p.1 := by
          change Completion.boundarySurfaceMap d (Completion.outerSourceBoundary d z) = _ at ha
          simpa only [Completion.boundarySurfaceMap_outer] using ha
        exact ⟨z, outer_boundary_injective d hb⟩
      · have hb : Completion.innerBoundary d (unknotRepresentative z) = Completion.outerBoundary d p.1 := by
          change Completion.boundarySurfaceMap d (Completion.innerSourceBoundary d z) = _ at ha
          simpa only [Completion.boundarySurfaceMap_inner] using ha
        exact (boundary_sides_ne d p.1 (unknotRepresentative z) hb.symm).elim
    · rintro ⟨z, hz⟩
      refine ⟨Completion.outerSurfaceEnd d (z, Completion.positiveTimeToEndTime p.2), ?_⟩
      simp [Completion.outerOpenEnd, hz]
  · ext p
    constructor
    · rintro ⟨q, hq⟩
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      have ht : Completion.positiveTimeToEndTime p.2 ≠ Completion.endTimeZero := by
        intro h
        have hh := congrArg Subtype.val h
        have hp := p.2.property
        change (0 : ℝ) < (p.2 : ℝ) at hp
        change (p.2 : ℝ) = 0 at hh
        linarith
      obtain ⟨a, ha⟩ := positive_end_rep (Completion.properTransform_maps_boundary d) x
        (Completion.innerBoundary d p.1) (Completion.positiveTimeToEndTime p.2) ht hq
      rcases boundary_source_cases d a with ⟨z, rfl⟩ | ⟨z, rfl⟩
      · have hb : Completion.outerBoundary d (K z) = Completion.innerBoundary d p.1 := by
          change Completion.boundarySurfaceMap d (Completion.outerSourceBoundary d z) = _ at ha
          simpa only [Completion.boundarySurfaceMap_outer] using ha
        exact (boundary_sides_ne d (K z) p.1 hb).elim
      · have hb : Completion.innerBoundary d (unknotRepresentative z) = Completion.innerBoundary d p.1 := by
          change Completion.boundarySurfaceMap d (Completion.innerSourceBoundary d z) = _ at ha
          simpa only [Completion.boundarySurfaceMap_inner] using ha
        exact ⟨z, inner_boundary_injective d hb⟩
    · rintro ⟨z, hz⟩
      refine ⟨Completion.innerSurfaceEnd d (z, Completion.positiveTimeToEndTime p.2), ?_⟩
      simp [Completion.innerOpenEnd, hz]

run_cmd do let e ← IO.getStderr; e.putStrLn "B75:WHOLE:NOT_PASS"; e.flush
run_cmd do let e ← IO.getStderr; e.putStrLn "B75:SOURCE_EOF:NOT_PASS"; e.flush
end KnotHolonomy.ProofExecution20261113.CompletionSurfaceTopology
