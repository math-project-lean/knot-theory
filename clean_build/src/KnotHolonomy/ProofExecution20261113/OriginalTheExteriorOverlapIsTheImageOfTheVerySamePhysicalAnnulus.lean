import KnotHolonomy.ProofExecution20261113.OriginalTheActualInteriorIsCoveredByTheExteriorAndItsOpenBlowupSites
import KnotHolonomy.ProofExecution20261113.OriginalThePunctureAndEveryDoublePointGiveExactlyTheDisjointExteriorHoles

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

open KnotHolonomy.ProofExecution20261113.OriginalTheActualInteriorIsCoveredByTheExteriorAndItsOpenBlowupSites
open KnotHolonomy.ProofExecution20261113.OriginalThePunctureAndEveryDoublePointGiveExactlyTheDisjointExteriorHoles

namespace KnotHolonomy.ProofExecution20261113.OriginalTheExteriorOverlapIsTheImageOfTheVerySamePhysicalAnnulus

private theorem site_overlap_iff {K : Representative} (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (q : globalExteriorOpen d) :
    Completion.ambientCore d (globalExteriorInclusion d q) ∈
      Set.range (fun z => Completion.ambientCore d (globalLocalSiteInclusion d y z)) ↔
    q.val.val ∈ (disjointDoublePointSites d y).chart ''
      Metric.ball 0 (disjointDoublePointSites d y).radius := by
  let s := disjointDoublePointSites d y
  have hBall : normalizedSiteChart s '' Metric.ball 0 s.radius =
      s.chart '' Metric.ball 0 s.radius :=
    normalizedSiteChart_coordinateBall s s.radius
  change _ ↔ q.val.val ∈ s.chart '' Metric.ball 0 s.radius
  rw [← hBall]
  constructor
  · rintro ⟨z, hz⟩
    have hq : globalExteriorInclusion d q = globalLocalInclusion d ⟨y, z⟩ :=
      (completion_core_embeddings d).1.injective hz.symm
    have he := (globalExterior_local_eq_iff d q ⟨y, z⟩).mp hq
    have hn : ‖realBlowdown z.val‖ < s.radius := z.property
    exact ⟨realBlowdown z.val, by simpa [Metric.mem_ball, dist_zero_right] using hn, he.symm⟩
  · rintro ⟨v, hv, he⟩
    have hv0 : v ≠ 0 := by
      intro h
      subst v
      exact globalExterior_ne_center d q y (he.symm.trans (normalizedSiteChart_zero s))
    have hinv := realBlowdown_inverse v hv0
    have hn : ‖realBlowdown (realBlowdownInverse v)‖ < s.radius := by
      rw [hinv]
      simpa [Metric.mem_ball, dist_zero_right] using hv
    let z : globalLocalOpen d y := ⟨realBlowdownInverse v, hn⟩
    have hq : globalExteriorInclusion d q = globalLocalInclusion d ⟨y, z⟩ := by
      apply (globalExterior_local_eq_iff d q ⟨y, z⟩).mpr
      change q.val.val = normalizedSiteChart s (realBlowdown (realBlowdownInverse v))
      rw [hinv]
      exact he.symm
    exact ⟨z, congrArg (Completion.ambientCore d) hq.symm⟩

private theorem connected_overlap {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (A B : Set Y) (f : ↥A → Z) (V : Set Z)
    (hc : IsConnected (A ∩ B)) (hf : Continuous f)
    (hV : ∀ q : ↥A, f q ∈ V ↔ q.val ∈ B) :
    IsConnected (Set.range f ∩ V) := by
  let inc : ↥(A ∩ B) → ↥A := fun q => ⟨q.val, q.property.1⟩
  have hi : Continuous inc := continuous_subtype_val.subtype_mk _
  have he : Set.range f ∩ V = Set.range (f ∘ inc) := by
    ext z
    constructor
    · rintro ⟨⟨q, rfl⟩, hv⟩
      exact ⟨⟨q.val, q.property, (hV q).mp hv⟩, rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨⟨inc q, rfl⟩, (hV (inc q)).mpr q.property.2⟩
  let _ : ConnectedSpace ↥(A ∩ B) := isConnected_iff_connectedSpace.mp hc
  rw [he]
  exact isConnected_range (hf.comp hi)

theorem the_exterior_overlap_is_the_image_of_the_very_same_physical_annulus :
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
    (∀ x ∈ U, x ∈ W ∨ ∃ y, x ∈ V y) ∧ W ⊆ U ∧ (∀ y, V y ⊆ U) ∧
      ∀ y, IsConnected (W ∩ V y) := by
  intro K d X U A gi gj W V
  obtain ⟨ha, hi, hj, hp, hu, hw, hv⟩ :=
    the_actual_interior_is_covered_by_the_exterior_and_its_open_blowup_sites d
  refine ⟨ha, hi, hj, hp, hu, hw, hv, ?_⟩
  intro y
  obtain ⟨_, _, _, _, hA, _, _, _, hAnn⟩ :=
    the_puncture_and_every_double_point_give_exactly_the_disjoint_exterior_holes d
  let B := (disjointDoublePointSites d y).chart ''
    Metric.ball 0 (disjointDoublePointSites d y).radius
  have hc : IsConnected (A ∩ B) := by
    unfold A
    rw [← hA]
    exact (hAnn (some y)).2.2
  apply connected_overlap A B gi (V y) hc hi.continuous
  intro q
  exact site_overlap_iff d y ⟨⟨q.val, interior_subset q.property.1⟩, q.property.2⟩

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
    (∀ x ∈ U, x ∈ W ∨ ∃ y, x ∈ V y) ∧ W ⊆ U ∧ (∀ y, V y ⊆ U) ∧
      ∀ y, IsConnected (W ∩ V y) := the_exterior_overlap_is_the_image_of_the_very_same_physical_annulus

end KnotHolonomy.ProofExecution20261113.OriginalTheExteriorOverlapIsTheImageOfTheVerySamePhysicalAnnulus
