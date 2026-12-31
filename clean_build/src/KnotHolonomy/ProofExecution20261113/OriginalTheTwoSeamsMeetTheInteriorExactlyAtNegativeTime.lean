import KnotHolonomy.ProofExecution20261113.OriginalPositiveAnnuliAreActuallySimplyConnected
import KnotHolonomy.ProofExecution20261113.CompletionAmbientSmoothAtlas

noncomputable section
open Set Function Filter Manifold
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
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTwoSeamsMeetTheInteriorExactlyAtNegativeTime

open private unit_sphere_simplyConnected from
  KnotHolonomy.ProofExecution20261113.OriginalPositiveAnnuliAreActuallySimplyConnected
open private seam_ranges_disjoint outer_core_overlap_negative inner_core_overlap_negative from
  KnotHolonomy.ProofExecution20261113.CompletionAmbientSmoothAtlas

private theorem seam_domain_simply_connected {K : Representative} (d : ImmersedDisk K) :
    SimplyConnectedSpace (UnitS3 × Completion.SeamTime d) := by
  let _ : SimplyConnectedSpace UnitS3 := unit_sphere_simplyConnected
  let _ : ContractibleSpace (Completion.SeamTime d) :=
    (convex_Ioi (𝕜 := ℝ) (-globalCollarWidth d)).contractibleSpace
      ⟨0, neg_lt_zero.mpr (globalCollarWidth_properties d).1⟩
  let e := (ContractibleSpace.hequiv_unit (Completion.SeamTime d)).some
  exact (((ContinuousMap.HomotopyEquiv.refl UnitS3).prodCongr e).trans
    (Homeomorph.prodUnique UnitS3 Unit).toHomotopyEquiv).simplyConnectedSpace

private theorem seam_interior_iff {K : Representative} (d : ImmersedDisk K)
    (b : Bool) (z : UnitS3 × Completion.SeamTime d) :
    (if b then Completion.outerSeam d else Completion.innerSeam d) z ∈
      range (ambientInteriorMap d) ↔ (z.2 : ℝ) < 0 := by
  constructor
  · rintro ⟨u, hu⟩
    cases b
    · exact inner_core_overlap_negative d u z hu
    · exact outer_core_overlap_negative d u z hu
  · intro ht
    let w := (z.1, Completion.compactSeamTime d z.2 ht.le)
    have hn : (w.2 : ℝ) ≠ 0 := neg_ne_zero.mpr ht.ne
    cases b
    · have hi := ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint
          (globalInnerCollar d w)).mpr
          (fun h => hn ((globalInnerCollar_boundary_iff_zero d w).mp h))
      refine ⟨⟨globalInnerCollar d w, hi⟩, ?_⟩
      change Completion.ambientCore d (globalInnerCollar d w) = Completion.innerSeam d z
      rw [Completion.innerSeam, dite_eq_left ht.le]
    · have hi := ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint
          (globalOuterCollar d w)).mpr
          (fun h => hn ((globalOuterCollar_boundary_iff_zero d w).mp h))
      refine ⟨⟨globalOuterCollar d w, hi⟩, ?_⟩
      change Completion.ambientCore d (globalOuterCollar d w) = Completion.outerSeam d z
      rw [Completion.outerSeam, dite_eq_left ht.le]

private theorem connected_negative_image {K : Representative} (d : ImmersedDisk K)
    (s : UnitS3 × Completion.SeamTime d → Completion.Ambient d)
    (hs : Continuous s)
    (hu : ∀ z, s z ∈ range (ambientInteriorMap d) ↔ (z.2 : ℝ) < 0) :
    IsConnected (range (ambientInteriorMap d) ∩ range s) := by
  let J := Ioo (-globalCollarWidth d) (0 : ℝ)
  let _ : SimplyConnectedSpace UnitS3 := unit_sphere_simplyConnected
  let _ : ContractibleSpace J :=
    (convex_Ioo (𝕜 := ℝ) (-globalCollarWidth d) 0).contractibleSpace
      (Set.nonempty_Ioo.mpr (neg_lt_zero.mpr (globalCollarWidth_properties d).1))
  let inc : J → Completion.SeamTime d := fun t => ⟨t.val, t.property.1⟩
  have hinc : Continuous inc := continuous_subtype_val.subtype_mk _
  let f : UnitS3 × J → UnitS3 × Completion.SeamTime d := fun z => (z.1, inc z.2)
  have hf : Continuous f := continuous_fst.prodMk (hinc.comp continuous_snd)
  have hr : range (ambientInteriorMap d) ∩ range s = range (s ∘ f) := by
    ext x
    constructor
    · rintro ⟨hx, z, rfl⟩
      exact ⟨(z.1, ⟨z.2.val, z.2.property, (hu z).mp hx⟩), rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(hu (f z)).mpr z.2.property.2, f z, rfl⟩
  rw [hr]
  exact isConnected_range (hs.comp hf)

theorem the_two_seams_meet_the_interior_exactly_at_negative_time :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let H := UnitS3 × Completion.SeamTime d
    let s : Bool → H → Completion.Ambient d :=
      fun b => if b then Completion.outerSeam d else Completion.innerSeam d
    let U := Set.range (ambientInteriorMap d)
    let V : Bool → Set (Completion.Ambient d) := fun b => Set.range (s b)
    IsOpen U ∧ Pairwise (fun i j => Disjoint (V i) (V j)) ∧
    (∀ x, x ∈ U ∨ ∃ b, x ∈ V b) ∧
    ∀ b, _root_.Topology.IsOpenEmbedding (s b) ∧ IsOpen (V b) ∧
      IsSimplyConnected (V b) ∧
      (∀ z : H, s b z ∈ U ↔ (z.2 : ℝ) < 0) ∧ IsConnected (U ∩ V b) := by
  intro K d H s U V
  refine ⟨(ambientInteriorMap_open d).isOpen_range, ?_, ?_, ?_⟩
  · intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact (seam_ranges_disjoint d).symm
    · exact seam_ranges_disjoint d
    · exact (hij rfl).elim
  · intro x
    rcases (completion_chart_cover d).1 x with ⟨p, hp, he⟩ | ho | hi
    · exact Or.inl ⟨⟨p, ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint p).mpr hp⟩, he⟩
    · exact Or.inr ⟨true, ho⟩
    · exact Or.inr ⟨false, hi⟩
  · intro b
    have he : _root_.Topology.IsOpenEmbedding (s b) := by
      cases b
      · exact (completion_seam_open_embeddings d).2.1
      · exact (completion_seam_open_embeddings d).1
    have hu : ∀ z : H, s b z ∈ U ↔ (z.2 : ℝ) < 0 := seam_interior_iff d b
    refine ⟨he, he.isOpen_range, ?_, hu, connected_negative_image d (s b) he.continuous hu⟩
    let _ : SimplyConnectedSpace H := seam_domain_simply_connected d
    exact he.toIsEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let H := UnitS3 × Completion.SeamTime d
    let s : Bool → H → Completion.Ambient d :=
      fun b => if b then Completion.outerSeam d else Completion.innerSeam d
    let U := Set.range (ambientInteriorMap d)
    let V : Bool → Set (Completion.Ambient d) := fun b => Set.range (s b)
    IsOpen U ∧ Pairwise (fun i j => Disjoint (V i) (V j)) ∧
    (∀ x, x ∈ U ∨ ∃ b, x ∈ V b) ∧
    ∀ b, _root_.Topology.IsOpenEmbedding (s b) ∧ IsOpen (V b) ∧
      IsSimplyConnected (V b) ∧
      (∀ z : H, s b z ∈ U ↔ (z.2 : ℝ) < 0) ∧ IsConnected (U ∩ V b) := the_two_seams_meet_the_interior_exactly_at_negative_time

end KnotHolonomy.ProofExecution20261113.OriginalTheTwoSeamsMeetTheInteriorExactlyAtNegativeTime
