import KnotHolonomy.Topology.FiniteMultigraphRealization
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-! Actual original-edge spanning-tree data and its cut-tree open cover.
This module uses the frozen endpoint quotient, never a replacement topology.
The rooted tree and joint hair contractions, interval components and original generator comparison are proved outputs. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open Set Topology
open scoped unitInterval

namespace KnotHolonomy.Topology.FiniteMultigraphTreeCover
open FiniteMultigraphRealization
attribute [local instance] Classical.propDecidable

universe u
variable {V E : Type u} (src dst : E → V)

structure SpanningTree where
  tree : SimpleGraph V
  tree_le : tree ≤ underlying src dst
  isTree : tree.IsTree
  selectedEdge : tree.edgeSet → E
  selected_ends : ∀ a : tree.edgeSet,
    Sym2.mk (src (selectedEdge a)) (dst (selectedEdge a)) = a.val

private theorem original_edge_exists {T : SimpleGraph V} (hle : T ≤ underlying src dst) :
    ∀ a : Sym2 V, a ∈ T.edgeSet → ∃ e : E, Sym2.mk (src e) (dst e) = a := by
  intro a
  induction a using Sym2.ind with
  | h v w =>
    intro ha
    have h := hle ((SimpleGraph.mem_edgeSet T).mp ha)
    rcases h.2 with ⟨e, he⟩
    refine ⟨e, ?_⟩
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap

def spanningTreeOfConnected (h : (underlying src dst).Connected) : SpanningTree src dst :=
  let T := h.exists_isTree_le.choose
  let hle := h.exists_isTree_le.choose_spec.1
  let hT := h.exists_isTree_le.choose_spec.2
  { tree := T
    tree_le := hle
    isTree := hT
    selectedEdge := fun a => (original_edge_exists src dst hle a.val a.property).choose
    selected_ends := fun a => (original_edge_exists src dst hle a.val a.property).choose_spec }

theorem exists_spanningTree (_r : V) (h : (underlying src dst).Connected) : Nonempty (SpanningTree src dst) :=
  ⟨spanningTreeOfConnected src dst h⟩

variable (T : SpanningTree src dst)
instance treeAdjDecidable : DecidableRel T.tree.Adj := fun _ _ => Classical.propDecidable _

theorem selectedEdge_injective : Function.Injective T.selectedEdge := by
  intro a b h
  apply Subtype.ext
  calc
    a.val = Sym2.mk (src (T.selectedEdge a)) (dst (T.selectedEdge a)) := (T.selected_ends a).symm
    _ = Sym2.mk (src (T.selectedEdge b)) (dst (T.selectedEdge b)) := by rw [h]
    _ = b.val := T.selected_ends b

def TreeEdge : Set E := Set.range T.selectedEdge
abbrev NonTreeEdge := {e : E // e ∉ TreeEdge src dst T}

@[simp] theorem selectedEdge_mem (a : T.tree.edgeSet) : T.selectedEdge a ∈ TreeEdge src dst T := ⟨a, rfl⟩

def selectedEdgeEquiv : T.tree.edgeSet ≃ TreeEdge src dst T :=
  Equiv.ofInjective T.selectedEdge (selectedEdge_injective src dst T)

theorem selectedEdge_adj (a : T.tree.edgeSet) : T.tree.Adj (src (T.selectedEdge a)) (dst (T.selectedEdge a)) :=
  (SimpleGraph.mem_edgeSet T.tree).mp (by rw [T.selected_ends a]; exact a.property)

theorem selectedEdge_nonloop (a : T.tree.edgeSet) : src (T.selectedEdge a) ≠ dst (T.selectedEdge a) :=
  (selectedEdge_adj src dst T a).ne

theorem treeEdge_nonloop (e : TreeEdge src dst T) : src e.val ≠ dst e.val := by
  rcases e.property with ⟨a, ha⟩
  simpa [ha] using selectedEdge_nonloop src dst T a

theorem loop_not_treeEdge (e : E) (h : src e = dst e) : e ∉ TreeEdge src dst T :=
  fun he => treeEdge_nonloop src dst T ⟨e, he⟩ h

theorem treeEdge_eq_of_same_ends {e f : E} (he : e ∈ TreeEdge src dst T) (hf : f ∈ TreeEdge src dst T)
    (h : Sym2.mk (src e) (dst e) = Sym2.mk (src f) (dst f)) : e = f := by
  rcases he with ⟨a, rfl⟩
  rcases hf with ⟨b, rfl⟩
  have hab : a = b := Subtype.ext ((T.selected_ends a).symm.trans (h.trans (T.selected_ends b)))
  exact congrArg T.selectedEdge hab

def treeSource : TreeEdge src dst T → V := fun e => src e.val
def treeTarget : TreeEdge src dst T → V := fun e => dst e.val
abbrev TreeRealization := Realization (treeSource src dst T) (treeTarget src dst T)

theorem underlying_tree_eq : underlying (treeSource src dst T) (treeTarget src dst T) = T.tree := by
  ext v w
  constructor
  · rintro ⟨hne, e, he⟩
    rcases e with ⟨e, a, rfl⟩
    have ha := selectedEdge_adj src dst T a
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ha
    · exact ha.symm
  · intro h
    let a : T.tree.edgeSet := ⟨Sym2.mk v w, (SimpleGraph.mem_edgeSet T.tree).mpr h⟩
    refine ⟨h.ne, ⟨T.selectedEdge a, selectedEdge_mem src dst T a⟩, ?_⟩
    exact Sym2.eq_iff.mp (T.selected_ends a)

section Finite
variable [Fintype V] [Fintype E]

instance simpleTreeEdgeFintype : Fintype T.tree.edgeSet := Fintype.ofFinite _
instance treeEdgeFintype : Fintype (TreeEdge src dst T) := Fintype.ofFinite _
instance nonTreeEdgeFintype : Fintype (NonTreeEdge src dst T) := Fintype.ofFinite _

def cycleRank : ℕ := Fintype.card E + 1 - Fintype.card V

theorem treeEdge_card_add_one : Fintype.card (TreeEdge src dst T) + 1 = Fintype.card V := by
  rw [← Fintype.card_congr (selectedEdgeEquiv src dst T)]
  simpa only [SimpleGraph.edgeFinset_card] using T.isTree.card_edgeFinset

theorem nonTree_card : Fintype.card (NonTreeEdge src dst T) = cycleRank (V := V) (E := E) := by
  classical
  have ht := treeEdge_card_add_one src dst T
  have hc : Fintype.card (NonTreeEdge src dst T) = Fintype.card E - Fintype.card (TreeEdge src dst T) :=
    Fintype.card_subtype_compl (fun e => e ∈ TreeEdge src dst T)
  dsimp [cycleRank]
  omega

include src dst T in
theorem edge_plus_one_eq_vertex_plus_rank :
    Fintype.card E + 1 = Fintype.card V + cycleRank (V := V) (E := E) := by
  have ht := treeEdge_card_add_one src dst T
  have hle := Fintype.card_le_of_injective (fun e : TreeEdge src dst T => e.val) Subtype.val_injective
  dsimp [cycleRank]
  omega

theorem tree_leaf_avoiding_root [Nontrivial V] (r : V) :
    ∃ l : V, l ≠ r ∧ T.tree.degree l = 1 := by
  classical
  rcases T.isTree.exists_ne_and_degree_eq_one with ⟨v, w, hvw, hv, hw⟩
  by_cases hvr : v = r
  · subst v
    exact ⟨w, hvw.symm, hw⟩
  · exact ⟨v, hvr, hv⟩

end Finite

section Paths
variable [TopologicalSpace V] [DiscreteTopology V] [TopologicalSpace E] [DiscreteTopology E]

def selectedAdjPath {v w : V} (h : T.tree.Adj v w) : Path (vertexMap src dst v) (vertexMap src dst w) := by
  let a : T.tree.edgeSet := ⟨Sym2.mk v w, (SimpleGraph.mem_edgeSet T.tree).mpr h⟩
  let e := T.selectedEdge a
  have he : (src e = v ∧ dst e = w) ∨ (src e = w ∧ dst e = v) := Sym2.eq_iff.mp (T.selected_ends a)
  by_cases hd : src e = v ∧ dst e = w
  · exact (edgePath src dst e).cast (congrArg (vertexMap src dst) hd.1.symm)
      (congrArg (vertexMap src dst) hd.2.symm)
  · have hr := he.resolve_left hd
    exact (edgePath src dst e).symm.cast (congrArg (vertexMap src dst) hr.2.symm)
      (congrArg (vertexMap src dst) hr.1.symm)

def selectedWalkPath {v w : V} (p : T.tree.Walk v w) : Path (vertexMap src dst v) (vertexMap src dst w) := by
  induction p with
  | nil => exact Path.refl _
  | cons h p ih => exact (selectedAdjPath src dst T h).trans ih

def treePath (T : SpanningTree src dst) (r v : V) : Path (vertexMap src dst r) (vertexMap src dst v) := by
  classical
  exact if h : v = r then (Path.refl (vertexMap src dst r)).cast rfl (congrArg (vertexMap src dst) h)
    else selectedWalkPath src dst T (T.isTree.existsUnique_path r v).choose

@[simp] theorem treePath_root (r : V) : treePath src dst T r r = Path.refl (vertexMap src dst r) := by
  simp [treePath]

def generatorLoop (r : V) (e : NonTreeEdge src dst T) :
    Path (vertexMap src dst r) (vertexMap src dst r) :=
  (treePath src dst T r (src e.val)).trans
    ((edgePath src dst e.val).trans (treePath src dst T r (dst e.val)).symm)

end Paths

/-! Literal saturated cut/tree and middle predicates on the SAME realization. -/

private def coreNormal : Normal V E → Prop
  | .inl _ => True
  | .inr (e, _) => e ∈ TreeEdge src dst T

private def cutNormal : Normal V E → Prop
  | .inl _ => True
  | .inr (e, t) => e ∈ TreeEdge src dst T ∨ (t : ℝ) < 2 / 5 ∨ 3 / 5 < (t : ℝ)

private def middleNormal : Normal V E → Prop
  | .inl _ => False
  | .inr (e, t) => e ∉ TreeEdge src dst T ∧ 1 / 4 < (t : ℝ) ∧ (t : ℝ) < 3 / 4

def TreeCore : Set (Realization src dst) := {x | coreNormal src dst T (normalForm src dst x)}
def CutTreeSet : Set (Realization src dst) := {x | cutNormal src dst T (normalForm src dst x)}
def MiddleSet : Set (Realization src dst) := {x | middleNormal src dst T (normalForm src dst x)}
abbrev CutTreeOpen := CutTreeSet src dst T

section CoverTopology
variable [TopologicalSpace V] [DiscreteTopology V] [TopologicalSpace E] [DiscreteTopology E]
  [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

@[simp] theorem vertex_mem_core (v : V) : vertexMap src dst v ∈ TreeCore src dst T := trivial
@[simp] theorem vertex_mem_cut (v : V) : vertexMap src dst v ∈ CutTreeSet src dst T := trivial
@[simp] theorem vertex_not_mem_middle (v : V) : vertexMap src dst v ∉ MiddleSet src dst T := id

@[simp] theorem interior_mem_core (e : E) (t : InteriorParameter) :
    interiorMap src dst e t ∈ TreeCore src dst T ↔ e ∈ TreeEdge src dst T := by
  simp only [TreeCore, Set.mem_ofPred_eq, normalForm_interiorMap, coreNormal]

@[simp] theorem interior_mem_cut (e : E) (t : InteriorParameter) :
    interiorMap src dst e t ∈ CutTreeSet src dst T ↔
      e ∈ TreeEdge src dst T ∨ (t : ℝ) < 2 / 5 ∨ 3 / 5 < (t : ℝ) := by
  simp only [CutTreeSet, Set.mem_ofPred_eq, normalForm_interiorMap, cutNormal]

@[simp] theorem interior_mem_middle (e : E) (t : InteriorParameter) :
    interiorMap src dst e t ∈ MiddleSet src dst T ↔
      e ∉ TreeEdge src dst T ∧ 1 / 4 < (t : ℝ) ∧ (t : ℝ) < 3 / 4 := by
  simp only [MiddleSet, Set.mem_ofPred_eq, normalForm_interiorMap, middleNormal]

theorem edge_mem_cut (e : E) (t : I) : edgeMap src dst e t ∈ CutTreeSet src dst T ↔
    e ∈ TreeEdge src dst T ∨ (t : ℝ) < 2 / 5 ∨ 3 / 5 < (t : ℝ) := by
  by_cases h0 : (t : ℝ) = 0
  · simp [edgeMap, CutTreeSet, FiniteMultigraphRealization.normalize, h0, cutNormal]
  · by_cases h1 : (t : ℝ) = 1
    · norm_num [edgeMap, CutTreeSet, FiniteMultigraphRealization.normalize, h0, h1, cutNormal]
    · simp [edgeMap, CutTreeSet, FiniteMultigraphRealization.normalize, h0, h1, cutNormal]

theorem edge_mem_middle (e : E) (t : I) : edgeMap src dst e t ∈ MiddleSet src dst T ↔
    e ∉ TreeEdge src dst T ∧ 1 / 4 < (t : ℝ) ∧ (t : ℝ) < 3 / 4 := by
  by_cases h0 : (t : ℝ) = 0
  · norm_num [edgeMap, MiddleSet, FiniteMultigraphRealization.normalize, h0, middleNormal]
  · by_cases h1 : (t : ℝ) = 1
    · norm_num [edgeMap, MiddleSet, FiniteMultigraphRealization.normalize, h0, h1, middleNormal]
    · simp [edgeMap, MiddleSet, FiniteMultigraphRealization.normalize, h0, h1, middleNormal]

theorem isOpen_cutTree : IsOpen (CutTreeSet src dst T) := by
  apply (isQuotientMap_quotientMap src dst).isCoinducing.isOpen_preimage.mp
  apply isOpen_sum_iff.mpr
  constructor
  · change IsOpen (Set.univ : Set V)
    exact isOpen_univ
  · have ht : Continuous (fun p : E × I => (p.2 : ℝ)) := continuous_subtype_val.comp continuous_snd
    have ho : IsOpen ({p : E × I | p.1 ∈ TreeEdge src dst T} ∪
        {p : E × I | (p.2 : ℝ) < 2 / 5} ∪ {p : E × I | 3 / 5 < (p.2 : ℝ)}) :=
      (((isOpen_discrete (TreeEdge src dst T)).preimage continuous_fst).union
        (isOpen_lt ht continuous_const)).union (isOpen_lt continuous_const ht)
    convert ho using 1
    ext ⟨e, t⟩
    simpa only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage, edgeMap, ContinuousMap.coe_mk, or_assoc] using edge_mem_cut src dst T e t

theorem isOpen_middle : IsOpen (MiddleSet src dst T) := by
  apply (isQuotientMap_quotientMap src dst).isCoinducing.isOpen_preimage.mp
  apply isOpen_sum_iff.mpr
  constructor
  · change IsOpen (∅ : Set V)
    exact isOpen_empty
  · have ht : Continuous (fun p : E × I => (p.2 : ℝ)) := continuous_subtype_val.comp continuous_snd
    have ho : IsOpen ({p : E × I | p.1 ∉ TreeEdge src dst T} ∩
        {p : E × I | 1 / 4 < (p.2 : ℝ)} ∩ {p : E × I | (p.2 : ℝ) < 3 / 4}) :=
      (((isOpen_discrete (TreeEdge src dst T)ᶜ).preimage continuous_fst).inter
        (isOpen_lt continuous_const ht)).inter (isOpen_lt ht continuous_const)
    convert ho using 1
    ext ⟨e, t⟩
    simpa only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, edgeMap, ContinuousMap.coe_mk, and_assoc] using edge_mem_middle src dst T e t

theorem cut_middle_cover : CutTreeSet src dst T ∪ MiddleSet src dst T = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  rcases realization_cases src dst x with ⟨v, rfl⟩ | ⟨e, t, rfl⟩
  · exact Or.inl (vertex_mem_cut src dst T v)
  · by_cases he : e ∈ TreeEdge src dst T
    · exact Or.inl ((interior_mem_cut src dst T e t).mpr (Or.inl he))
    · by_cases ht : (t : ℝ) < 2 / 5 ∨ 3 / 5 < (t : ℝ)
      · exact Or.inl ((interior_mem_cut src dst T e t).mpr (Or.inr ht))
      · apply Or.inr
        apply (interior_mem_middle src dst T e t).mpr
        push Not at ht
        exact ⟨he, by linarith, by linarith⟩

theorem treeCore_subset_cut : TreeCore src dst T ⊆ CutTreeSet src dst T := by
  intro x hx
  rcases realization_cases src dst x with ⟨v, rfl⟩ | ⟨e, t, rfl⟩
  · exact vertex_mem_cut src dst T v
  · exact (interior_mem_cut src dst T e t).mpr (Or.inl ((interior_mem_core src dst T e t).mp hx))

end CoverTopology

/-! The actual selected-edge quotient maps into the original quotient. -/

private def treeRawInclusion : Raw V (TreeEdge src dst T) → Raw V E :=
  Sum.map id (Prod.map Subtype.val id)

private def treeNormalInclusion : Normal V (TreeEdge src dst T) → Normal V E :=
  Sum.map id (Prod.map Subtype.val id)

private theorem normalize_treeRaw (a : Raw V (TreeEdge src dst T)) :
    FiniteMultigraphRealization.normalize src dst (treeRawInclusion src dst T a) =
      treeNormalInclusion src dst T
        (FiniteMultigraphRealization.normalize (treeSource src dst T) (treeTarget src dst T) a) := by
  rcases a with v | ⟨e, t⟩
  · rfl
  · by_cases h0 : (t : ℝ) = 0
    · simp [treeRawInclusion, treeNormalInclusion, treeSource, treeTarget,
        FiniteMultigraphRealization.normalize, h0]
    · by_cases h1 : (t : ℝ) = 1
      · simp [treeRawInclusion, treeNormalInclusion, treeSource, treeTarget,
          FiniteMultigraphRealization.normalize, h0, h1]
      · simp [treeRawInclusion, treeNormalInclusion, treeSource, treeTarget,
          FiniteMultigraphRealization.normalize, h0, h1]

private theorem treeNormalInclusion_injective : Function.Injective (treeNormalInclusion src dst T) := by
  intro a b h
  rcases a with v | ⟨e, t⟩ <;> rcases b with w | ⟨f, s⟩
  · exact congrArg Sum.inl (Sum.inl.inj h)
  · simp [treeNormalInclusion] at h
  · simp [treeNormalInclusion] at h
  · have hp : (e.val, t) = (f.val, s) := Sum.inr.inj h
    have hef : e = f := Subtype.ext (congrArg Prod.fst hp)
    have hts : t = s := congrArg Prod.snd hp
    subst f
    subst s
    rfl

section TreeCoreTopology
variable [TopologicalSpace V] [DiscreteTopology V] [TopologicalSpace E] [DiscreteTopology E]
  [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def treeIntoAmbient : C(TreeRealization src dst T, Realization src dst) :=
  ⟨Quotient.lift (fun a => quotientMap src dst (treeRawInclusion src dst T a)) (fun a b h => by
    apply (quotientMap_eq_iff src dst _ _).mpr
    rw [normalize_treeRaw, normalize_treeRaw, h]), by
    apply Continuous.quotient_lift
    apply (continuous_quotientMap src dst).comp
    exact continuous_id.sumMap (continuous_subtype_val.prodMap continuous_id)⟩

@[simp] theorem treeIntoAmbient_vertex (v : V) :
    treeIntoAmbient src dst T (vertexMap (treeSource src dst T) (treeTarget src dst T) v) = vertexMap src dst v := rfl

@[simp] theorem treeIntoAmbient_edge (e : TreeEdge src dst T) (t : I) :
    treeIntoAmbient src dst T (edgeMap (treeSource src dst T) (treeTarget src dst T) e t) = edgeMap src dst e.val t := rfl

@[simp] theorem treeIntoAmbient_interior (e : TreeEdge src dst T) (t : InteriorParameter) :
    treeIntoAmbient src dst T (interiorMap (treeSource src dst T) (treeTarget src dst T) e t) = interiorMap src dst e.val t := rfl

theorem treeIntoAmbient_normalForm (x : TreeRealization src dst T) :
    normalForm src dst (treeIntoAmbient src dst T x) =
      treeNormalInclusion src dst T (normalForm (treeSource src dst T) (treeTarget src dst T) x) := by
  induction x using Quotient.inductionOn with
  | _ a => exact normalize_treeRaw src dst T a

theorem treeIntoAmbient_injective : Function.Injective (treeIntoAmbient src dst T) := by
  intro x y h
  apply normalForm_injective (treeSource src dst T) (treeTarget src dst T)
  apply treeNormalInclusion_injective src dst T
  simpa only [treeIntoAmbient_normalForm] using congrArg (normalForm src dst) h

theorem treeIntoAmbient_range : Set.range (treeIntoAmbient src dst T) = TreeCore src dst T := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rcases realization_cases (treeSource src dst T) (treeTarget src dst T) y with ⟨v, rfl⟩ | ⟨e, t, rfl⟩
    · simp
    · simp [e.property]
  · intro hx
    rcases realization_cases src dst x with ⟨v, rfl⟩ | ⟨e, t, rfl⟩
    · exact ⟨vertexMap (treeSource src dst T) (treeTarget src dst T) v, treeIntoAmbient_vertex src dst T v⟩
    · have he := (interior_mem_core src dst T e t).mp hx
      exact ⟨interiorMap (treeSource src dst T) (treeTarget src dst T) ⟨e, he⟩ t,
        treeIntoAmbient_interior src dst T ⟨e, he⟩ t⟩

theorem treeIntoAmbient_mem_core (x : TreeRealization src dst T) :
    treeIntoAmbient src dst T x ∈ TreeCore src dst T :=
  (Set.ext_iff.mp (treeIntoAmbient_range src dst T) (treeIntoAmbient src dst T x)).mp ⟨x, rfl⟩

def treeIntoCore : C(TreeRealization src dst T, TreeCore src dst T) :=
  ⟨fun x => ⟨treeIntoAmbient src dst T x, treeIntoAmbient_mem_core src dst T x⟩,
    (treeIntoAmbient src dst T).continuous.subtype_mk _⟩

def treeCoreHomeomorph : TreeRealization src dst T ≃ₜ TreeCore src dst T :=
  let hbij : Function.Bijective (treeIntoCore src dst T) := ⟨fun _ _ h =>
    treeIntoAmbient_injective src dst T (congrArg Subtype.val h), by
      intro x
      rcases (Set.ext_iff.mp (treeIntoAmbient_range src dst T) x.val).mpr x.property with ⟨y, hy⟩
      exact ⟨y, Subtype.ext hy⟩⟩
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (treeIntoCore src dst T) hbij) (treeIntoCore src dst T).continuous

def treeIntoCut : C(TreeRealization src dst T, CutTreeOpen src dst T) :=
  ⟨fun x => ⟨treeIntoAmbient src dst T x,
    treeCore_subset_cut src dst T (treeIntoCore src dst T x).property⟩,
    (treeIntoAmbient src dst T).continuous.subtype_mk _⟩

def treeRoot (r : V) : TreeRealization src dst T := vertexMap (treeSource src dst T) (treeTarget src dst T) r

@[simp] theorem treeIntoCut_root (r : V) :
    (treeIntoCut src dst T (treeRoot src dst T r)).val = vertexMap src dst r := rfl

end TreeCoreTopology

private def boundedInterior (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) :
    C(Set.Ioo a b, InteriorParameter) :=
  ⟨Set.inclusion (fun _ ht => ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩), continuous_inclusion _⟩

private theorem boundedInterior_isOpenEmbedding (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) :
    IsOpenEmbedding (boundedInterior a b ha hb) :=
  IsOpenEmbedding.inclusion (show Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) 1 from
    fun _ ht => ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩)
    (isOpen_Ioo.preimage continuous_subtype_val)

private def discreteFamilyEval {A X Y : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace X] [LocallyCompactSpace X] [TopologicalSpace Y]
    (f : A → C(X, Y)) : C(A × X, Y) :=
  ContinuousMap.uncurry ⟨f, continuous_of_discreteTopology⟩

section MiddleTopology
variable [TopologicalSpace V] [DiscreteTopology V] [TopologicalSpace E] [DiscreteTopology E]
  [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

private def boundedEdgeMap (e : E) (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) :
    C(Set.Ioo a b, Realization src dst) :=
  (interiorMap src dst e).comp (boundedInterior a b ha hb)

private theorem boundedEdgeMap_isOpenEmbedding (e : E) (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) :
    IsOpenEmbedding (boundedEdgeMap src dst e a b ha hb) :=
  (interiorMap_isOpenEmbedding src dst e).comp (boundedInterior_isOpenEmbedding a b ha hb)

def middleRawMap : C(NonTreeEdge src dst T × Set.Ioo (1 / 4 : ℝ) (3 / 4), Realization src dst) := by
  let : LocallyCompactSpace (Set.Ioo (1 / 4 : ℝ) (3 / 4)) := isOpen_Ioo.locallyCompactSpace
  exact discreteFamilyEval (fun e : NonTreeEdge src dst T =>
    boundedEdgeMap src dst e.val (1 / 4) (3 / 4) (by norm_num) (by norm_num))

@[simp] theorem middleRawMap_apply (e : NonTreeEdge src dst T) (t : Set.Ioo (1 / 4 : ℝ) (3 / 4)) :
    middleRawMap src dst T (e, t) =
      interiorMap src dst e.val (boundedInterior (1 / 4) (3 / 4) (by norm_num) (by norm_num) t) := rfl

theorem middleRawMap_injective : Function.Injective (middleRawMap src dst T) := by
  rintro ⟨e, t⟩ ⟨f, s⟩ h
  have he := (interior_eq_iff src dst e.val f.val _ _).mp h
  exact Prod.ext (Subtype.ext he.1) (Subtype.ext (congrArg (fun z : InteriorParameter => z.val) he.2))

theorem middleRawMap_isOpenMap : IsOpenMap (middleRawMap src dst T) := by
  intro S hS
  have heq : middleRawMap src dst T '' S =
      ⋃ e : NonTreeEdge src dst T,
        boundedEdgeMap src dst e.val (1 / 4) (3 / 4) (by norm_num) (by norm_num) ''
          ((fun t => (e, t)) ⁻¹' S) := by
    ext x
    constructor
    · rintro ⟨⟨e, t⟩, ht, rfl⟩
      exact Set.mem_iUnion.mpr ⟨e, ⟨t, ht, rfl⟩⟩
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨e, t, ht, he⟩
      exact ⟨(e, t), ht, he⟩
  rw [heq]
  exact isOpen_iUnion (fun e =>
    (boundedEdgeMap_isOpenEmbedding src dst e.val (1 / 4) (3 / 4) (by norm_num) (by norm_num)).isOpenMap _
      (hS.preimage (continuous_const.prodMk continuous_id)))

theorem middleRawMap_mem (p : NonTreeEdge src dst T × Set.Ioo (1 / 4 : ℝ) (3 / 4)) :
    middleRawMap src dst T p ∈ MiddleSet src dst T := by
  rcases p with ⟨e, t⟩
  apply (interior_mem_middle src dst T _ _).mpr
  exact ⟨e.property, t.property.1, t.property.2⟩

def middleMap : C(NonTreeEdge src dst T × Set.Ioo (1 / 4 : ℝ) (3 / 4), MiddleSet src dst T) :=
  ⟨fun p => ⟨middleRawMap src dst T p, middleRawMap_mem src dst T p⟩,
    (middleRawMap src dst T).continuous.subtype_mk _⟩

theorem middleMap_bijective : Function.Bijective (middleMap src dst T) := by
  constructor
  · intro x y h
    exact middleRawMap_injective src dst T (congrArg Subtype.val h)
  · rintro ⟨x, hx⟩
    rcases realization_cases src dst x with ⟨v, rfl⟩ | ⟨e, t, rfl⟩
    · exact False.elim (vertex_not_mem_middle src dst T v hx)
    · have he := (interior_mem_middle src dst T e t).mp hx
      exact ⟨(⟨e, he.1⟩, ⟨t.val, he.2.1, he.2.2⟩), rfl⟩

theorem middleMap_isOpenMap : IsOpenMap (middleMap src dst T) := by
  intro S hS
  have heq : middleMap src dst T '' S =
      Subtype.val ⁻¹' (middleRawMap src dst T '' S) := by
    ext x
    constructor
    · rintro ⟨p, hp, he⟩
      exact ⟨p, hp, congrArg Subtype.val he⟩
    · rintro ⟨p, hp, he⟩
      exact ⟨p, hp, Subtype.ext he⟩
  rw [heq]
  exact (middleRawMap_isOpenMap src dst T _ hS).preimage continuous_subtype_val

def middleHomeomorph : MiddleSet src dst T ≃ₜ
    (NonTreeEdge src dst T × Set.Ioo (1 / 4 : ℝ) (3 / 4)) :=
  ((Equiv.ofBijective (middleMap src dst T) (middleMap_bijective src dst T)).toHomeomorphOfContinuousOpen
    (middleMap src dst T).continuous (middleMap_isOpenMap src dst T)).symm

@[simp] theorem middleHomeomorph_symm_val (e : NonTreeEdge src dst T)
    (t : Set.Ioo (1 / 4 : ℝ) (3 / 4)) :
    (middleHomeomorph src dst T |>.symm (e, t)).val = middleRawMap src dst T (e, t) := rfl

def middleLabel : C(MiddleSet src dst T, NonTreeEdge src dst T) :=
  ⟨fun x => (middleHomeomorph src dst T x).1, (middleHomeomorph src dst T).continuous.fst⟩

theorem middle_path_label {x y : MiddleSet src dst T} (p : Path x y) :
    middleLabel src dst T x = middleLabel src dst T y := by
  have h := (inferInstance : PreconnectedSpace I).constant
    ((middleLabel src dst T).continuous.comp p.continuous) (x := (0 : I)) (y := 1)
  simpa using h

theorem middle_isEmpty_of_noNonTree [IsEmpty (NonTreeEdge src dst T)] : IsEmpty (MiddleSet src dst T) :=
  ⟨fun x => isEmptyElim (middleHomeomorph src dst T x).1⟩

theorem middle_isEmpty_of_rank_zero (h : cycleRank (V := V) (E := E) = 0) :
    IsEmpty (MiddleSet src dst T) := by
  have hc : Fintype.card (NonTreeEdge src dst T) = 0 := (nonTree_card src dst T).trans h
  let : IsEmpty (NonTreeEdge src dst T) := Fintype.card_eq_zero_iff.mp hc
  exact middle_isEmpty_of_noNonTree src dst T

theorem intersection_isEmpty_of_rank_zero (h : cycleRank (V := V) (E := E) = 0) :
    IsEmpty ↥(CutTreeSet src dst T ∩ MiddleSet src dst T) := by
  let : IsEmpty (MiddleSet src dst T) := middle_isEmpty_of_rank_zero src dst T h
  exact ⟨fun x => isEmptyElim (⟨x.val, x.property.2⟩ : MiddleSet src dst T)⟩

end MiddleTopology

/-! Actual leaf incidence supplies the smaller original-edge endpoint model. -/

private instance underlyingAdjDecision : DecidableRel (underlying src dst).Adj :=
  fun _ _ => Classical.propDecidable _

private theorem leaf_original_edge_exists [Fintype V] [Fintype E]
    (hpair : Function.Injective (fun e : E => Sym2.mk (src e) (dst e)))
    (hnonloop : ∀ e : E, src e ≠ dst e) (l : V) (hdeg : (underlying src dst).degree l = 1) :
    ∃ a : V, ∃ e : E, a ≠ l ∧ Sym2.mk (src e) (dst e) = Sym2.mk l a ∧
      ∀ f : E, (src f = l ∨ dst f = l) → f = e := by
  classical
  rcases SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg with ⟨a, hla, huniq⟩
  rcases hla.2 with ⟨e, he⟩
  have hp : Sym2.mk (src e) (dst e) = Sym2.mk l a := Sym2.eq_iff.mpr he
  refine ⟨a, e, hla.ne.symm, hp, ?_⟩
  intro f hf
  apply hpair
  rcases hf with hs | ht
  · have hn : l ≠ dst f := by simpa [hs] using hnonloop f
    have hfadj : (underlying src dst).Adj l (dst f) := ⟨hn, f, Or.inl ⟨hs, rfl⟩⟩
    have hfa : dst f = a := huniq _ hfadj
    calc
      Sym2.mk (src f) (dst f) = Sym2.mk l a := by rw [hs, hfa]
      _ = Sym2.mk (src e) (dst e) := hp.symm
  · have hn : l ≠ src f := by simpa [ht] using (hnonloop f).symm
    have hfadj : (underlying src dst).Adj l (src f) := ⟨hn, f, Or.inr ⟨rfl, ht⟩⟩
    have hfa : src f = a := huniq _ hfadj
    calc
      Sym2.mk (src f) (dst f) = Sym2.mk a l := by rw [hfa, ht]
      _ = Sym2.mk l a := Sym2.eq_swap
      _ = Sym2.mk (src e) (dst e) := hp.symm

private theorem nonleaf_edge_endpoints (l : V) (e0 : E)
    (hincident : ∀ f : E, (src f = l ∨ dst f = l) → f = e0)
    (f : {e : E // e ≠ e0}) : src f.val ≠ l ∧ dst f.val ≠ l :=
  ⟨fun h => f.property (hincident f.val (Or.inl h)),
    fun h => f.property (hincident f.val (Or.inr h))⟩

private def leafRemovedSource (l : V) (e0 : E)
    (hincident : ∀ f : E, (src f = l ∨ dst f = l) → f = e0) :
    {e : E // e ≠ e0} → {v : V // v ≠ l} :=
  fun e => ⟨src e.val, (nonleaf_edge_endpoints src dst l e0 hincident e).1⟩

private def leafRemovedTarget (l : V) (e0 : E)
    (hincident : ∀ f : E, (src f = l ∨ dst f = l) → f = e0) :
    {e : E // e ≠ e0} → {v : V // v ≠ l} :=
  fun e => ⟨dst e.val, (nonleaf_edge_endpoints src dst l e0 hincident e).2⟩

private theorem leafRemoved_underlying (l : V) (e0 : E)
    (hincident : ∀ f : E, (src f = l ∨ dst f = l) → f = e0)
    (he0 : src e0 = l ∨ dst e0 = l) :
    underlying (leafRemovedSource src dst l e0 hincident) (leafRemovedTarget src dst l e0 hincident) =
      (underlying src dst).induce ({l}ᶜ : Set V) := by
  ext v w
  constructor
  · rintro ⟨hne, e, he⟩
    refine ⟨fun h => hne (Subtype.ext h), e.val, ?_⟩
    rcases he with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · exact Or.inl ⟨congrArg Subtype.val hs, congrArg Subtype.val ht⟩
    · exact Or.inr ⟨congrArg Subtype.val hs, congrArg Subtype.val ht⟩
  · rintro ⟨hne, e, he⟩
    have hneq : e ≠ e0 := by
      intro h
      subst e
      have hv : v.val ≠ l := v.property
      have hw : w.val ≠ l := w.property
      rcases he with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> rcases he0 with h0 | h1 <;> aesop
    refine ⟨fun h => hne (congrArg Subtype.val h), ⟨e, hneq⟩, ?_⟩
    rcases he with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · exact Or.inl ⟨Subtype.ext hs, Subtype.ext ht⟩
    · exact Or.inr ⟨Subtype.ext hs, Subtype.ext ht⟩

abbrev LeftArmParameter := Set.Ioo (1 / 4 : ℝ) (2 / 5)
abbrev RightArmParameter := Set.Ioo (3 / 5 : ℝ) (3 / 4)
abbrev ArmParameter := LeftArmParameter ⊕ RightArmParameter

inductive ArmSide | left | right
  deriving DecidableEq
instance armSideFintype : Fintype ArmSide where
  elems := {.left, .right}
  complete := by intro s; cases s <;> simp
instance armSideTopology : TopologicalSpace ArmSide := ⊥
instance armSideDiscrete : DiscreteTopology ArmSide := ⟨rfl⟩

def armSideMap : C(ArmParameter, ArmSide) :=
  ⟨Sum.elim (fun _ => .left) (fun _ => .right), continuous_const.sumElim continuous_const⟩

section ArmsTopology
variable [TopologicalSpace V] [DiscreteTopology V] [TopologicalSpace E] [DiscreteTopology E]
  [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

private def intervalFamilyRawMap (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) :
    C(NonTreeEdge src dst T × Set.Ioo a b, Realization src dst) := by
  let : LocallyCompactSpace (Set.Ioo a b) := isOpen_Ioo.locallyCompactSpace
  exact discreteFamilyEval (fun e : NonTreeEdge src dst T => boundedEdgeMap src dst e.val a b ha hb)

private theorem intervalFamilyRawMap_isOpenMap (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) :
    IsOpenMap (intervalFamilyRawMap src dst T a b ha hb) := by
  intro S hS
  have heq : intervalFamilyRawMap src dst T a b ha hb '' S =
      ⋃ e : NonTreeEdge src dst T, boundedEdgeMap src dst e.val a b ha hb '' ((fun t => (e, t)) ⁻¹' S) := by
    ext x
    constructor
    · rintro ⟨⟨e, t⟩, ht, rfl⟩
      exact Set.mem_iUnion.mpr ⟨e, ⟨t, ht, rfl⟩⟩
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨e, t, ht, he⟩
      exact ⟨(e, t), ht, he⟩
  rw [heq]
  exact isOpen_iUnion (fun e => (boundedEdgeMap_isOpenEmbedding src dst e.val a b ha hb).isOpenMap _
    (hS.preimage (continuous_const.prodMk continuous_id)))

private def sumContinuousMaps {A B Y : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Y]
    (f : C(A, Y)) (g : C(B, Y)) : C(A ⊕ B, Y) := ⟨Sum.elim f g, f.continuous.sumElim g.continuous⟩

def intersectionRawMap : C(NonTreeEdge src dst T × ArmParameter, Realization src dst) :=
  (sumContinuousMaps (intervalFamilyRawMap src dst T (1 / 4) (2 / 5) (by norm_num) (by norm_num))
    (intervalFamilyRawMap src dst T (3 / 5) (3 / 4) (by norm_num) (by norm_num))).comp
      ⟨(Homeomorph.prodSumDistrib : (NonTreeEdge src dst T × ArmParameter) ≃ₜ
        ((NonTreeEdge src dst T × LeftArmParameter) ⊕ (NonTreeEdge src dst T × RightArmParameter))),
        Homeomorph.prodSumDistrib.continuous⟩

@[simp] theorem intersectionRawMap_left (e : NonTreeEdge src dst T) (t : LeftArmParameter) :
    intersectionRawMap src dst T (e, Sum.inl t) =
      interiorMap src dst e.val (boundedInterior (1 / 4) (2 / 5) (by norm_num) (by norm_num) t) := rfl

@[simp] theorem intersectionRawMap_right (e : NonTreeEdge src dst T) (t : RightArmParameter) :
    intersectionRawMap src dst T (e, Sum.inr t) =
      interiorMap src dst e.val (boundedInterior (3 / 5) (3 / 4) (by norm_num) (by norm_num) t) := rfl

theorem intersectionRawMap_injective : Function.Injective (intersectionRawMap src dst T) := by
  rintro ⟨e, t⟩ ⟨f, s⟩ h
  rcases t with t | t <;> rcases s with s | s
  · have he := (interior_eq_iff src dst e.val f.val _ _).mp h
    exact Prod.ext (Subtype.ext he.1)
      (congrArg Sum.inl (Subtype.ext (congrArg (fun z : InteriorParameter => z.val) he.2)))
  · have he := (interior_eq_iff src dst e.val f.val _ _).mp h
    have hts : (t : ℝ) = s := congrArg (fun z : InteriorParameter => z.val) he.2
    linarith [t.property.2, s.property.1]
  · have he := (interior_eq_iff src dst e.val f.val _ _).mp h
    have hts : (t : ℝ) = s := congrArg (fun z : InteriorParameter => z.val) he.2
    linarith [t.property.1, s.property.2]
  · have he := (interior_eq_iff src dst e.val f.val _ _).mp h
    exact Prod.ext (Subtype.ext he.1)
      (congrArg Sum.inr (Subtype.ext (congrArg (fun z : InteriorParameter => z.val) he.2)))

theorem intersectionRawMap_isOpenMap : IsOpenMap (intersectionRawMap src dst T) :=
  ((intervalFamilyRawMap_isOpenMap src dst T (1 / 4) (2 / 5) (by norm_num) (by norm_num)).sumElim
    (intervalFamilyRawMap_isOpenMap src dst T (3 / 5) (3 / 4) (by norm_num) (by norm_num))).comp
      (Homeomorph.prodSumDistrib : (NonTreeEdge src dst T × ArmParameter) ≃ₜ
        ((NonTreeEdge src dst T × LeftArmParameter) ⊕ (NonTreeEdge src dst T × RightArmParameter))).isOpenMap

theorem intersectionRawMap_mem (p : NonTreeEdge src dst T × ArmParameter) :
    intersectionRawMap src dst T p ∈ CutTreeSet src dst T ∩ MiddleSet src dst T := by
  rcases p with ⟨e, t | t⟩
  · constructor
    · exact (interior_mem_cut src dst T _ _).mpr (Or.inr (Or.inl t.property.2))
    · exact (interior_mem_middle src dst T _ _).mpr
        ⟨e.property, t.property.1, t.property.2.trans_le (by norm_num)⟩
  · constructor
    · exact (interior_mem_cut src dst T _ _).mpr (Or.inr (Or.inr t.property.1))
    · exact (interior_mem_middle src dst T _ _).mpr
        ⟨e.property, (by norm_num : (1 / 4 : ℝ) ≤ 3 / 5).trans_lt t.property.1, t.property.2⟩

def intersectionMap : C(NonTreeEdge src dst T × ArmParameter,
    ↥(CutTreeSet src dst T ∩ MiddleSet src dst T)) :=
  ⟨fun p => ⟨intersectionRawMap src dst T p, intersectionRawMap_mem src dst T p⟩,
    (intersectionRawMap src dst T).continuous.subtype_mk _⟩

theorem intersectionMap_bijective : Function.Bijective (intersectionMap src dst T) := by
  constructor
  · intro x y h
    exact intersectionRawMap_injective src dst T (congrArg Subtype.val h)
  · rintro ⟨x, hx⟩
    rcases realization_cases src dst x with ⟨v, rfl⟩ | ⟨e, t, rfl⟩
    · exact False.elim (vertex_not_mem_middle src dst T v hx.2)
    · have hm := (interior_mem_middle src dst T e t).mp hx.2
      have hu := (interior_mem_cut src dst T e t).mp hx.1
      rcases hu with he | hl | hr
      · exact False.elim (hm.1 he)
      · exact ⟨(⟨e, hm.1⟩, Sum.inl ⟨t.val, hm.2.1, hl⟩), rfl⟩
      · exact ⟨(⟨e, hm.1⟩, Sum.inr ⟨t.val, hr, hm.2.2⟩), rfl⟩

theorem intersectionMap_isOpenMap : IsOpenMap (intersectionMap src dst T) := by
  intro S hS
  have heq : intersectionMap src dst T '' S = Subtype.val ⁻¹' (intersectionRawMap src dst T '' S) := by
    ext x
    constructor
    · rintro ⟨p, hp, he⟩
      exact ⟨p, hp, congrArg Subtype.val he⟩
    · rintro ⟨p, hp, he⟩
      exact ⟨p, hp, Subtype.ext he⟩
  rw [heq]
  exact (intersectionRawMap_isOpenMap src dst T _ hS).preimage continuous_subtype_val

def intersectionHomeomorph : ↥(CutTreeSet src dst T ∩ MiddleSet src dst T) ≃ₜ
    (NonTreeEdge src dst T × ArmParameter) :=
  ((Equiv.ofBijective (intersectionMap src dst T) (intersectionMap_bijective src dst T)).toHomeomorphOfContinuousOpen
    (intersectionMap src dst T).continuous (intersectionMap_isOpenMap src dst T)).symm

def intersectionLabel : C(↥(CutTreeSet src dst T ∩ MiddleSet src dst T), NonTreeEdge src dst T × ArmSide) :=
  ⟨fun x => ((intersectionHomeomorph src dst T x).1, armSideMap (intersectionHomeomorph src dst T x).2),
    (intersectionHomeomorph src dst T).continuous.fst.prodMk
      (armSideMap.continuous.comp (intersectionHomeomorph src dst T).continuous.snd)⟩

theorem intersection_path_label {x y : ↥(CutTreeSet src dst T ∩ MiddleSet src dst T)} (p : Path x y) :
    intersectionLabel src dst T x = intersectionLabel src dst T y := by
  have h := (inferInstance : PreconnectedSpace I).constant
    ((intersectionLabel src dst T).continuous.comp p.continuous) (x := (0 : I)) (y := 1)
  simpa using h

end ArmsTopology

private theorem interval_blend_mem {a b : ℝ} (s : I) (x p : Set.Ioo a b) :
    (1 - (s : ℝ)) * (x : ℝ) + (s : ℝ) * (p : ℝ) ∈ Set.Ioo a b := by
  by_cases hs : (s : ℝ) = 1
  · simp [hs]
  · have hs' : (s : ℝ) < 1 := lt_of_le_of_ne s.property.2 hs
    have hc : 0 < 1 - (s : ℝ) := sub_pos.mpr hs'
    constructor
    · have hx := mul_pos hc (sub_pos.mpr x.property.1)
      have hp := mul_nonneg s.property.1 (sub_pos.mpr p.property.1).le
      nlinarith
    · have hx := mul_pos hc (sub_pos.mpr x.property.2)
      have hp := mul_nonneg s.property.1 (sub_pos.mpr p.property.2).le
      nlinarith

private def intervalContraction {a b : ℝ} (p : Set.Ioo a b) :
    (ContinuousMap.id (Set.Ioo a b)).Homotopy (ContinuousMap.const _ p) where
  toFun z := ⟨(1 - (z.1 : ℝ)) * (z.2 : ℝ) + (z.1 : ℝ) * (p : ℝ), interval_blend_mem z.1 z.2 p⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop
  map_zero_left x := by apply Subtype.ext; simp
  map_one_left x := by apply Subtype.ext; simp

private theorem interval_contractible {a b : ℝ} (p : Set.Ioo a b) : ContractibleSpace (Set.Ioo a b) :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨p, ⟨intervalContraction p⟩⟩

section ComponentFibers
variable [TopologicalSpace V] [DiscreteTopology V] [TopologicalSpace E] [DiscreteTopology E]
  [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

@[simp] theorem middleHomeomorph_middleMap (p : NonTreeEdge src dst T × Set.Ioo (1 / 4 : ℝ) (3 / 4)) :
    middleHomeomorph src dst T (middleMap src dst T p) = p :=
  (middleHomeomorph src dst T).apply_symm_apply p

def MiddleFiber (e : NonTreeEdge src dst T) : Set (MiddleSet src dst T) := {x | middleLabel src dst T x = e}

theorem middle_anchor_mem (e : NonTreeEdge src dst T) (t : Set.Ioo (1 / 4 : ℝ) (3 / 4)) :
    (middleHomeomorph src dst T).symm (e, t) ∈ MiddleFiber src dst T e := by
  simp [MiddleFiber, middleLabel]

def middleFiberHomeomorph (e : NonTreeEdge src dst T) :
    MiddleFiber src dst T e ≃ₜ Set.Ioo (1 / 4 : ℝ) (3 / 4) where
  toFun x := (middleHomeomorph src dst T x.val).2
  invFun t := ⟨(middleHomeomorph src dst T).symm (e, t), middle_anchor_mem src dst T e t⟩
  left_inv x := by
    apply Subtype.ext
    apply (middleHomeomorph src dst T).injective
    rw [Homeomorph.apply_symm_apply]
    exact Prod.ext x.property.symm rfl
  right_inv t := by simp
  continuous_toFun := ((middleHomeomorph src dst T).continuous.comp continuous_subtype_val).snd
  continuous_invFun := ((middleHomeomorph src dst T).symm.continuous.comp
    (continuous_const.prodMk continuous_id)).subtype_mk _

theorem middleFiber_contractible (e : NonTreeEdge src dst T) : ContractibleSpace (MiddleFiber src dst T e) := by
  let p : Set.Ioo (1 / 4 : ℝ) (3 / 4) := ⟨1 / 2, by norm_num, by norm_num⟩
  let : ContractibleSpace (Set.Ioo (1 / 4 : ℝ) (3 / 4)) := interval_contractible p
  exact (middleFiberHomeomorph src dst T e).contractibleSpace

theorem middle_joined_iff (x y : MiddleSet src dst T) : Joined x y ↔ middleLabel src dst T x = middleLabel src dst T y := by
  constructor
  · rintro ⟨p⟩
    exact middle_path_label src dst T p
  · intro h
    let e := middleLabel src dst T x
    let x' : MiddleFiber src dst T e := ⟨x, rfl⟩
    let y' : MiddleFiber src dst T e := ⟨y, h.symm⟩
    let : ContractibleSpace (MiddleFiber src dst T e) := middleFiber_contractible src dst T e
    exact (PathConnectedSpace.joined x' y').map continuous_subtype_val

end ComponentFibers

private theorem leafRemoved_isTree [Fintype V] [Fintype E] (l : V) (e0 : E)
    (hincident : ∀ f : E, (src f = l ∨ dst f = l) → f = e0)
    (he0 : src e0 = l ∨ dst e0 = l) (hdeg : (underlying src dst).degree l = 1)
    (ht : (underlying src dst).IsTree) :
    (underlying (leafRemovedSource src dst l e0 hincident) (leafRemovedTarget src dst l e0 hincident)).IsTree := by
  rw [leafRemoved_underlying src dst l e0 hincident he0]
  exact ⟨ht.connected.induce_compl_singleton_of_degree_eq_one hdeg, ht.isAcyclic.induce _⟩

private theorem leafRemoved_card_lt [Fintype V] [DecidableEq V] (l : V) : Fintype.card {v : V // v ≠ l} < Fintype.card V := by
  classical
  apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
  intro h
  rcases h l with ⟨v, hv⟩
  exact v.property hv

/-! Actual quotient lift from the minimal endpoint relations. -/
private theorem endpoint_compatible {Y : Type*} (f : Raw V E → Y)
    (h0 : ∀ e, f (.inr (e, 0)) = f (.inl (src e)))
    (h1 : ∀ e, f (.inr (e, 1)) = f (.inl (dst e)))
    {a b : Raw V E} (h : FiniteMultigraphRealization.normalize src dst a =
      FiniteMultigraphRealization.normalize src dst b) : f a = f b := by
  have he := (normalize_eq_iff_eqvGen src dst a b).mp h
  clear h
  induction he with
  | rel _ _ h => cases h with
    | start e => exact h0 e
    | finish e => exact h1 e
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

section LeafTopologicalContraction
variable [TopologicalSpace V] [DiscreteTopology V] [TopologicalSpace E] [DiscreteTopology E]
  [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

private def endpointLift {Y : Type*} [TopologicalSpace Y] (f : C(Raw V E, Y))
    (h0 : ∀ e, f (.inr (e, 0)) = f (.inl (src e)))
    (h1 : ∀ e, f (.inr (e, 1)) = f (.inl (dst e))) : C(Realization src dst, Y) :=
  ⟨Quotient.lift f (fun _ _ h => endpoint_compatible src dst f h0 h1 h),
    Continuous.quotient_lift f.continuous (fun _ _ h => endpoint_compatible src dst f h0 h1 h)⟩

private theorem affine_leaf_mem (s t : I) :
    (s : ℝ) + (1 - (s : ℝ)) * (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have h := mul_nonneg (sub_nonneg.mpr s.property.2) t.property.1
  have h' := mul_le_mul_of_nonneg_left t.property.2 (sub_nonneg.mpr s.property.2)
  constructor <;> nlinarith [s.property.1]

private theorem affine_target_mem (s t : I) :
    (1 - (s : ℝ)) * (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact mul_nonneg (sub_nonneg.mpr s.property.2) t.property.1
  · have h := mul_le_mul_of_nonneg_left t.property.2 (sub_nonneg.mpr s.property.2)
    nlinarith [s.property.1]

private def leafSourceBlend : C(I × I, I) :=
  ⟨fun p => ⟨(p.1 : ℝ) + (1 - (p.1 : ℝ)) * (p.2 : ℝ), affine_leaf_mem p.1 p.2⟩,
    by apply Continuous.subtype_mk; fun_prop⟩

private def leafTargetBlend : C(I × I, I) :=
  ⟨fun p => ⟨(1 - (p.1 : ℝ)) * (p.2 : ℝ), affine_target_mem p.1 p.2⟩,
    by apply Continuous.subtype_mk; fun_prop⟩

private def leafVertexCurve (l : V) (e0 : E) (v : V) : C(I, Realization src dst) :=
  if v = l then if src e0 = l then edgeMap src dst e0
    else (edgeMap src dst e0).comp ⟨fun s => unitInterval.symm s, unitInterval.continuous_symm⟩
  else ContinuousMap.const _ (vertexMap src dst v)

private def leafEdgeSurface (l : V) (e0 e : E) : C(I × I, Realization src dst) :=
  if e = e0 then (edgeMap src dst e0).comp
    (if src e0 = l then leafSourceBlend else leafTargetBlend)
  else (edgeMap src dst e).comp ContinuousMap.snd

private def leafRawHomotopy (l : V) (e0 : E) : C(I × Raw V E, Realization src dst) :=
  (sumContinuousMaps
    ((discreteFamilyEval (leafVertexCurve src dst l e0)).comp
      ⟨fun p : I × V => (p.2, p.1), continuous_snd.prodMk continuous_fst⟩)
    ((discreteFamilyEval (leafEdgeSurface src dst l e0)).comp
      ⟨fun p : I × (E × I) => (p.2.1, (p.1, p.2.2)),
        continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd)⟩)).comp
      ⟨(Homeomorph.prodSumDistrib : I × Raw V E ≃ₜ (I × V) ⊕ (I × (E × I))),
        Homeomorph.prodSumDistrib.continuous⟩

private theorem leafRaw_vertex (l : V) (e0 : E) (s : I) (v : V) :
    leafRawHomotopy src dst l e0 (s, .inl v) = leafVertexCurve src dst l e0 v s := rfl

private theorem leafRaw_edge (l : V) (e0 : E) (s t : I) (e : E) :
    leafRawHomotopy src dst l e0 (s, .inr (e, t)) = leafEdgeSurface src dst l e0 e (s, t) := rfl

private theorem leafRaw_endpoints (l a : V) (e0 : E) (hal : a ≠ l)
    (hends : (src e0 = l ∧ dst e0 = a) ∨ (src e0 = a ∧ dst e0 = l))
    (hincident : ∀ e, (src e = l ∨ dst e = l) → e = e0) (s : I) :
    (∀ e, leafRawHomotopy src dst l e0 (s, .inr (e, 0)) =
      leafRawHomotopy src dst l e0 (s, .inl (src e))) ∧
    (∀ e, leafRawHomotopy src dst l e0 (s, .inr (e, 1)) =
      leafRawHomotopy src dst l e0 (s, .inl (dst e))) := by
  constructor <;> intro e <;> by_cases he : e = e0
  · subst e
    rcases hends with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · simp [leafRaw_vertex, leafRaw_edge, leafVertexCurve, leafEdgeSurface, hs,
        leafSourceBlend]
    · simp [leafRaw_vertex, leafRaw_edge, leafVertexCurve, leafEdgeSurface, hs, ht,
        hal, leafTargetBlend, unitInterval.symm]
  · have hs : src e ≠ l := fun h => he (hincident e (Or.inl h))
    simp [leafRaw_vertex, leafRaw_edge, leafVertexCurve, leafEdgeSurface, he, hs]
  · subst e
    rcases hends with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · simp [leafRaw_vertex, leafRaw_edge, leafVertexCurve, leafEdgeSurface, hs, ht,
        hal, leafSourceBlend]
    · simp [leafRaw_vertex, leafRaw_edge, leafVertexCurve, leafEdgeSurface, hs, ht,
        hal, leafTargetBlend, unitInterval.symm]
  · have ht : dst e ≠ l := fun h => he (hincident e (Or.inr h))
    simp [leafRaw_vertex, leafRaw_edge, leafVertexCurve, leafEdgeSurface, he, ht]

private def leafJointMap (l a : V) (e0 : E) (hal : a ≠ l)
    (hends : (src e0 = l ∧ dst e0 = a) ∨ (src e0 = a ∧ dst e0 = l))
    (hincident : ∀ e, (src e = l ∨ dst e = l) → e = e0) :
    C(I × Realization src dst, Realization src dst) :=
  jointDescent src dst (leafRawHomotopy src dst l e0)
    (fun s _ _ h => endpoint_compatible src dst (fun z => leafRawHomotopy src dst l e0 (s, z))
      (leafRaw_endpoints src dst l a e0 hal hends hincident s).1
      (leafRaw_endpoints src dst l a e0 hal hends hincident s).2 h)

private def removedRawInclusion (l : V) (e0 : E) :
    C(Raw {v : V // v ≠ l} {e : E // e ≠ e0}, Raw V E) :=
  ⟨Sum.map Subtype.val (Prod.map Subtype.val id),
    continuous_subtype_val.sumMap (continuous_subtype_val.prodMap continuous_id)⟩

private def leafInclusion (l : V) (e0 : E)
    (hincident : ∀ e, (src e = l ∨ dst e = l) → e = e0) :
    C(Realization (leafRemovedSource src dst l e0 hincident)
      (leafRemovedTarget src dst l e0 hincident), Realization src dst) :=
  endpointLift _ _ ((quotientContinuousMap src dst).comp (removedRawInclusion l e0))
    (fun e => edgeMap_zero src dst e.val) (fun e => edgeMap_one src dst e.val)

private def leafRetractRaw (l a : V) (e0 : E) (hal : a ≠ l)
    (hincident : ∀ e, (src e = l ∨ dst e = l) → e = e0) :
    C(Raw V E, Realization (leafRemovedSource src dst l e0 hincident)
      (leafRemovedTarget src dst l e0 hincident)) :=
  sumContinuousMaps
    ⟨fun v => vertexMap (leafRemovedSource src dst l e0 hincident)
      (leafRemovedTarget src dst l e0 hincident) (if h : v = l then ⟨a, hal⟩ else ⟨v, h⟩),
      continuous_of_discreteTopology⟩
    (discreteFamilyEval (fun e : E => if h : e = e0 then ContinuousMap.const _
      (vertexMap (leafRemovedSource src dst l e0 hincident)
        (leafRemovedTarget src dst l e0 hincident) ⟨a, hal⟩)
      else edgeMap (leafRemovedSource src dst l e0 hincident)
        (leafRemovedTarget src dst l e0 hincident) ⟨e, h⟩))

private theorem leafRetractRaw_endpoints (l a : V) (e0 : E) (hal : a ≠ l)
    (hends : (src e0 = l ∧ dst e0 = a) ∨ (src e0 = a ∧ dst e0 = l))
    (hincident : ∀ e, (src e = l ∨ dst e = l) → e = e0) :
    (∀ e, leafRetractRaw src dst l a e0 hal hincident (.inr (e, 0)) =
      leafRetractRaw src dst l a e0 hal hincident (.inl (src e))) ∧
    (∀ e, leafRetractRaw src dst l a e0 hal hincident (.inr (e, 1)) =
      leafRetractRaw src dst l a e0 hal hincident (.inl (dst e))) := by
  constructor <;> intro e <;> by_cases he : e = e0
  · subst e
    rcases hends with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;>
      simp [leafRetractRaw, sumContinuousMaps, discreteFamilyEval, hs, ht, hal]
  · have hs : src e ≠ l := fun h => he (hincident e (Or.inl h))
    simp [leafRetractRaw, sumContinuousMaps, discreteFamilyEval, he, hs, leafRemovedSource]
  · subst e
    rcases hends with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;>
      simp [leafRetractRaw, sumContinuousMaps, discreteFamilyEval, hs, ht, hal]
  · have ht : dst e ≠ l := fun h => he (hincident e (Or.inr h))
    simp [leafRetractRaw, sumContinuousMaps, discreteFamilyEval, he, ht, leafRemovedTarget]

private def leafRetraction (l a : V) (e0 : E) (hal : a ≠ l)
    (hends : (src e0 = l ∧ dst e0 = a) ∨ (src e0 = a ∧ dst e0 = l))
    (hincident : ∀ e, (src e = l ∨ dst e = l) → e = e0) :
    C(Realization src dst, Realization (leafRemovedSource src dst l e0 hincident)
      (leafRemovedTarget src dst l e0 hincident)) :=
  endpointLift src dst (leafRetractRaw src dst l a e0 hal hincident)
    (leafRetractRaw_endpoints src dst l a e0 hal hends hincident).1
    (leafRetractRaw_endpoints src dst l a e0 hal hends hincident).2

private theorem leafJoint_vertex (l a : V) (e0 : E) (hal : a ≠ l)
    (hends : (src e0 = l ∧ dst e0 = a) ∨ (src e0 = a ∧ dst e0 = l))
    (hincident : ∀ e, (src e = l ∨ dst e = l) → e = e0) (s : I) (v : V) :
    leafJointMap src dst l a e0 hal hends hincident (s, vertexMap src dst v) =
      leafVertexCurve src dst l e0 v s := rfl

private theorem leafJoint_edge (l a : V) (e0 : E) (hal : a ≠ l)
    (hends : (src e0 = l ∧ dst e0 = a) ∨ (src e0 = a ∧ dst e0 = l))
    (hincident : ∀ e, (src e = l ∨ dst e = l) → e = e0) (s t : I) (e : E) :
    leafJointMap src dst l a e0 hal hends hincident (s, edgeMap src dst e t) =
      leafEdgeSurface src dst l e0 e (s, t) := rfl

private theorem leafRetraction_vertex (l a : V) (e0 : E) (hal : a ≠ l)
    (hends : (src e0 = l ∧ dst e0 = a) ∨ (src e0 = a ∧ dst e0 = l))
    (hincident : ∀ e, (src e = l ∨ dst e = l) → e = e0) (v : V) :
    leafRetraction src dst l a e0 hal hends hincident (vertexMap src dst v) =
      vertexMap (leafRemovedSource src dst l e0 hincident) (leafRemovedTarget src dst l e0 hincident)
        (if h : v = l then ⟨a, hal⟩ else ⟨v, h⟩) := rfl

private theorem leafRetraction_edge (l a : V) (e0 : E) (hal : a ≠ l)
    (hends : (src e0 = l ∧ dst e0 = a) ∨ (src e0 = a ∧ dst e0 = l))
    (hincident : ∀ e, (src e = l ∨ dst e = l) → e = e0) (e : E) (t : I) :
    leafRetraction src dst l a e0 hal hends hincident (edgeMap src dst e t) =
      if h : e = e0 then vertexMap (leafRemovedSource src dst l e0 hincident)
        (leafRemovedTarget src dst l e0 hincident) ⟨a, hal⟩ else
        edgeMap (leafRemovedSource src dst l e0 hincident) (leafRemovedTarget src dst l e0 hincident) ⟨e, h⟩ t := by
  by_cases he : e = e0 <;>
    simp [leafRetraction, endpointLift, leafRetractRaw, sumContinuousMaps, discreteFamilyEval, edgeMap,
      quotientMap, he]; rfl

private theorem leafInclusion_vertex (l : V) (e0 : E)
    (hincident : ∀ e, (src e = l ∨ dst e = l) → e = e0) (v : {v : V // v ≠ l}) :
    leafInclusion src dst l e0 hincident
      (vertexMap (leafRemovedSource src dst l e0 hincident) (leafRemovedTarget src dst l e0 hincident) v) =
      vertexMap src dst v.val := rfl

private theorem leafInclusion_edge (l : V) (e0 : E)
    (hincident : ∀ e, (src e = l ∨ dst e = l) → e = e0) (e : {e : E // e ≠ e0}) (t : I) :
    leafInclusion src dst l e0 hincident
      (edgeMap (leafRemovedSource src dst l e0 hincident) (leafRemovedTarget src dst l e0 hincident) e t) =
      edgeMap src dst e.val t := rfl

private def leafContraction (l a : V) (e0 : E) (hal : a ≠ l)
    (hends : (src e0 = l ∧ dst e0 = a) ∨ (src e0 = a ∧ dst e0 = l))
    (hincident : ∀ e, (src e = l ∨ dst e = l) → e = e0) (r : V) (hr : r ≠ l) :
    (ContinuousMap.id (Realization src dst)).HomotopyRel
      ((leafInclusion src dst l e0 hincident).comp (leafRetraction src dst l a e0 hal hends hincident))
      {vertexMap src dst r} where
  toContinuousMap := leafJointMap src dst l a e0 hal hends hincident
  map_zero_left x := by
    rcases quotientMap_surjective src dst x with ⟨v | ⟨e, t⟩, rfl⟩
    · change leafJointMap src dst l a e0 hal hends hincident (0, vertexMap src dst v) = vertexMap src dst v
      rw [leafJoint_vertex]
      by_cases hv : v = l
      · subst v
        rcases hends with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp [leafVertexCurve, hs, ht, hal]
      · simp [leafVertexCurve, hv]
    · change leafJointMap src dst l a e0 hal hends hincident (0, edgeMap src dst e t) = edgeMap src dst e t
      rw [leafJoint_edge]
      by_cases he : e = e0
      · subst e
        rcases hends with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;>
          simp [leafEdgeSurface, hs, ht, hal, leafSourceBlend, leafTargetBlend]
      · simp [leafEdgeSurface, he]
  map_one_left x := by
    rcases quotientMap_surjective src dst x with ⟨v | ⟨e, t⟩, rfl⟩
    · change leafJointMap src dst l a e0 hal hends hincident (1, vertexMap src dst v) =
        leafInclusion src dst l e0 hincident (leafRetraction src dst l a e0 hal hends hincident (vertexMap src dst v))
      rw [leafJoint_vertex, leafRetraction_vertex]
      by_cases hv : v = l
      · subst v
        rcases hends with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;>
          simp [leafVertexCurve, hs, ht, hal, leafInclusion_vertex]
      · simp [leafVertexCurve, hv, leafInclusion_vertex]
    · change leafJointMap src dst l a e0 hal hends hincident (1, edgeMap src dst e t) =
        leafInclusion src dst l e0 hincident (leafRetraction src dst l a e0 hal hends hincident (edgeMap src dst e t))
      rw [leafJoint_edge, leafRetraction_edge]
      by_cases he : e = e0
      · subst e
        rcases hends with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;>
          simp [leafEdgeSurface, hs, ht, hal, leafSourceBlend, leafTargetBlend, leafInclusion_vertex]
      · simp [leafEdgeSurface, he, leafInclusion_edge]
  prop' s x hx := by
    have hx' : x = vertexMap src dst r := Set.mem_singleton_iff.mp hx
    subst x
    change leafJointMap src dst l a e0 hal hends hincident (s, vertexMap src dst r) = vertexMap src dst r
    rw [leafJoint_vertex]
    simp [leafVertexCurve, hr]
private theorem leafRetraction_leafInclusion (l a : V) (e0 : E) (hal : a ≠ l)
    (hends : (src e0 = l ∧ dst e0 = a) ∨ (src e0 = a ∧ dst e0 = l))
    (hincident : ∀ e, (src e = l ∨ dst e = l) → e = e0)
    (x : Realization (leafRemovedSource src dst l e0 hincident) (leafRemovedTarget src dst l e0 hincident)) :
    leafRetraction src dst l a e0 hal hends hincident (leafInclusion src dst l e0 hincident x) = x := by
  rcases quotientMap_surjective (leafRemovedSource src dst l e0 hincident)
    (leafRemovedTarget src dst l e0 hincident) x with ⟨v | ⟨e, t⟩, rfl⟩
  · change leafRetraction src dst l a e0 hal hends hincident
      (leafInclusion src dst l e0 hincident (vertexMap _ _ v)) = vertexMap _ _ v
    rw [leafInclusion_vertex, leafRetraction_vertex]
    simp only [v.property, ↓reduceDIte]
  · change leafRetraction src dst l a e0 hal hends hincident
      (leafInclusion src dst l e0 hincident (edgeMap _ _ e t)) = edgeMap _ _ e t
    rw [leafInclusion_edge, leafRetraction_edge]
    simp only [e.property, ↓reduceDIte]

private theorem leafInclusion_isClosedEmbedding (l a : V) (e0 : E) (hal : a ≠ l)
    (hends : (src e0 = l ∧ dst e0 = a) ∨ (src e0 = a ∧ dst e0 = l))
    (hincident : ∀ e, (src e = l ∨ dst e = l) → e = e0) :
    IsClosedEmbedding (leafInclusion src dst l e0 hincident) := by
  apply (leafInclusion src dst l e0 hincident).continuous.isClosedEmbedding
  intro x y h
  have h' := congrArg (leafRetraction src dst l a e0 hal hends hincident) h
  simpa only [leafRetraction_leafInclusion] using h'

private theorem leafContraction_fixed_subtree (l a : V) (e0 : E) (hal : a ≠ l)
    (hends : (src e0 = l ∧ dst e0 = a) ∨ (src e0 = a ∧ dst e0 = l))
    (hincident : ∀ e, (src e = l ∨ dst e = l) → e = e0) (r : V) (hr : r ≠ l) (s : I)
    (x : Realization (leafRemovedSource src dst l e0 hincident) (leafRemovedTarget src dst l e0 hincident)) :
    leafContraction src dst l a e0 hal hends hincident r hr (s, leafInclusion src dst l e0 hincident x) =
      leafInclusion src dst l e0 hincident x := by
  change leafJointMap src dst l a e0 hal hends hincident (s, leafInclusion src dst l e0 hincident x) = _
  rcases quotientMap_surjective (leafRemovedSource src dst l e0 hincident)
    (leafRemovedTarget src dst l e0 hincident) x with ⟨v | ⟨e, t⟩, rfl⟩
  · change leafJointMap src dst l a e0 hal hends hincident (s, leafInclusion src dst l e0 hincident (vertexMap _ _ v)) = _
    rw [leafInclusion_vertex, leafJoint_vertex]
    simp [leafVertexCurve, v.property]
    rfl
  · change leafJointMap src dst l a e0 hal hends hincident (s, leafInclusion src dst l e0 hincident (edgeMap _ _ e t)) = _
    rw [leafInclusion_edge, leafJoint_edge]
    simp [leafEdgeSurface, e.property]
    rfl
end LeafTopologicalContraction

private theorem endpoint_tree_contraction_at_card (n : ℕ) :
    ∀ {A B : Type u} [TopologicalSpace A] [DiscreteTopology A]
      [TopologicalSpace B] [DiscreteTopology B] [DecidableEq A] [DecidableEq B]
      [Fintype A] [Fintype B] (s d : B → A), Fintype.card A = n →
      (∀ e, s e ≠ d e) → Function.Injective (fun e => Sym2.mk (s e) (d e)) →
      (underlying s d).IsTree → ∀ r : A,
      Nonempty ((ContinuousMap.id (Realization s d)).HomotopyRel
        (ContinuousMap.const _ (vertexMap s d r)) {vertexMap s d r}) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A B _ _ _ _ _ _ _ _ s d hn hnl hp ht r
    classical
    rcases subsingleton_or_nontrivial A with hA | hA
    · let : Subsingleton A := hA
      let : IsEmpty B := ⟨fun e => hnl e (Subsingleton.elim _ _)⟩
      have hsub : Subsingleton (Realization s d) :=
        ⟨fun x y => (noEdgeHomeomorph s d).injective (Subsingleton.elim _ _)⟩
      let := hsub
      exact ⟨{
        toFun := fun p => p.2
        continuous_toFun := continuous_snd
        map_zero_left := fun _ => rfl
        map_one_left := fun _ => Subsingleton.elim _ _
        prop' := fun _ _ _ => rfl }⟩
    · let : Nontrivial A := hA
      let : DecidableRel (underlying s d).Adj := underlyingAdjDecision s d
      rcases ht.exists_ne_and_degree_eq_one with ⟨l₁, l₂, hne, hd₁, hd₂⟩
      have hleaf : ∃ l : A, l ≠ r ∧ (underlying s d).degree l = 1 := by
        by_cases hl : l₁ = r
        · subst l₁; exact ⟨l₂, hne.symm, hd₂⟩
        · exact ⟨l₁, hl, hd₁⟩
      rcases hleaf with ⟨l, hlr, hdeg⟩
      rcases leaf_original_edge_exists s d hp hnl l hdeg with ⟨a, e0, hal, hends, hinc⟩
      have he : (s e0 = l ∧ d e0 = a) ∨ (s e0 = a ∧ d e0 = l) := Sym2.eq_iff.mp hends
      have he0 : s e0 = l ∨ d e0 = l := he.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
      let s' := leafRemovedSource s d l e0 hinc
      let d' := leafRemovedTarget s d l e0 hinc
      let r' : {v : A // v ≠ l} := ⟨r, hlr.symm⟩
      have hnl' : ∀ e, s' e ≠ d' e := by
        intro e hh
        exact hnl e.val (congrArg Subtype.val hh)
      have hp' : Function.Injective (fun e => Sym2.mk (s' e) (d' e)) := by
        intro e f hh
        apply Subtype.ext
        apply hp
        apply Sym2.eq_iff.mpr
        rcases Sym2.eq_iff.mp hh with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · exact Or.inl ⟨congrArg Subtype.val hs, congrArg Subtype.val hd⟩
        · exact Or.inr ⟨congrArg Subtype.val hs, congrArg Subtype.val hd⟩
      have ht' : (underlying s' d').IsTree := leafRemoved_isTree s d l e0 hinc he0 hdeg ht
      have hcard : Fintype.card {v : A // v ≠ l} < n := by
        rw [← hn]
        exact leafRemoved_card_lt l
      rcases ih _ hcard s' d' rfl hnl' hp' ht' r' with ⟨H⟩
      let R := leafRetraction s d l a e0 hal he hinc
      let J := leafInclusion s d l e0 hinc
      have hR : R (vertexMap s d r) = vertexMap s' d' r' := by
        simp [R, leafRetraction_vertex, hlr.symm, r', s', d']
      have hJ : J (vertexMap s' d' r') = vertexMap s d r := rfl
      let K : (J.comp R).HomotopyRel (ContinuousMap.const _ (vertexMap s d r))
          {vertexMap s d r} := {
        toFun := fun p => J (H (p.1, R p.2))
        continuous_toFun := J.continuous.comp (H.continuous.comp
          (continuous_fst.prodMk (R.continuous.comp continuous_snd)))
        map_zero_left := fun x => by simp
        map_one_left := fun x => by simpa using hJ
        prop' := fun t x hx => by
          have hx' : x = vertexMap s d r := Set.mem_singleton_iff.mp hx
          subst x
          change J (H (t, R (vertexMap s d r))) = J (R (vertexMap s d r))
          rw [hR, H.eq_fst t (Set.mem_singleton _)]
          rfl }
      exact ⟨(leafContraction s d l a e0 hal he hinc r hlr.symm).trans K⟩

section TreeContractionOutput
variable [TopologicalSpace V] [DiscreteTopology V] [TopologicalSpace E] [DiscreteTopology E]
  [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem tree_contraction_exists (r : V) :
    Nonempty ((ContinuousMap.id (TreeRealization src dst T)).HomotopyRel
      (ContinuousMap.const _ (treeRoot src dst T r)) {treeRoot src dst T r}) := by
  have hp : Function.Injective (fun e : TreeEdge src dst T =>
      Sym2.mk (treeSource src dst T e) (treeTarget src dst T e)) := by
    intro e f h
    exact Subtype.ext (treeEdge_eq_of_same_ends src dst T e.property f.property h)
  have ht : (underlying (treeSource src dst T) (treeTarget src dst T)).IsTree := by
    rw [underlying_tree_eq]
    exact T.isTree
  exact endpoint_tree_contraction_at_card (Fintype.card V)
    (treeSource src dst T) (treeTarget src dst T) rfl (treeEdge_nonloop src dst T) hp ht r

def treeContraction (r : V) :
    (ContinuousMap.id (TreeRealization src dst T)).HomotopyRel
      (ContinuousMap.const _ (treeRoot src dst T r)) {treeRoot src dst T r} :=
  Classical.choice (tree_contraction_exists src dst T r)

@[simp] theorem treeContraction_root (r : V) (s : I) :
    treeContraction src dst T r (s, treeRoot src dst T r) = treeRoot src dst T r :=
  (treeContraction src dst T r).eq_fst s (Set.mem_singleton _)

theorem treeRealization_contractible (r : V) : ContractibleSpace (TreeRealization src dst T) :=
  (contractible_iff_id_nullhomotopic _).mpr
    ⟨treeRoot src dst T r, ⟨(treeContraction src dst T r).toHomotopy⟩⟩

end TreeContractionOutput

/-! Actual restricted Raw preimage for U, before the joint hair deformation. -/
section CutRawCoordinates
variable [TopologicalSpace V] [DiscreteTopology V] [TopologicalSpace E] [DiscreteTopology E]
  [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

abbrev AdmittedParameter (e : E) := {t : I // edgeMap src dst e t ∈ CutTreeSet src dst T}
abbrev CutRawModel := V ⊕ (Σ e : E, AdmittedParameter src dst T e)
abbrev CutRawPreimage := (quotientMap src dst) ⁻¹' CutTreeSet src dst T

private theorem admitted_isOpen (e : E) :
    IsOpen {t : I | edgeMap src dst e t ∈ CutTreeSet src dst T} :=
  (isOpen_cutTree src dst T).preimage (edgeMap src dst e).continuous

private def cutRawAmbient : C(CutRawModel src dst T, Raw V E) :=
  sumContinuousMaps ⟨Sum.inl, continuous_inl⟩
    ⟨fun p => Sum.inr (p.1, p.2.val), continuous_inr.comp
      (continuous_sigma (fun _ => continuous_const.prodMk continuous_subtype_val))⟩

private theorem cutRawAmbient_mem (p : CutRawModel src dst T) :
    cutRawAmbient src dst T p ∈ CutRawPreimage src dst T := by
  rcases p with v | ⟨e, t⟩
  · exact vertex_mem_cut src dst T v
  · exact t.property

def cutRawMap : C(CutRawModel src dst T, CutRawPreimage src dst T) :=
  ⟨fun p => ⟨cutRawAmbient src dst T p, cutRawAmbient_mem src dst T p⟩,
    (cutRawAmbient src dst T).continuous.subtype_mk _⟩

private theorem cutRawMap_bijective : Function.Bijective (cutRawMap src dst T) := by
  constructor
  · intro x y h
    have hv := congrArg Subtype.val h
    rcases x with v | ⟨e, t⟩ <;> rcases y with w | ⟨f, s⟩
    · exact congrArg Sum.inl (Sum.inl.inj hv)
    · simp [cutRawMap, cutRawAmbient, sumContinuousMaps] at hv
    · simp [cutRawMap, cutRawAmbient, sumContinuousMaps] at hv
    · have he : e = f := congrArg Prod.fst (Sum.inr.inj hv)
      subst f
      have hts : t.val = s.val := congrArg Prod.snd (Sum.inr.inj hv)
      exact congrArg Sum.inr (congrArg (Sigma.mk e) (Subtype.ext hts))
  · rintro ⟨v | ⟨e, t⟩, hx⟩
    · exact ⟨Sum.inl v, rfl⟩
    · exact ⟨Sum.inr ⟨e, ⟨t, hx⟩⟩, rfl⟩

private theorem admittedFamily_isOpenMap :
    IsOpenMap (fun p : Σ e : E, AdmittedParameter src dst T e => (p.1, p.2.val)) := by
  intro S hS
  have heq : (fun p : Σ e : E, AdmittedParameter src dst T e => (p.1, p.2.val)) '' S =
      ⋃ e : E, ({e} : Set E) ×ˢ ((Subtype.val : AdmittedParameter src dst T e → I) ''
        ((fun t : AdmittedParameter src dst T e => (⟨e, t⟩ : Σ e : E, AdmittedParameter src dst T e)) ⁻¹' S)) := by
    ext ⟨e, t⟩
    constructor
    · rintro ⟨⟨f, s⟩, hs, he⟩
      cases he
      exact Set.mem_iUnion.mpr ⟨f, rfl, ⟨s, hs, rfl⟩⟩
    · intro h
      rcases Set.mem_iUnion.mp h with ⟨f, hf, s, hs, he⟩
      have hef : e = f := Set.mem_singleton_iff.mp hf
      subst f
      exact ⟨⟨e, s⟩, hs, Prod.ext rfl he⟩
  rw [heq]
  exact isOpen_iUnion (fun e => (isOpen_discrete ({e} : Set E)).prod
    ((admitted_isOpen src dst T e).isOpenMap_subtype_val _ (hS.preimage continuous_sigmaMk)))

private theorem cutRawAmbient_isOpenMap : IsOpenMap (cutRawAmbient src dst T) :=
  isOpenMap_inl.sumElim (isOpenMap_inr.comp (admittedFamily_isOpenMap src dst T))

theorem cutRawMap_isOpenMap : IsOpenMap (cutRawMap src dst T) := by
  intro S hS
  have heq : cutRawMap src dst T '' S = Subtype.val ⁻¹' (cutRawAmbient src dst T '' S) := by
    ext x
    constructor
    · rintro ⟨p, hp, he⟩; exact ⟨p, hp, congrArg Subtype.val he⟩
    · rintro ⟨p, hp, he⟩; exact ⟨p, hp, Subtype.ext he⟩
  rw [heq]
  exact (cutRawAmbient_isOpenMap src dst T _ hS).preimage continuous_subtype_val

def cutRawHomeomorph : CutRawPreimage src dst T ≃ₜ CutRawModel src dst T :=
  ((Equiv.ofBijective (cutRawMap src dst T) (cutRawMap_bijective src dst T)).toHomeomorphOfContinuousOpen
    (cutRawMap src dst T).continuous (cutRawMap_isOpenMap src dst T)).symm

@[simp] theorem cutRawHomeomorph_cutRawMap (p : CutRawModel src dst T) :
    cutRawHomeomorph src dst T (cutRawMap src dst T p) = p :=
  (cutRawHomeomorph src dst T).apply_symm_apply p

private theorem nonTree_admitted_gap (e : E) (he : e ∉ TreeEdge src dst T)
    (t : AdmittedParameter src dst T e) :
    (t.val : ℝ) < 2 / 5 ∨ 3 / 5 < (t.val : ℝ) :=
  ((edge_mem_cut src dst T e t.val).mp t.property).resolve_left he

private theorem admitted_left_clopen (e : E) (he : e ∉ TreeEdge src dst T) :
    IsClopen {t : AdmittedParameter src dst T e | (t.val : ℝ) < 1 / 2} := by
  have hc : Continuous (fun t : AdmittedParameter src dst T e => (t.val : ℝ)) :=
    continuous_subtype_val.comp continuous_subtype_val
  refine ⟨?_, isOpen_lt hc continuous_const⟩
  apply isOpen_compl_iff.mp
  have heq : {t : AdmittedParameter src dst T e | (t.val : ℝ) < 1 / 2}ᶜ =
      {t : AdmittedParameter src dst T e | 3 / 5 < (t.val : ℝ)} := by
    ext t
    rcases nonTree_admitted_gap src dst T e he t with hl | hr <;> simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] <;> constructor <;> intro h <;> linarith
  rw [heq]
  exact isOpen_lt continuous_const hc

private def hairParameter (e : E) : C(I × AdmittedParameter src dst T e, I) := by
  by_cases he : e ∈ TreeEdge src dst T
  · exact ⟨fun p => p.2.val, continuous_subtype_val.comp continuous_snd⟩
  · let f : C(I × AdmittedParameter src dst T e, I) := leafTargetBlend.comp
      ⟨fun p => (p.1, p.2.val), continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩
    let g : C(I × AdmittedParameter src dst T e, I) :=
      ⟨fun p => unitInterval.symm (leafTargetBlend (p.1, unitInterval.symm p.2.val)), by fun_prop⟩
    exact ⟨fun p => if (p.2.val : ℝ) < 1 / 2 then f p else g p,
      f.continuous.if (fun p hp => False.elim (by
        have hc := (admitted_left_clopen src dst T e he).preimage (continuous_snd : Continuous (Prod.snd : I × AdmittedParameter src dst T e → _))
        have hc' : IsClopen {p : I × AdmittedParameter src dst T e | (p.2.val : ℝ) < 1 / 2} := hc
        rw [hc'.frontier_eq] at hp
        simp at hp)) g.continuous⟩

private def hairRawValue (T : SpanningTree src dst) (s : I) : Raw V E → Realization src dst
  | .inl v => vertexMap src dst v
  | .inr (e, t) => if e ∈ TreeEdge src dst T then edgeMap src dst e t
      else if (t : ℝ) < 1 / 2 then edgeMap src dst e (leafTargetBlend (s, t))
      else edgeMap src dst e (unitInterval.symm (leafTargetBlend (s, unitInterval.symm t)))

private theorem hairParameter_apply (e : E) (s : I) (t : AdmittedParameter src dst T e) :
    hairParameter src dst T e (s, t) = if e ∈ TreeEdge src dst T then t.val
      else if (t.val : ℝ) < 1 / 2 then leafTargetBlend (s, t.val)
      else unitInterval.symm (leafTargetBlend (s, unitInterval.symm t.val)) := by
  by_cases he : e ∈ TreeEdge src dst T <;> simp [hairParameter, he]

private theorem hairRawValue_compatible (s : I) {x y : Raw V E}
    (h : FiniteMultigraphRealization.normalize src dst x = FiniteMultigraphRealization.normalize src dst y) :
    hairRawValue src dst T s x = hairRawValue src dst T s y := by
  apply endpoint_compatible src dst _ _ _ h
  · intro e
    by_cases he : e ∈ TreeEdge src dst T <;> norm_num [hairRawValue, he, leafTargetBlend, unitInterval.symm]
  · intro e
    by_cases he : e ∈ TreeEdge src dst T <;> norm_num [hairRawValue, he, leafTargetBlend, unitInterval.symm]

private theorem hairRawValue_mem (s : I) (x : CutRawPreimage src dst T) :
    hairRawValue src dst T s x.val ∈ CutTreeSet src dst T := by
  rcases x with ⟨v | ⟨e, t⟩, hx⟩
  · exact vertex_mem_cut src dst T v
  · by_cases he : e ∈ TreeEdge src dst T
    · simp only [hairRawValue, he, ↓reduceIte]
      exact (edge_mem_cut src dst T e t).mpr (Or.inl he)
    · rcases ((edge_mem_cut src dst T e t).mp hx).resolve_left he with hl | hr
      · have ht : (t : ℝ) < 1 / 2 := by linarith
        simp only [hairRawValue, he, ht, ↓reduceIte]
        apply (edge_mem_cut src dst T _ _).mpr
        apply Or.inr ∘ Or.inl
        have hle : (1 - (s : ℝ)) * (t : ℝ) ≤ t := by
          nlinarith [mul_nonneg s.property.1 t.property.1]
        exact hle.trans_lt hl
      · have ht : ¬ (t : ℝ) < 1 / 2 := by linarith
        simp only [hairRawValue, he, ht, ↓reduceIte]
        apply (edge_mem_cut src dst T _ _).mpr
        apply Or.inr ∘ Or.inr
        change (3 / 5 : ℝ) < 1 - (1 - (s : ℝ)) * (1 - (t : ℝ))
        nlinarith [mul_nonneg s.property.1 (sub_nonneg.mpr t.property.2)]

end CutRawCoordinates

section CutHairJointDeformation
variable [TopologicalSpace V] [DiscreteTopology V] [TopologicalSpace E] [DiscreteTopology E]
  [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

private def hairModelJoint : C(I × CutRawModel src dst T, Realization src dst) :=
  (sumContinuousMaps
    ⟨fun p : I × V => vertexMap src dst p.2, (vertexMap src dst).continuous.comp continuous_snd⟩
    ((show C(Σ e : E, AdmittedParameter src dst T e × I, Realization src dst) from
      ⟨fun p => edgeMap src dst p.1 (hairParameter src dst T p.1 (p.2.2, p.2.1)),
        continuous_sigma (fun e => (edgeMap src dst e).continuous.comp
          ((hairParameter src dst T e).continuous.comp (continuous_snd.prodMk continuous_fst)))⟩).comp
      ⟨fun p : I × (Σ e : E, AdmittedParameter src dst T e) =>
        (Homeomorph.sigmaProdDistrib (X := fun e : E => AdmittedParameter src dst T e) (Y := I))
          (p.2, p.1),
        Homeomorph.sigmaProdDistrib.continuous.comp (continuous_snd.prodMk continuous_fst)⟩)).comp
    ⟨(Homeomorph.prodSumDistrib : I × CutRawModel src dst T ≃ₜ
      (I × V) ⊕ (I × (Σ e : E, AdmittedParameter src dst T e))),
      Homeomorph.prodSumDistrib.continuous⟩

private def hairRawJoint : C(I × CutRawPreimage src dst T, Realization src dst) :=
  (hairModelJoint src dst T).comp ((ContinuousMap.id I).prodMap
    ⟨cutRawHomeomorph src dst T, (cutRawHomeomorph src dst T).continuous⟩)

private theorem hairRawJoint_apply (s : I) (x : CutRawPreimage src dst T) :
    hairRawJoint src dst T (s, x) = hairRawValue src dst T s x.val := by
  rcases (cutRawMap_bijective src dst T).2 x with ⟨v | ⟨e, t⟩, rfl⟩
  · change hairModelJoint src dst T (s, cutRawHomeomorph src dst T (cutRawMap src dst T (.inl v))) = vertexMap src dst v
    rw [cutRawHomeomorph_cutRawMap]
    rfl
  · change hairModelJoint src dst T (s, cutRawHomeomorph src dst T (cutRawMap src dst T (.inr ⟨e, t⟩))) =
      hairRawValue src dst T s (.inr (e, t.val))
    rw [cutRawHomeomorph_cutRawMap]
    change edgeMap src dst e (hairParameter src dst T e (s, t)) = hairRawValue src dst T s (.inr (e, t.val))
    rw [hairParameter_apply]
    simp only [hairRawValue]
    split_ifs <;> rfl
private theorem hairRawJoint_mem (p : I × CutRawPreimage src dst T) :
    hairRawJoint src dst T p ∈ CutTreeSet src dst T := by
  rw [hairRawJoint_apply]
  exact hairRawValue_mem src dst T p.1 p.2

private def hairRawIntoCut : C(I × CutRawPreimage src dst T, CutTreeSet src dst T) :=
  ⟨fun p => ⟨hairRawJoint src dst T p, hairRawJoint_mem src dst T p⟩,
    (hairRawJoint src dst T).continuous.subtype_mk _⟩

private theorem hairRawIntoCut_compatible (s : I) (x y : CutRawPreimage src dst T)
    (h : restrictedQuotient src dst (CutTreeSet src dst T) x =
      restrictedQuotient src dst (CutTreeSet src dst T) y) :
    hairRawIntoCut src dst T (s, x) = hairRawIntoCut src dst T (s, y) := by
  apply Subtype.ext
  change hairRawJoint src dst T (s, x) = hairRawJoint src dst T (s, y)
  rw [hairRawJoint_apply, hairRawJoint_apply]
  exact hairRawValue_compatible src dst T s
    ((quotientMap_eq_iff src dst x.val y.val).mp (congrArg Subtype.val h))

def cutHairJointMap : C(I × CutTreeSet src dst T, CutTreeSet src dst T) :=
  restrictedJointDescent src dst (CutTreeSet src dst T) (hairRawIntoCut src dst T)
    (hairRawIntoCut_compatible src dst T)

@[simp] theorem cutHairJointMap_mk (s : I) (x : CutRawPreimage src dst T) :
    (cutHairJointMap src dst T (s, restrictedQuotient src dst (CutTreeSet src dst T) x)).val =
      hairRawValue src dst T s x.val := by
  rw [cutHairJointMap, restrictedJointDescent_mk]
  exact hairRawJoint_apply src dst T s x

private theorem hairRawValue_zero (x : Raw V E) : hairRawValue src dst T 0 x = quotientMap src dst x := by
  rcases x with v | ⟨e, t⟩
  · rfl
  · by_cases he : e ∈ TreeEdge src dst T
    · simp only [hairRawValue, he, ↓reduceIte]
      rfl
    · simp only [hairRawValue, he, ↓reduceIte]
      split_ifs <;> simp [leafTargetBlend, unitInterval.symm, edgeMap]
@[simp] theorem cutHairJointMap_zero (x : CutTreeSet src dst T) : cutHairJointMap src dst T (0, x) = x := by
  rcases restrictedQuotient_surjective src dst (CutTreeSet src dst T) x with ⟨a, rfl⟩
  apply Subtype.ext
  rw [cutHairJointMap_mk, hairRawValue_zero]
  rfl

theorem cutHairJointMap_fixed_core (s : I) (x : CutTreeSet src dst T) (hx : x.val ∈ TreeCore src dst T) :
    cutHairJointMap src dst T (s, x) = x := by
  rcases x with ⟨x, hxU⟩
  rcases realization_cases src dst x with ⟨v, rfl⟩ | ⟨e, t, rfl⟩
  · let a : CutRawPreimage src dst T := ⟨Sum.inl v, vertex_mem_cut src dst T v⟩
    change cutHairJointMap src dst T (s, restrictedQuotient src dst (CutTreeSet src dst T) a) = _
    apply Subtype.ext
    rw [cutHairJointMap_mk]
    rfl
  · have he : e ∈ TreeEdge src dst T := (interior_mem_core src dst T e t).mp hx
    let a : CutRawPreimage src dst T := ⟨Sum.inr (e, ⟨t.val, t.property.1.le, t.property.2.le⟩), hxU⟩
    change cutHairJointMap src dst T (s, restrictedQuotient src dst (CutTreeSet src dst T) a) = _
    apply Subtype.ext
    rw [cutHairJointMap_mk]
    simp [a, hairRawValue, he, interiorMap, ContinuousMap.comp_apply]

theorem cutHairJointMap_one_core (x : CutTreeSet src dst T) :
    (cutHairJointMap src dst T (1, x)).val ∈ TreeCore src dst T := by
  rcases restrictedQuotient_surjective src dst (CutTreeSet src dst T) x with ⟨a, rfl⟩
  rw [cutHairJointMap_mk]
  rcases a with ⟨v | ⟨e, t⟩, hx⟩
  · exact vertex_mem_core src dst T v
  · by_cases he : e ∈ TreeEdge src dst T
    · have hrange : edgeMap src dst e t ∈ TreeCore src dst T := by
        rw [← treeIntoAmbient_edge src dst T ⟨e, he⟩ t]
        exact treeIntoAmbient_mem_core src dst T _
      simpa [hairRawValue, he] using hrange
    · simp only [hairRawValue, he, ↓reduceIte]
      split_ifs <;> simp [leafTargetBlend]

def cutHairEndpoint : C(CutTreeSet src dst T, CutTreeSet src dst T) :=
  (cutHairJointMap src dst T).comp ⟨fun x => (1, x), continuous_const.prodMk continuous_id⟩

def cutHairHomotopy : (ContinuousMap.id (CutTreeSet src dst T)).HomotopyRel
    (cutHairEndpoint src dst T) {x | x.val ∈ TreeCore src dst T} where
  toContinuousMap := cutHairJointMap src dst T
  map_zero_left := cutHairJointMap_zero src dst T
  map_one_left := fun _ => rfl
  prop' := cutHairJointMap_fixed_core src dst T

def cutHairToCore : C(CutTreeSet src dst T, TreeCore src dst T) :=
  ⟨fun x => ⟨(cutHairEndpoint src dst T x).val, cutHairJointMap_one_core src dst T x⟩,
    (continuous_subtype_val.comp (cutHairEndpoint src dst T).continuous).subtype_mk _⟩

def cutTreeRetraction : C(CutTreeSet src dst T, TreeRealization src dst T) :=
  (show C(TreeCore src dst T, TreeRealization src dst T) from
    ⟨(treeCoreHomeomorph src dst T).symm, (treeCoreHomeomorph src dst T).symm.continuous⟩).comp
      (cutHairToCore src dst T)

@[simp] theorem cutTreeRetraction_treeIntoCut (x : TreeRealization src dst T) :
    cutTreeRetraction src dst T (treeIntoCut src dst T x) = x := by
  have hEnd : cutHairToCore src dst T (treeIntoCut src dst T x) = treeCoreHomeomorph src dst T x := by
    apply Subtype.ext
    change (cutHairEndpoint src dst T (treeIntoCut src dst T x)).val = treeIntoAmbient src dst T x
    exact congrArg Subtype.val (cutHairJointMap_fixed_core src dst T 1
      (treeIntoCut src dst T x) (treeIntoAmbient_mem_core src dst T x))
  change (treeCoreHomeomorph src dst T).symm (cutHairToCore src dst T (treeIntoCut src dst T x)) = x
  rw [hEnd, Homeomorph.symm_apply_apply]
@[simp] theorem treeIntoCut_cutTreeRetraction (x : CutTreeSet src dst T) :
    treeIntoCut src dst T (cutTreeRetraction src dst T x) = cutHairEndpoint src dst T x := by
  apply Subtype.ext
  change (treeCoreHomeomorph src dst T ((treeCoreHomeomorph src dst T).symm (cutHairToCore src dst T x))).val = (cutHairToCore src dst T x).val
  exact congrArg Subtype.val ((treeCoreHomeomorph src dst T).apply_symm_apply (cutHairToCore src dst T x))

def cutTreeContraction (r : V) :
    (ContinuousMap.id (CutTreeSet src dst T)).HomotopyRel
      (ContinuousMap.const _ (treeIntoCut src dst T (treeRoot src dst T r)))
      {treeIntoCut src dst T (treeRoot src dst T r)} := by
  let R := cutTreeRetraction src dst T
  let J := treeIntoCut src dst T
  let H := treeContraction src dst T r
  let F : (ContinuousMap.id (CutTreeSet src dst T)).HomotopyRel
      (cutHairEndpoint src dst T) {J (treeRoot src dst T r)} := {
    toHomotopy := (cutHairHomotopy src dst T).toHomotopy
    prop' := fun s x hx => by
      have hx' : x = J (treeRoot src dst T r) := Set.mem_singleton_iff.mp hx
      subst x
      exact cutHairJointMap_fixed_core src dst T s _ (treeIntoAmbient_mem_core src dst T _) }
  let K : (cutHairEndpoint src dst T).HomotopyRel (ContinuousMap.const _ (J (treeRoot src dst T r)))
      {J (treeRoot src dst T r)} := {
    toFun := fun p => J (H (p.1, R p.2))
    continuous_toFun := J.continuous.comp (H.continuous.comp
      (continuous_fst.prodMk (R.continuous.comp continuous_snd)))
    map_zero_left := fun x => by simp [R, J]
    map_one_left := fun x => by simp [H]
    prop' := fun s x hx => by
      have hx' : x = J (treeRoot src dst T r) := Set.mem_singleton_iff.mp hx
      subst x
      change J (H (s, R (J (treeRoot src dst T r)))) = cutHairEndpoint src dst T (J (treeRoot src dst T r))
      simp only [R, J, cutTreeRetraction_treeIntoCut, H, treeContraction_root]
      exact (cutHairJointMap_fixed_core src dst T 1
        (treeIntoCut src dst T (treeRoot src dst T r))
        (treeIntoAmbient_mem_core src dst T (treeRoot src dst T r))).symm }
  exact F.trans K

theorem cutTree_contractible (r : V) : ContractibleSpace (CutTreeSet src dst T) :=
  (contractible_iff_id_nullhomotopic _).mpr
    ⟨treeIntoCut src dst T (treeRoot src dst T r), ⟨(cutTreeContraction src dst T r).toHomotopy⟩⟩

end CutHairJointDeformation

section ExactCoverComponents
variable [TopologicalSpace V] [DiscreteTopology V] [TopologicalSpace E] [DiscreteTopology E]
  [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

private def leftArmAnchor : LeftArmParameter := ⟨13 / 40, by norm_num, by norm_num⟩
private def rightArmAnchor : RightArmParameter := ⟨27 / 40, by norm_num, by norm_num⟩
private def leftArmCoordinate : C(ArmParameter, LeftArmParameter) :=
  sumContinuousMaps (ContinuousMap.id _) (ContinuousMap.const _ leftArmAnchor)
private def rightArmCoordinate : C(ArmParameter, RightArmParameter) :=
  sumContinuousMaps (ContinuousMap.const _ rightArmAnchor) (ContinuousMap.id _)

def IntersectionFiber (i : NonTreeEdge src dst T × ArmSide) :
    Set ↥(CutTreeSet src dst T ∩ MiddleSet src dst T) := {x | intersectionLabel src dst T x = i}

private theorem intersection_left_anchor_mem (e : NonTreeEdge src dst T) (t : LeftArmParameter) :
    (intersectionHomeomorph src dst T).symm (e, Sum.inl t) ∈ IntersectionFiber src dst T (e, .left) := by
  simp [IntersectionFiber, intersectionLabel, armSideMap]

private theorem intersection_right_anchor_mem (e : NonTreeEdge src dst T) (t : RightArmParameter) :
    (intersectionHomeomorph src dst T).symm (e, Sum.inr t) ∈ IntersectionFiber src dst T (e, .right) := by
  simp [IntersectionFiber, intersectionLabel, armSideMap]

def intersectionLeftFiberHomeomorph (e : NonTreeEdge src dst T) :
    IntersectionFiber src dst T (e, .left) ≃ₜ LeftArmParameter where
  toFun x := leftArmCoordinate (intersectionHomeomorph src dst T x.val).2
  invFun t := ⟨(intersectionHomeomorph src dst T).symm (e, Sum.inl t),
    intersection_left_anchor_mem src dst T e t⟩
  left_inv x := by
    apply Subtype.ext
    apply (intersectionHomeomorph src dst T).injective
    have hx := x.property
    change ((intersectionHomeomorph src dst T x.val).1,
      armSideMap (intersectionHomeomorph src dst T x.val).2) = (e, ArmSide.left) at hx
    rw [Homeomorph.apply_symm_apply]
    rcases h : intersectionHomeomorph src dst T x.val with ⟨f, t | t⟩
    · have hef : f = e := by simpa [h] using congrArg Prod.fst hx
      simp [h, leftArmCoordinate, sumContinuousMaps, hef]
    · have hn := congrArg Prod.snd hx
      simp [h, armSideMap] at hn
  right_inv t := by simp [leftArmCoordinate, sumContinuousMaps]
  continuous_toFun := leftArmCoordinate.continuous.comp
    (((intersectionHomeomorph src dst T).continuous.comp continuous_subtype_val).snd)
  continuous_invFun := ((intersectionHomeomorph src dst T).symm.continuous.comp
    (continuous_const.prodMk continuous_inl)).subtype_mk _

def intersectionRightFiberHomeomorph (e : NonTreeEdge src dst T) :
    IntersectionFiber src dst T (e, .right) ≃ₜ RightArmParameter where
  toFun x := rightArmCoordinate (intersectionHomeomorph src dst T x.val).2
  invFun t := ⟨(intersectionHomeomorph src dst T).symm (e, Sum.inr t),
    intersection_right_anchor_mem src dst T e t⟩
  left_inv x := by
    apply Subtype.ext
    apply (intersectionHomeomorph src dst T).injective
    have hx := x.property
    change ((intersectionHomeomorph src dst T x.val).1,
      armSideMap (intersectionHomeomorph src dst T x.val).2) = (e, ArmSide.right) at hx
    rw [Homeomorph.apply_symm_apply]
    rcases h : intersectionHomeomorph src dst T x.val with ⟨f, t | t⟩
    · have hn := congrArg Prod.snd hx
      simp [h, armSideMap] at hn
    · have hef : f = e := by simpa [h] using congrArg Prod.fst hx
      simp [h, rightArmCoordinate, sumContinuousMaps, hef]
  right_inv t := by simp [rightArmCoordinate, sumContinuousMaps]
  continuous_toFun := rightArmCoordinate.continuous.comp
    (((intersectionHomeomorph src dst T).continuous.comp continuous_subtype_val).snd)
  continuous_invFun := ((intersectionHomeomorph src dst T).symm.continuous.comp
    (continuous_const.prodMk continuous_inr)).subtype_mk _

theorem intersectionFiber_contractible (i : NonTreeEdge src dst T × ArmSide) :
    ContractibleSpace (IntersectionFiber src dst T i) := by
  rcases i with ⟨e, side⟩
  cases side
  · let : ContractibleSpace LeftArmParameter := interval_contractible leftArmAnchor
    exact (intersectionLeftFiberHomeomorph src dst T e).contractibleSpace
  · let : ContractibleSpace RightArmParameter := interval_contractible rightArmAnchor
    exact (intersectionRightFiberHomeomorph src dst T e).contractibleSpace

theorem intersection_joined_iff (x y : ↥(CutTreeSet src dst T ∩ MiddleSet src dst T)) :
    Joined x y ↔ intersectionLabel src dst T x = intersectionLabel src dst T y := by
  constructor
  · rintro ⟨p⟩; exact intersection_path_label src dst T p
  · intro h
    let i := intersectionLabel src dst T x
    let x' : IntersectionFiber src dst T i := ⟨x, rfl⟩
    let y' : IntersectionFiber src dst T i := ⟨y, h.symm⟩
    let : ContractibleSpace (IntersectionFiber src dst T i) := intersectionFiber_contractible src dst T i
    exact (PathConnectedSpace.joined x' y').map continuous_subtype_val

theorem middle_connectedComponent_iff (x y : MiddleSet src dst T) :
    x ∈ connectedComponent y ↔ middleLabel src dst T x = middleLabel src dst T y := by
  constructor
  · intro hx
    exact isPreconnected_connectedComponent.constant (middleLabel src dst T).continuous.continuousOn
      hx mem_connectedComponent
  · intro h
    exact pathComponent_subset_component y ((middle_joined_iff src dst T y x).mpr h.symm)

theorem intersection_connectedComponent_iff (x y : ↥(CutTreeSet src dst T ∩ MiddleSet src dst T)) :
    x ∈ connectedComponent y ↔ intersectionLabel src dst T x = intersectionLabel src dst T y := by
  constructor
  · intro hx
    exact isPreconnected_connectedComponent.constant (intersectionLabel src dst T).continuous.continuousOn
      hx mem_connectedComponent
  · intro h
    exact pathComponent_subset_component y ((intersection_joined_iff src dst T y x).mpr h.symm)

theorem middle_connectedComponent_eq (x : MiddleSet src dst T) :
    connectedComponent x = MiddleFiber src dst T (middleLabel src dst T x) := by
  ext y
  exact middle_connectedComponent_iff src dst T y x

theorem intersection_connectedComponent_eq (x : ↥(CutTreeSet src dst T ∩ MiddleSet src dst T)) :
    connectedComponent x = IntersectionFiber src dst T (intersectionLabel src dst T x) := by
  ext y
  exact intersection_connectedComponent_iff src dst T y x

def middleComponentEquiv : ConnectedComponents (MiddleSet src dst T) ≃ NonTreeEdge src dst T where
  toFun := Quotient.lift (middleLabel src dst T) (fun x y h =>
    (middle_connectedComponent_iff src dst T x y).mp (connectedComponent_eq_iff_mem.mp h))
  invFun e := ConnectedComponents.mk ((middleHomeomorph src dst T).symm
    (e, ⟨1 / 2, by norm_num, by norm_num⟩))
  left_inv z := by
    induction z using Quotient.inductionOn with
    | _ x =>
      apply ConnectedComponents.coe_eq_coe'.mpr
      apply (middle_connectedComponent_iff src dst T _ x).mpr
      simp [middleLabel]
  right_inv e := by change middleLabel src dst T ((middleHomeomorph src dst T).symm (e, _)) = e; simp [middleLabel]

private def intersectionComponentAnchor (i : NonTreeEdge src dst T × ArmSide) :
    ↥(CutTreeSet src dst T ∩ MiddleSet src dst T) :=
  (intersectionHomeomorph src dst T).symm (i.1,
    match i.2 with | .left => Sum.inl leftArmAnchor | .right => Sum.inr rightArmAnchor)

private theorem intersectionComponentAnchor_label (i : NonTreeEdge src dst T × ArmSide) :
    intersectionLabel src dst T (intersectionComponentAnchor src dst T i) = i := by
  rcases i with ⟨e, side⟩
  cases side <;> simp [intersectionLabel, intersectionComponentAnchor, armSideMap]

def intersectionComponentEquiv : ConnectedComponents ↥(CutTreeSet src dst T ∩ MiddleSet src dst T) ≃
    NonTreeEdge src dst T × ArmSide where
  toFun := Quotient.lift (intersectionLabel src dst T) (fun x y h =>
    (intersection_connectedComponent_iff src dst T x y).mp (connectedComponent_eq_iff_mem.mp h))
  invFun i := ConnectedComponents.mk (intersectionComponentAnchor src dst T i)
  left_inv z := by
    induction z using Quotient.inductionOn with
    | _ x =>
      apply ConnectedComponents.coe_eq_coe'.mpr
      apply (intersection_connectedComponent_iff src dst T _ x).mpr
      exact intersectionComponentAnchor_label src dst T _
  right_inv i := intersectionComponentAnchor_label src dst T i

instance middleComponentsFintype : Fintype (ConnectedComponents (MiddleSet src dst T)) :=
  Fintype.ofEquiv (NonTreeEdge src dst T) (middleComponentEquiv src dst T).symm
instance intersectionComponentsFintype : Fintype (ConnectedComponents ↥(CutTreeSet src dst T ∩ MiddleSet src dst T)) :=
  Fintype.ofEquiv (NonTreeEdge src dst T × ArmSide) (intersectionComponentEquiv src dst T).symm

theorem middle_component_card : Fintype.card (ConnectedComponents (MiddleSet src dst T)) = cycleRank (V := V) (E := E) := by
  rw [Fintype.card_congr (middleComponentEquiv src dst T), nonTree_card]

theorem intersection_component_card : Fintype.card (ConnectedComponents ↥(CutTreeSet src dst T ∩ MiddleSet src dst T)) =
    2 * cycleRank (V := V) (E := E) := by
  rw [Fintype.card_congr (intersectionComponentEquiv src dst T), Fintype.card_prod, nonTree_card]
  have h : Fintype.card ArmSide = 2 := by decide
  rw [h, mul_comm]

end ExactCoverComponents

section ActualTreeAccessPaths
variable [TopologicalSpace V] [DiscreteTopology V] [TopologicalSpace E] [DiscreteTopology E]
  [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

private theorem tree_edge_mem_core (e : TreeEdge src dst T) (t : I) :
    edgeMap src dst e.val t ∈ TreeCore src dst T := by
  rw [← treeIntoAmbient_edge src dst T e t]
  exact treeIntoAmbient_mem_core src dst T _

theorem selectedAdjPath_mem_core {v w : V} (h : T.tree.Adj v w) (t : I) :
    selectedAdjPath src dst T h t ∈ TreeCore src dst T := by
  classical
  unfold selectedAdjPath
  dsimp only
  split_ifs with hd
  · exact tree_edge_mem_core src dst T ⟨_, selectedEdge_mem src dst T _⟩ t
  · exact tree_edge_mem_core src dst T ⟨_, selectedEdge_mem src dst T _⟩ (unitInterval.symm t)

theorem selectedWalkPath_mem_core {v w : V} (p : T.tree.Walk v w) :
    ∀ t : I, selectedWalkPath src dst T p t ∈ TreeCore src dst T := by
  induction p with
  | nil => intro t; exact vertex_mem_core src dst T _
  | cons h p ih =>
    intro t
    change ((selectedAdjPath src dst T h).trans (selectedWalkPath src dst T p)) t ∈ _
    rw [Path.trans_apply]
    split_ifs
    · exact selectedAdjPath_mem_core src dst T h _
    · exact ih _

theorem treePath_mem_core (r v : V) (t : I) : treePath src dst T r v t ∈ TreeCore src dst T := by
  classical
  unfold treePath
  split_ifs
  · exact vertex_mem_core src dst T r
  · exact selectedWalkPath_mem_core src dst T _ t

def treeAccessInCut (r v : V) :
    Path (treeIntoCut src dst T (treeRoot src dst T r))
      (treeIntoCut src dst T (treeRoot src dst T v)) where
  toFun t := ⟨treePath src dst T r v t,
    treeCore_subset_cut src dst T (treePath_mem_core src dst T r v t)⟩
  continuous_toFun := (treePath src dst T r v).continuous.subtype_mk _
  source' := Subtype.ext (treePath src dst T r v).source
  target' := Subtype.ext (treePath src dst T r v).target

@[simp] theorem treeAccessInCut_val (r v : V) (t : I) :
    (treeAccessInCut src dst T r v t).val = treePath src dst T r v t := rfl

end ActualTreeAccessPaths

private theorem interval_blend_closed_mem (s x y : I) :
    (1 - (s : ℝ)) * (x : ℝ) + (s : ℝ) * (y : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr s.property.2) x.property.1)
      (mul_nonneg s.property.1 y.property.1)
  · have hx := mul_le_mul_of_nonneg_left x.property.2 (sub_nonneg.mpr s.property.2)
    have hy := mul_le_mul_of_nonneg_left y.property.2 s.property.1
    nlinarith

private def intervalPath (a b : I) : Path a b where
  toFun t := ⟨(1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ), interval_blend_closed_mem t a b⟩
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  source' := by apply Subtype.ext; simp
  target' := by apply Subtype.ext; simp

private def intervalPathsHomotopy {a b : I} (p q : Path a b) : p.Homotopy q where
  toFun z := ⟨(1 - (z.1 : ℝ)) * (p z.2 : ℝ) + (z.1 : ℝ) * (q z.2 : ℝ),
    interval_blend_closed_mem z.1 (p z.2) (q z.2)⟩
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  map_zero_left t := by apply Subtype.ext; simp
  map_one_left t := by apply Subtype.ext; simp
  prop' s t ht := by
    rcases ht with ht | ht
    · subst t; apply Subtype.ext; simp; ring
    · have ht' : t = 1 := Set.mem_singleton_iff.mp ht
      subst t; apply Subtype.ext; simp; ring

/-! Literal U--W--U edge accesses and endpoint-fixed generator comparison. -/
section GateAccessComparison
variable [TopologicalSpace V] [DiscreteTopology V] [TopologicalSpace E] [DiscreteTopology E]
  [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

private def leftGateParameter : I := ⟨1 / 3, by norm_num, by norm_num⟩
private def rightGateParameter : I := ⟨2 / 3, by norm_num, by norm_num⟩

def leftGate (e : NonTreeEdge src dst T) : Realization src dst := edgeMap src dst e.val leftGateParameter
def rightGate (e : NonTreeEdge src dst T) : Realization src dst := edgeMap src dst e.val rightGateParameter

theorem leftGate_mem_intersection (e : NonTreeEdge src dst T) :
    leftGate src dst T e ∈ CutTreeSet src dst T ∩ MiddleSet src dst T := by
  constructor
  · exact (edge_mem_cut src dst T _ _).mpr (Or.inr (Or.inl (by norm_num [leftGateParameter])))
  · exact (edge_mem_middle src dst T _ _).mpr ⟨e.property, by norm_num [leftGateParameter], by norm_num [leftGateParameter]⟩

theorem rightGate_mem_intersection (e : NonTreeEdge src dst T) :
    rightGate src dst T e ∈ CutTreeSet src dst T ∩ MiddleSet src dst T := by
  constructor
  · exact (edge_mem_cut src dst T _ _).mpr (Or.inr (Or.inr (by norm_num [rightGateParameter])))
  · exact (edge_mem_middle src dst T _ _).mpr ⟨e.property, by norm_num [rightGateParameter], by norm_num [rightGateParameter]⟩

private theorem leftTail_mem_cut (e : NonTreeEdge src dst T) (t : I) :
    edgeMap src dst e.val (intervalPath 0 leftGateParameter t) ∈ CutTreeSet src dst T := by
  apply (edge_mem_cut src dst T _ _).mpr
  apply Or.inr ∘ Or.inl
  change (1 - (t : ℝ)) * 0 + (t : ℝ) * (1 / 3 : ℝ) < 2 / 5
  nlinarith [t.property.2]

private theorem rightTail_mem_cut (e : NonTreeEdge src dst T) (t : I) :
    edgeMap src dst e.val (intervalPath 1 rightGateParameter t) ∈ CutTreeSet src dst T := by
  apply (edge_mem_cut src dst T _ _).mpr
  apply Or.inr ∘ Or.inr
  change (3 / 5 : ℝ) < (1 - (t : ℝ)) * 1 + (t : ℝ) * (2 / 3 : ℝ)
  nlinarith [t.property.2]

private theorem middlePass_mem (e : NonTreeEdge src dst T) (t : I) :
    edgeMap src dst e.val (intervalPath leftGateParameter rightGateParameter t) ∈ MiddleSet src dst T := by
  apply (edge_mem_middle src dst T _ _).mpr
  refine ⟨e.property, ?_, ?_⟩
  · change (1 / 4 : ℝ) < (1 - (t : ℝ)) * (1 / 3) + (t : ℝ) * (2 / 3)
    nlinarith [t.property.1, t.property.2]
  · change (1 - (t : ℝ)) * (1 / 3) + (t : ℝ) * (2 / 3) < (3 / 4 : ℝ)
    nlinarith [t.property.1, t.property.2]
def leftTailInCut (e : NonTreeEdge src dst T) :
    Path (treeIntoCut src dst T (treeRoot src dst T (src e.val)))
      (⟨leftGate src dst T e, (leftGate_mem_intersection src dst T e).1⟩ : CutTreeSet src dst T) where
  toFun t := ⟨edgeMap src dst e.val (intervalPath 0 leftGateParameter t), leftTail_mem_cut src dst T e t⟩
  continuous_toFun := ((edgeMap src dst e.val).continuous.comp (intervalPath 0 leftGateParameter).continuous).subtype_mk _
  source' := by apply Subtype.ext; simp
  target' := by apply Subtype.ext; simp [leftGate]

def rightTailInCut (e : NonTreeEdge src dst T) :
    Path (treeIntoCut src dst T (treeRoot src dst T (dst e.val)))
      (⟨rightGate src dst T e, (rightGate_mem_intersection src dst T e).1⟩ : CutTreeSet src dst T) where
  toFun t := ⟨edgeMap src dst e.val (intervalPath 1 rightGateParameter t), rightTail_mem_cut src dst T e t⟩
  continuous_toFun := ((edgeMap src dst e.val).continuous.comp (intervalPath 1 rightGateParameter).continuous).subtype_mk _
  source' := by apply Subtype.ext; simp
  target' := by apply Subtype.ext; simp [rightGate]

def middlePassInMiddle (e : NonTreeEdge src dst T) :
    Path (⟨leftGate src dst T e, (leftGate_mem_intersection src dst T e).2⟩ : MiddleSet src dst T)
      (⟨rightGate src dst T e, (rightGate_mem_intersection src dst T e).2⟩ : MiddleSet src dst T) where
  toFun t := ⟨edgeMap src dst e.val (intervalPath leftGateParameter rightGateParameter t), middlePass_mem src dst T e t⟩
  continuous_toFun := ((edgeMap src dst e.val).continuous.comp
    (intervalPath leftGateParameter rightGateParameter).continuous).subtype_mk _
  source' := by apply Subtype.ext; simp [leftGate]
  target' := by apply Subtype.ext; simp [rightGate]

def leftGateAccess (r : V) (e : NonTreeEdge src dst T) :=
  (treeAccessInCut src dst T r (src e.val)).trans (leftTailInCut src dst T e)
def rightGateAccess (r : V) (e : NonTreeEdge src dst T) :=
  (treeAccessInCut src dst T r (dst e.val)).trans (rightTailInCut src dst T e)

def coverGeneratorLoop (r : V) (e : NonTreeEdge src dst T) :
    Path (vertexMap src dst r) (vertexMap src dst r) :=
  ((leftGateAccess src dst T r e).map continuous_subtype_val).trans
    (((middlePassInMiddle src dst T e).map continuous_subtype_val).trans
      ((rightGateAccess src dst T r e).map continuous_subtype_val).symm)

theorem edge_gate_homotopic (e : NonTreeEdge src dst T) :
    (((leftTailInCut src dst T e).map continuous_subtype_val).trans
      (((middlePassInMiddle src dst T e).map continuous_subtype_val).trans
        ((rightTailInCut src dst T e).map continuous_subtype_val).symm)).Homotopic (edgePath src dst e.val) := by
  let B := (intervalPath 0 leftGateParameter).trans
    ((intervalPath leftGateParameter rightGateParameter).trans (intervalPath 1 rightGateParameter).symm)
  have H : B.Homotopic (intervalPath 0 1) := ⟨intervalPathsHomotopy B (intervalPath 0 1)⟩
  have H' := (H.map (edgeMap src dst e.val)).pathCast
    (edgeMap_zero src dst e.val).symm (edgeMap_one src dst e.val).symm
  have hB : ((B.map (edgeMap src dst e.val).continuous).cast
      (edgeMap_zero src dst e.val).symm (edgeMap_one src dst e.val).symm) =
      ((leftTailInCut src dst T e).map continuous_subtype_val).trans
        (((middlePassInMiddle src dst T e).map continuous_subtype_val).trans
          ((rightTailInCut src dst T e).map continuous_subtype_val).symm) := by
    simp only [B, Path.map_trans, Path.map_symm]
    rfl
  have hI : (((intervalPath 0 1).map (edgeMap src dst e.val).continuous).cast
      (edgeMap_zero src dst e.val).symm (edgeMap_one src dst e.val).symm) = edgePath src dst e.val := by
    ext t
    change edgeMap src dst e.val (intervalPath 0 1 t) = edgeMap src dst e.val t
    congr 1
    apply Subtype.ext
    simp [intervalPath]
  rw [hB, hI] at H'
  exact H'
theorem coverGeneratorLoop_homotopic (r : V) (e : NonTreeEdge src dst T) :
    (coverGeneratorLoop src dst T r e).Homotopic (generatorLoop src dst T r e) := by
  let a := treePath src dst T r (src e.val)
  let b := (leftTailInCut src dst T e).map continuous_subtype_val
  let c := (middlePassInMiddle src dst T e).map continuous_subtype_val
  let d := ((rightTailInCut src dst T e).map continuous_subtype_val).symm
  let z := (treePath src dst T r (dst e.val)).symm
  have hL : (leftGateAccess src dst T r e).map continuous_subtype_val = a.trans b := by
    rw [leftGateAccess, Path.map_trans]
    rfl
  have hR : ((rightGateAccess src dst T r e).map continuous_subtype_val).symm = d.trans z := by
    rw [rightGateAccess, Path.map_trans, Path.trans_symm]
    rfl
  change Path.Homotopic (((leftGateAccess src dst T r e).map continuous_subtype_val).trans
    (c.trans ((rightGateAccess src dst T r e).map continuous_subtype_val).symm)) (generatorLoop src dst T r e)
  rw [hL, hR]
  exact (Path.Homotopic.trans_assoc a b (c.trans (d.trans z))).trans
    (((Path.Homotopic.refl a).hcomp ((Path.Homotopic.refl b).hcomp
      (Path.Homotopic.trans_assoc c d z).symm)).trans
    (((Path.Homotopic.refl a).hcomp (Path.Homotopic.trans_assoc b (c.trans d) z).symm).trans
      ((Path.Homotopic.refl a).hcomp ((edge_gate_homotopic src dst T e).hcomp (Path.Homotopic.refl z)))))

theorem middle_groupoid_label {x y : MiddleSet src dst T} (p : Path.Homotopic.Quotient x y) :
    middleLabel src dst T x = middleLabel src dst T y := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p => exact middle_path_label src dst T p

theorem intersection_groupoid_label {x y : ↥(CutTreeSet src dst T ∩ MiddleSet src dst T)}
    (p : Path.Homotopic.Quotient x y) : intersectionLabel src dst T x = intersectionLabel src dst T y := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p => exact intersection_path_label src dst T p

end GateAccessComparison
end KnotHolonomy.Topology.FiniteMultigraphTreeCover