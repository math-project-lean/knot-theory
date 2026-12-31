import KnotHolonomy.ProofExecution20261021.Task0304ActualRelativeMayerVietoris
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-!
# Finite generation by the actual local relative H2 images

SOURCE_ONLY: complete proof draft, not registered, elaborated, kernel checked,
or adopted. The only vanishing hypothesis concerns actual relative H1 on
actual open subsets. Every H2 object and map is the original singular-pair
object with integerCoefficient.u. No H2 generation or functional is assumed.

The finite cover is a nonempty list. This permits the empty ambient space
(e.g. the one-member cover [empty]); the empty-index cover case is not claimed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicTopology
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair
open KnotHolonomy.ProofExecution20261021.Task0304ActualSmallPairBridge
open KnotHolonomy.ProofExecution20261021.Task0304ActualRelativeMayerVietoris

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualFiniteRelativeH2Generation

variable (X : Type u) [TopologicalSpace X]

private def actualHomeoIso {S T : Type u} [TopologicalSpace S] [TopologicalSpace T]
    (e : S ≃ₜ T) : TopCat.of S ≅ TopCat.of T :=
  TopCat.isoOfHomeo (X := TopCat.of S) (Y := TopCat.of T) e

private abbrev RH (A B : Set X) (n : ℕ) : ModuleCat.{u} ℤ :=
  (actualSubsetSourcePair X B A).homology integerCoefficient.{u} n

private abbrev GH (A : Set X) : ModuleCat.{u} ℤ :=
  (actualSingularPair X A).homology integerCoefficient.{u} 2

private def localMap (A B C : Set X) (h : B ⊆ C) : RH X A B 2 ⟶ RH X A C 2 :=
  SSetPair.homologyMap (actualRelativeSubsetMap X B C A h) integerCoefficient.{u} 2

private def globalMap (A B : Set X) : RH X A B 2 ⟶ GH X A :=
  SSetPair.homologyMap (actualSubsetPairMap X B A) integerCoefficient.{u} 2

private theorem pair_hom_ext_right {P Q : SSetPair.{u}} (f g : P ⟶ Q)
    (h : f.right = g.right) : f = g := by
  apply MorphismProperty.Arrow.Hom.ext
  · apply (cancel_mono Q.hom).1
    have hf : f.left ≫ Q.hom = P.hom ≫ f.right := by simpa only [Functor.id_map] using f.w
    have hg : g.left ≫ Q.hom = P.hom ≫ g.right := by simpa only [Functor.id_map] using g.w
    rw [hf, hg, h]
  · exact h

private def nestedRightHomeomorph (W B : Set X) (h : B ⊆ W) :
    ↥((fun w : ↥W => (w : X)) ⁻¹' B) ≃ₜ ↥B where
  toFun b := ⟨b.val.val, b.property⟩
  invFun b := ⟨⟨b.val, h b.property⟩, b.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def nestedLeftHomeomorph (W B A : Set X) (h : B ⊆ W) :
    ↥(actualIntersectionInU ↥W
      ((fun w : ↥W => (w : X)) ⁻¹' B)
      ((fun w : ↥W => (w : X)) ⁻¹' A)) ≃ₜ
      ↥(actualIntersectionInU X B A) where
  toFun a := ⟨⟨a.val.val.val, a.val.property⟩, a.property⟩
  invFun a := ⟨⟨⟨a.val.val, h a.val.property⟩, a.val.property⟩, a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Flattening changes only nested membership proofs, not physical points. -/
private def nestedPairIso (W B A : Set X) (h : B ⊆ W) :
    actualSubsetSourcePair ↥W
      ((fun w : ↥W => (w : X)) ⁻¹' B)
      ((fun w : ↥W => (w : X)) ⁻¹' A) ≅ actualSubsetSourcePair X B A := by
  let l := TopCat.toSSet.mapIso (actualHomeoIso (nestedLeftHomeomorph X W B A h))
  let r := TopCat.toSSet.mapIso (actualHomeoIso (nestedRightHomeomorph X W B h))
  refine MorphismProperty.Arrow.isoMk l r ?_
  change TopCat.toSSet.map _ ≫ TopCat.toSSet.map _ =
    TopCat.toSSet.map _ ≫ TopCat.toSSet.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1

private theorem nestedPairIso_triangle (W B A : Set X) (h : B ⊆ W) :
    (nestedPairIso X W B A h).hom ≫ actualRelativeSubsetMap X B W A h =
      actualSubsetPairMap ↥W
        ((fun w : ↥W => (w : X)) ⁻¹' B)
        ((fun w : ↥W => (w : X)) ⁻¹' A) := by
  apply pair_hom_ext_right
  change TopCat.toSSet.map _ ≫ TopCat.toSSet.map _ = TopCat.toSSet.map _
  rw [← Functor.map_comp]
  congr 1

private theorem subset_to_global (A B C : Set X) (h : B ⊆ C) :
    actualRelativeSubsetMap X B C A h ≫ actualSubsetPairMap X C A =
      actualSubsetPairMap X B A := by
  apply pair_hom_ext_right
  change TopCat.toSSet.map _ ≫ TopCat.toSSet.map _ = TopCat.toSSet.map _
  rw [← Functor.map_comp]
  congr 1

private theorem local_global_comp (A B C : Set X) (h : B ⊆ C) :
    localMap X A B C h ≫ globalMap X A C = globalMap X A B := by
  rw [localMap, globalMap, globalMap, ← SSetPair.homologyMap_comp,
    subset_to_global]

private def univRightHomeomorph : ↥(Set.univ : Set X) ≃ₜ X where
  toFun x := x.val
  invFun x := ⟨x, Set.mem_univ x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

private def univLeftHomeomorph (A : Set X) :
    ↥(actualIntersectionInU X Set.univ A) ≃ₜ ↥A where
  toFun a := ⟨a.val.val, a.property⟩
  invFun a := ⟨⟨a.val, Set.mem_univ a.val⟩, a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def univPairIso (A : Set X) :
    actualSubsetSourcePair X Set.univ A ≅ actualSingularPair X A := by
  let l := TopCat.toSSet.mapIso (actualHomeoIso (univLeftHomeomorph X A))
  let r := TopCat.toSSet.mapIso (actualHomeoIso (univRightHomeomorph X))
  refine MorphismProperty.Arrow.isoMk l r ?_
  change TopCat.toSSet.map _ ≫ TopCat.toSSet.map _ =
    TopCat.toSSet.map _ ≫ TopCat.toSSet.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1

private theorem univPairIso_hom (A : Set X) :
    (univPairIso X A).hom = actualSubsetPairMap X Set.univ A := by
  apply pair_hom_ext_right
  rfl

private theorem globalMap_univ_isIso (A : Set X) : IsIso (globalMap X A Set.univ) := by
  change IsIso (SSetPair.homologyMap (actualSubsetPairMap X Set.univ A)
    integerCoefficient.{u} 2)
  rw [← univPairIso_hom]
  infer_instance

/-- The actual MV boundary lands in a zero object, hence its actual sum map
is surjective. The signed first map is neither changed nor assumed exact. -/
private theorem actualMVSecond_surjective (Y : Type u) [TopologicalSpace Y]
    (U V A : Set Y) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = Set.univ)
    (hZero : IsZero ((actualSubsetSourcePair Y (U ∩ V) A).homology
      integerCoefficient.{u} 1)) :
    Function.Surjective (actualRelativeMVSecond Y U V A 2).hom := by
  have hδ : actualRelativeMVBoundary Y U V A hU hV hcover = 0 :=
    hZero.eq_of_tgt _ _
  have hExact := (actual_relative_mayer_vietoris_h2_exact Y U V A hU hV hcover).2.2.2
  intro z
  have hz : z ∈ LinearMap.ker
      (actualRelativeMVBoundary Y U V A hU hV hcover).hom := by
    rw [hδ]
    simp
  rw [← hExact] at hz
  exact hz

/-- Binary decomposition inside the ORIGINAL source pair of U union V. -/
private theorem actual_union_split (A U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hZero : IsZero (RH X A (U ∩ V) 1)) (z : RH X A (U ∪ V) 2) :
    ∃ a : RH X A U 2, ∃ b : RH X A V 2,
      (localMap X A U (U ∪ V) Set.subset_union_left).hom a +
        (localMap X A V (U ∪ V) Set.subset_union_right).hom b = z := by
  let W := U ∪ V
  let U' : Set ↥W := (fun w : ↥W => (w : X)) ⁻¹' U
  let V' : Set ↥W := (fun w : ↥W => (w : X)) ⁻¹' V
  let A' : Set ↥W := (fun w : ↥W => (w : X)) ⁻¹' A
  have hU' : IsOpen U' := hU.preimage continuous_subtype_val
  have hV' : IsOpen V' := hV.preimage continuous_subtype_val
  have hcover : U' ∪ V' = Set.univ := by
    ext w
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true]
    exact w.property
  let eU := (SSetPair.homologyFunctor integerCoefficient.{u} 2).mapIso
    (nestedPairIso X W U A Set.subset_union_left)
  let eV := (SSetPair.homologyFunctor integerCoefficient.{u} 2).mapIso
    (nestedPairIso X W V A Set.subset_union_right)
  let eI := (SSetPair.homologyFunctor integerCoefficient.{u} 1).mapIso
    (nestedPairIso X W (U ∩ V) A
      (fun _ h => Or.inl h.1))
  have hZero' : IsZero ((actualSubsetSourcePair ↥W (U' ∩ V') A').homology
      integerCoefficient.{u} 1) := hZero.of_iso eI
  obtain ⟨t, ht⟩ := actualMVSecond_surjective ↥W U' V' A' hU' hV' hcover hZero' z
  let pu : RH ↥W A' U' 2 ⊞ RH ↥W A' V' 2 ⟶ RH ↥W A' U' 2 := biprod.fst
  let pv : RH ↥W A' U' 2 ⊞ RH ↥W A' V' 2 ⟶ RH ↥W A' V' 2 := biprod.snd
  refine ⟨eU.hom.hom (pu.hom t), eV.hom.hom (pv.hom t), ?_⟩
  have hleft : SSetPair.homologyMap (actualSubsetPairMap ↥W U' A')
      integerCoefficient.{u} 2 =
      eU.hom ≫ localMap X A U W Set.subset_union_left := by
    change SSetPair.homologyMap (actualSubsetPairMap ↥W U' A') integerCoefficient.{u} 2 =
      SSetPair.homologyMap (nestedPairIso X W U A Set.subset_union_left).hom
          integerCoefficient.{u} 2 ≫
        SSetPair.homologyMap (actualRelativeSubsetMap X U W A Set.subset_union_left)
          integerCoefficient.{u} 2
    rw [← SSetPair.homologyMap_comp]
    congr 1
  have hright : SSetPair.homologyMap (actualSubsetPairMap ↥W V' A')
      integerCoefficient.{u} 2 =
      eV.hom ≫ localMap X A V W Set.subset_union_right := by
    change SSetPair.homologyMap (actualSubsetPairMap ↥W V' A') integerCoefficient.{u} 2 =
      SSetPair.homologyMap (nestedPairIso X W V A Set.subset_union_right).hom
          integerCoefficient.{u} 2 ≫
        SSetPair.homologyMap (actualRelativeSubsetMap X V W A Set.subset_union_right)
          integerCoefficient.{u} 2
    rw [← SSetPair.homologyMap_comp]
    congr 1
  calc
    (localMap X A U (U ∪ V) Set.subset_union_left).hom
          (eU.hom.hom (pu.hom t)) +
        (localMap X A V (U ∪ V) Set.subset_union_right).hom
          (eV.hom.hom (pv.hom t)) =
      (actualRelativeMVSecond ↥W U' V' A' 2).hom t := by
        simp only [pu, pv, actualRelativeMVSecond, biprod.desc_eq, hleft, hright,
          ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_add, LinearMap.add_apply]
        rfl
    _ = z := ht

private def listUnion : List (Set X) → Set X
  | [] => ∅
  | B :: L => B ∪ listUnion L

private theorem listUnion_eq_sUnion (L : List (Set X)) :
    listUnion X L = ⋃₀ {B : Set X | B ∈ L} := by
  induction L with
  | nil => ext x; simp [listUnion]
  | cons B L ih => ext x; simp [listUnion, ih]

private theorem listUnion_isOpen (L : List (Set X))
    (h : ∀ B ∈ L, IsOpen B) : IsOpen (listUnion X L) := by
  induction L with
  | nil => exact isOpen_empty
  | cons B L ih =>
    exact (h B (by simp)).union (ih (fun C hC => h C (by simp [hC])))

private abbrev Piece (A : Set X) := Σ B : Set X, RH X A B 2

private def evalPieces (A : Set X) (l : List (Piece X A)) : GH X A :=
  (l.map (fun p => (globalMap X A p.1).hom p.2)).sum

/-- Every finite-union class maps to a finite sum from the SAME listed sets. -/
private theorem finite_union_generation (A : Set X)
    (hZero : ∀ W : Set X, IsOpen W → IsZero (RH X A W 1)) :
    ∀ (L : List (Set X)), L ≠ [] → (∀ B ∈ L, IsOpen B) →
      ∀ z : RH X A (listUnion X L) 2,
        ∃ l : List (Piece X A),
          (∀ p ∈ l, p.1 ∈ L) ∧
          evalPieces X A l = (globalMap X A (listUnion X L)).hom z := by
  intro L
  induction L with
  | nil => intro hne; exact (hne rfl).elim
  | cons B L ih =>
    intro hne hopen
    cases L with
    | nil =>
      have hsingle : listUnion X [B] = B := by
        change B ∪ (∅ : Set X) = B
        exact Set.union_empty B
      rw [hsingle]
      intro z
      refine ⟨[⟨B, z⟩], ?_, ?_⟩
      · intro p hp
        simp only [List.mem_singleton] at hp
        subst p
        simp
      · simp [evalPieces]
    | cons C L =>
      intro z
      let W := listUnion X (C :: L)
      have hB : IsOpen B := hopen B (by simp)
      have hW : IsOpen W := listUnion_isOpen X (C :: L)
        (fun D hD => hopen D (List.mem_cons_of_mem B hD))
      obtain ⟨a, b, hab⟩ := actual_union_split X A B W hB hW
        (hZero (B ∩ W) (hB.inter hW)) z
      obtain ⟨l, hl, hsum⟩ := ih (by simp)
        (fun D hD => hopen D (List.mem_cons_of_mem B hD)) b
      refine ⟨⟨B, a⟩ :: l, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with hp | hp
        · subst p; simp
        · exact List.mem_cons_of_mem B (hl p hp)
      · change (globalMap X A B).hom a + evalPieces X A l =
          (globalMap X A (B ∪ W)).hom z
        rw [hsum]
        calc
          (globalMap X A B).hom a + (globalMap X A W).hom b =
            (globalMap X A (B ∪ W)).hom
              ((localMap X A B (B ∪ W) Set.subset_union_left).hom a +
                (localMap X A W (B ∪ W) Set.subset_union_right).hom b) := by
              rw [map_add]
              congr 1
              · exact (congrArg (fun f => f.hom a)
                  (local_global_comp X A B (B ∪ W) Set.subset_union_left)).symm
              · exact (congrArg (fun f => f.hom b)
                  (local_global_comp X A W (B ∪ W) Set.subset_union_right)).symm
          _ = (globalMap X A (B ∪ W)).hom z := by rw [hab]

/-- For a finite nonempty actual open cover, every class of the SAME standard
relative H2 is a finite sum of images from the SAME original listed subset
pairs. Only actual relative H1 vanishing on actual open subsets is an input. -/
theorem actual_finite_open_relative_h2_generation :
    ∀ (X : Type u) [TopologicalSpace X] (A : Set X)
      (L : List (Set X)) (hne : L ≠ [])
      (hopen : ∀ B ∈ L, IsOpen B)
      (hcover : (⋃₀ {B : Set X | B ∈ L}) = Set.univ)
      (hZero : ∀ W : Set X, IsOpen W →
        IsZero ((actualSubsetSourcePair X W A).homology integerCoefficient.{u} 1))
      (z : ((actualSingularPair X A).homology integerCoefficient.{u} 2 : ModuleCat.{u} ℤ)),
      ∃ l : List (Σ B : Set X,
          ((actualSubsetSourcePair X B A).homology integerCoefficient.{u} 2 : ModuleCat.{u} ℤ)),
        (∀ p ∈ l, p.1 ∈ L) ∧
        (l.map (fun p => (SSetPair.homologyMap (actualSubsetPairMap X p.1 A)
          integerCoefficient.{u} 2).hom p.2)).sum = z := by
  intro X _ A L hne hopen hcover hZero z
  classical
  have hUnion : listUnion X L = Set.univ := by
    rw [listUnion_eq_sUnion]
    exact hcover
  haveI : IsIso (globalMap X A (listUnion X L)) := by
    rw [hUnion]
    exact globalMap_univ_isIso X A
  obtain ⟨w, hw⟩ := (ModuleCat.epi_iff_surjective
    (globalMap X A (listUnion X L))).mp inferInstance z
  obtain ⟨l, hl, hsum⟩ := finite_union_generation X A hZero L hne hopen w
  exact ⟨l, hl, hsum.trans hw⟩

end KnotHolonomy.ProofExecution20261021.Task0304ActualFiniteRelativeH2Generation
