import KnotHolonomy.ProofExecution20261021.Task0304ActualSmallUnionExcision
import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic

/-!
The ACTUAL topological subset pair (U,{x : U | x.val ∈ A}) is canonically
isomorphic to the singular IMAGE pair (C,C ∩ D). Its canonical map into the
SMALL pair (C ∪ D,D) therefore induces integral relative-chain and all-degree
homology isomorphisms, with the ORIGINAL integerCoefficient.{u}.

The nested subtype is compared with U ∩ A by an explicit HOMEOMORPHISM.
There is no implicit carrier replacement. The small-to-full comparison is an
explicit actual SSetPair map, and the ORIGINAL actual subset-pair map factors
through it. Consequently the original relative homology map is an isomorphism
EXACTLY when this small-to-full comparison is an isomorphism.

Native verification and adoption status are recorded by external receipts.
This file does NOT establish open-cover excision or the small-to-full comparison.
-/

noncomputable section
open CategoryTheory AlgebraicTopology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualSmallPairBridge

open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair
open KnotHolonomy.ProofExecution20261021.Task0304ActualSmallUnionExcision

/-- The EXACT subset of U appearing in the actual source pair. -/
def actualIntersectionInU (X : Type u) [TopologicalSpace X] (U A : Set X) :
    Set ↥U := {x | x.val ∈ A}

/-- The actual source pair, whose left space is the NESTED subtype. -/
def actualSubsetSourcePair (X : Type u) [TopologicalSpace X] (U A : Set X) :
    SSetPair.{u} :=
  actualSingularPair ↥U (actualIntersectionInU X U A)

/-- An actual homeomorphism between the nested source subspace and U ∩ A,
with both directions continuous for the inherited subtype topologies. -/
def actualIntersectionHomeomorph (X : Type u) [TopologicalSpace X]
    (U A : Set X) :
    ↥(actualIntersectionInU X U A) ≃ₜ ↥(U ∩ A) where
  toFun x := ⟨x.val.val, ⟨x.val.property, x.property⟩⟩
  invFun x := ⟨⟨x.val, x.property.1⟩, x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.subtype_mk (fun x => x.property.1)).subtype_mk
      (fun x => x.property.2)

/-- The literal continuous map from the nested source subspace into A. -/
def actualIntersectionToA (X : Type u) [TopologicalSpace X] (U A : Set X) :
    TopCat.of ↥(actualIntersectionInU X U A) ⟶ TopCat.of ↥A :=
  TopCat.ofHom
    ⟨fun x => ⟨x.val.val, x.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

private instance subsetInclusion_mono
    (X : Type u) [TopologicalSpace X] (U : Set X) :
    Mono (actualSubsetInclusion X U) := by
  apply (TopCat.mono_iff_injective _).2
  intro x y h
  exact Subtype.ext h

/-- The canonical map from ORIGINAL Sing(U) to its literal image in Sing(X).
This is the existing Mathlib range factorization, not a replacement model. -/
def actualSingularImageFactor (X : Type u) [TopologicalSpace X] (U : Set X) :
    TopCat.toSSet.obj (TopCat.of ↥U) ⟶ (actualSingularImage X U).toSSet :=
  SSet.Subcomplex.toRange (TopCat.toSSet.map (actualSubsetInclusion X U))

/-- No image-comparison premise: the literal subtype inclusion is mono, its
singular map is mono, and the canonical range factor is consequently an iso. -/
theorem actualSingularImageFactor_isIso :
    ∀ (X : Type u) [TopologicalSpace X] (U : Set X),
      IsIso (actualSingularImageFactor X U) := by
  intro X _ U
  dsimp only [actualSingularImageFactor]
  infer_instance

/-- Sing(nested U∩A) → C ∩ D: actual homeomorphism, actual range factor,
and the parent's PROVED literal singular-image intersection equality. -/
def actualIntersectionImageFactor (X : Type u) [TopologicalSpace X]
    (U A : Set X) :
    TopCat.toSSet.obj (TopCat.of ↥(actualIntersectionInU X U A)) ⟶
      (actualSingularImage X U ⊓ actualSingularImage X A).toSSet :=
  (TopCat.toSSet.mapIso (TopCat.isoOfHomeo
      (actualIntersectionHomeomorph X U A))).hom ≫
    actualSingularImageFactor X (U ∩ A) ≫
    (SSet.Subcomplex.eqToIso (actualSingularImage_inf X U A).symm).hom

/-- Every component is an actual isomorphism; no intersection normalization
or singular-image isomorphism is assumed as an input. -/
theorem actualIntersectionImageFactor_isIso :
    ∀ (X : Type u) [TopologicalSpace X] (U A : Set X),
      IsIso (actualIntersectionImageFactor X U A) := by
  intro X _ U A
  letI := actualSingularImageFactor_isIso X (U ∩ A)
  dsimp only [actualIntersectionImageFactor]
  infer_instance

/-- The canonical map of the ACTUAL topological source pair into the image
pair (C,C ∩ D). The displayed square uses literal simplex maps. -/
def actualPairToImage (X : Type u) [TopologicalSpace X] (U A : Set X) :
    actualSubsetSourcePair X U A ⟶
      smallUnionSourcePair (TopCat.toSSet.obj (TopCat.of X))
        (actualSingularImage X U) (actualSingularImage X A) :=
  SSetPair.homMk (actualIntersectionImageFactor X U A)
    (actualSingularImageFactor X U) (by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro σ
      apply Subtype.ext
      apply ULift.ext
      exact TopCat.ext (fun _ => rfl))

/-- The actual pair-to-image map is an isomorphism, proved from its two
actual component isomorphisms and the full faithful pair forgetful functor. -/
theorem actualPairToImage_isIso :
    ∀ (X : Type u) [TopologicalSpace X] (U A : Set X),
      IsIso (actualPairToImage X U A) := by
  intro X _ U A
  letI : IsIso ((SSetPair.forget.map (actualPairToImage X U A)).left) :=
    actualIntersectionImageFactor_isIso X U A
  letI : IsIso ((SSetPair.forget.map (actualPairToImage X U A)).right) :=
    actualSingularImageFactor_isIso X U
  letI : IsIso (SSetPair.forget.map (actualPairToImage X U A)) :=
    Arrow.isIso_of_isIso_left_of_isIso_right _
  exact isIso_of_reflects_iso (actualPairToImage X U A) SSetPair.forget

/-- The exact canonical ACTUAL-source to SMALL-target pair map. -/
def actualPairToSmall (X : Type u) [TopologicalSpace X] (U A : Set X) :
    actualSubsetSourcePair X U A ⟶
      smallUnionTargetPair (TopCat.toSSet.obj (TopCat.of X))
        (actualSingularImage X U) (actualSingularImage X A) :=
  actualPairToImage X U A ≫ actualSmallUnionPairMap X U A

/-- Unconditional STANDARD relative-chain isomorphism for the actual source
to the SMALL target, with the unchanged ORIGINAL integral coefficient object. -/
theorem actualPairToSmall_chainComplexMap_isIso :
    ∀ (X : Type u) [TopologicalSpace X] (U A : Set X),
      IsIso (SSetPair.chainComplexMap (actualPairToSmall X U A)
        integerCoefficient.{u}) := by
  intro X _ U A
  letI := actualPairToImage_isIso X U A
  let F := (SSetPair.chainComplexFunctor (ModuleCat.{u} ℤ)).obj
    integerCoefficient.{u}
  haveI : IsIso (F.map (actualPairToImage X U A)) := by infer_instance
  haveI : IsIso (F.map (actualSmallUnionPairMap X U A)) :=
    smallUnion_chainComplexMap_isIso (TopCat.toSSet.obj (TopCat.of X))
      (actualSingularImage X U) (actualSingularImage X A)
  change IsIso (F.map (actualPairToImage X U A ≫ actualSmallUnionPairMap X U A))
  rw [Functor.map_comp]
  infer_instance

/-- The actual canonical source-to-SMALL relative homology map is an iso
in EVERY degree. No openness or covering hypothesis is used or needed here. -/
theorem actualPairToSmall_homologyMap_isIso :
    ∀ (X : Type u) [TopologicalSpace X] (U A : Set X) (n : ℕ),
      IsIso (SSetPair.homologyMap (actualPairToSmall X U A)
        integerCoefficient.{u} n) := by
  intro X _ U A n
  letI := actualPairToSmall_chainComplexMap_isIso X U A
  change IsIso (HomologicalComplex.homologyMap
    (SSetPair.chainComplexMap (actualPairToSmall X U A)
      integerCoefficient.{u}) n)
  infer_instance

/-- Requested integral degree-two source-to-SMALL isomorphism. -/
theorem actualPairToSmall_h2ZMap_isIso :
    ∀ (X : Type u) [TopologicalSpace X] (U A : Set X),
      IsIso (SSetPair.homologyMap (actualPairToSmall X U A)
        integerCoefficient.{u} 2) := by
  intro X _ U A
  exact actualPairToSmall_homologyMap_isIso X U A 2

/-- The explicit unresolved comparison map from the SMALL pair to the
ORIGINAL actual pair (X,A). On the left it uses the inverse of the proved
Sing(A)→image(Sing(A)) iso; on the right it is the literal small inclusion. -/
def actualSmallToFull (X : Type u) [TopologicalSpace X] (U A : Set X) :
    smallUnionTargetPair (TopCat.toSSet.obj (TopCat.of X))
        (actualSingularImage X U) (actualSingularImage X A) ⟶
      actualSingularPair X A := by
  letI := actualSingularImageFactor_isIso X A
  refine SSetPair.homMk (inv (actualSingularImageFactor X A))
    (actualSmallSingularUnion X U A).ι ?_
  apply (cancel_epi (actualSingularImageFactor X A)).1
  rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  change TopCat.toSSet.map (actualSubsetInclusion X A) =
    actualSingularImageFactor X A ≫ (actualSingularImage X A).ι
  exact (SSet.Subcomplex.toRange_ι _).symm

/-- The ORIGINAL actual topological subset-pair map, induced directly by the
two literal continuous maps nested(U∩A)→A and U→X. -/
def actualSubsetPairMap (X : Type u) [TopologicalSpace X] (U A : Set X) :
    actualSubsetSourcePair X U A ⟶ actualSingularPair X A :=
  SSetPair.homMk (TopCat.toSSet.map (actualIntersectionToA X U A))
    (TopCat.toSSet.map (actualSubsetInclusion X U)) (by
      change TopCat.toSSet.map (actualIntersectionToA X U A) ≫
          TopCat.toSSet.map (actualSubsetInclusion X A) =
        TopCat.toSSet.map (actualSubsetInclusion ↥U (actualIntersectionInU X U A)) ≫
          TopCat.toSSet.map (actualSubsetInclusion X U)
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1)

/-- Literal factorization of the ORIGINAL actual subset-pair map through the
canonical ACTUAL-to-SMALL map and the explicit SMALL-to-FULL comparison. -/
theorem actualSubsetPairMap_factorization :
    ∀ (X : Type u) [TopologicalSpace X] (U A : Set X),
      actualSubsetPairMap X U A =
        actualPairToSmall X U A ≫ actualSmallToFull X U A := by
  intro X _ U A
  have hright :
      (actualPairToSmall X U A ≫ actualSmallToFull X U A).right =
        (actualSubsetPairMap X U A).right := by
    change (actualSingularImageFactor X U ≫
        SSet.Subcomplex.homOfLE
          (le_sup_left : actualSingularImage X U ≤
            actualSingularImage X U ⊔ actualSingularImage X A)) ≫
        (actualSingularImage X U ⊔ actualSingularImage X A).ι =
      TopCat.toSSet.map (actualSubsetInclusion X U)
    rw [Category.assoc, SSet.Subcomplex.homOfLE_ι]
    exact SSet.Subcomplex.toRange_ι _
  symm
  apply MorphismProperty.Arrow.Hom.ext
  · apply (cancel_mono (actualSingularPair X A).hom).1
    calc
      (actualPairToSmall X U A ≫ actualSmallToFull X U A).left ≫
          (actualSingularPair X A).hom =
        (actualSubsetSourcePair X U A).hom ≫
          (actualPairToSmall X U A ≫ actualSmallToFull X U A).right :=
        (actualPairToSmall X U A ≫ actualSmallToFull X U A).w
      _ = (actualSubsetSourcePair X U A).hom ≫
          (actualSubsetPairMap X U A).right := by rw [hright]
      _ = (actualSubsetPairMap X U A).left ≫
          (actualSingularPair X A).hom := (actualSubsetPairMap X U A).w.symm
  · exact hright

/-- An EXACT equivalence, not an assumed excision provider: in every degree
the ORIGINAL integral relative map is an iso iff the concrete remaining
SMALL-to-FULL comparison is an iso. The source-to-SMALL factor is proved. -/
theorem actualSubsetPairMap_homology_isIso_iff :
    ∀ (X : Type u) [TopologicalSpace X] (U A : Set X) (n : ℕ),
      IsIso (SSetPair.homologyMap (actualSubsetPairMap X U A)
          integerCoefficient.{u} n) ↔
        IsIso (SSetPair.homologyMap (actualSmallToFull X U A)
          integerCoefficient.{u} n) := by
  intro X _ U A n
  rw [actualSubsetPairMap_factorization, SSetPair.homologyMap_comp]
  letI := actualPairToSmall_homologyMap_isIso X U A n
  exact isIso_comp_left_iff
    (SSetPair.homologyMap (actualPairToSmall X U A) integerCoefficient.{u} n)
    (SSetPair.homologyMap (actualSmallToFull X U A) integerCoefficient.{u} n)

/-- Exact requested integral relative-H2 reduction. Establishing the right
side under suitable open-cover hypotheses remains new topological work. -/
theorem actualSubsetPairMap_h2Z_isIso_iff :
    ∀ (X : Type u) [TopologicalSpace X] (U A : Set X),
      IsIso (SSetPair.homologyMap (actualSubsetPairMap X U A)
          integerCoefficient.{u} 2) ↔
        IsIso (SSetPair.homologyMap (actualSmallToFull X U A)
          integerCoefficient.{u} 2) := by
  intro X _ U A
  exact actualSubsetPairMap_homology_isIso_iff X U A 2

end KnotHolonomy.ProofExecution20261021.Task0304ActualSmallPairBridge
