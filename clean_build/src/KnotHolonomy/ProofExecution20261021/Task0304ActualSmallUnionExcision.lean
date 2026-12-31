import KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
Algebraic excision for the degreewise union of TWO subcomplexes of ONE
simplicial set. The canonical map of pairs
  (C, C ∩ D) → (C ∪ D, D)
induces an isomorphism of the STANDARD relative chain complexes and therefore
of their integral homology, with the unchanged integerCoefficient.{u}.

The simplicial pushout is mapped by the actual alternating-face-map chain
functor. Its required pushout preservation is proved below from degreewise
coproducts, rather than assumed. The inverse on standard relative complexes
is explicitly obtained from the pushout and their cokernel universal property.

For singular images, the union is only the SMALL union of image subcomplexes.
No equality with the full singular set, topological open-cover excision,
small-chain comparison, Thom theorem, or global meridian functional is claimed.
Source-only draft: native kernel/type/axiom checks are the Root gate's task.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite
open scoped Simplicial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualSmallUnionExcision

open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair

/-- The literal inclusion of the intersection into the first subcomplex.
This defines the standard source pair, with ambient simplicial set C. -/
def smallUnionSourcePair (X : SSet.{u}) (C D : X.Subcomplex) : SSetPair.{u} :=
  SSetPair.of (SSet.Subcomplex.homOfLE (inf_le_left : C ⊓ D ≤ C))

/-- The literal inclusion of the second subcomplex into the degreewise union.
The ambient simplicial set here is C ⊔ D, not X. -/
def smallUnionTargetPair (X : SSet.{u}) (C D : X.Subcomplex) : SSetPair.{u} :=
  SSetPair.of (SSet.Subcomplex.homOfLE (le_sup_right : D ≤ C ⊔ D))

/-- The canonical map (C,C ∩ D) → (C ∪ D,D), made from actual inclusions. -/
def smallUnionPairMap (X : SSet.{u}) (C D : X.Subcomplex) :
    smallUnionSourcePair X C D ⟶ smallUnionTargetPair X C D :=
  SSetPair.homMk
    (SSet.Subcomplex.homOfLE (inf_le_right : C ⊓ D ≤ D))
    (SSet.Subcomplex.homOfLE (le_sup_left : C ≤ C ⊔ D))
    (by rfl)

/-- The actual integral simplicial chain functor preserves pushouts.
At degree n it is evaluation followed by the coproduct-of-constant-objects
functor sigmaConst.obj integerCoefficient, both of which preserve colimits. -/
private theorem integralChainFunctor_preservesPushouts :
    PreservesColimitsOfShape WalkingSpan
      ((SSet.chainComplexFunctor (ModuleCat.{u} ℤ)).obj
        integerCoefficient.{u}) := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro n
  change PreservesColimitsOfShape WalkingSpan
    (((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋n⦌)) ⋙
      sigmaConst.obj integerCoefficient.{u})
  infer_instance

/-- Naturality of the STANDARD relative-chain cokernel projection, specialized
only in notation. The map is SSetPair.chainComplexMap, not a replacement map. -/
private theorem relativeChainProjection_naturality
    (P Q : SSetPair.{u}) (f : P ⟶ Q) :
    SSet.chainComplexMap (SSetPair.forget.map f).right integerCoefficient.{u} ≫
        Q.chainComplexπ integerCoefficient.{u} =
      P.chainComplexπ integerCoefficient.{u} ≫
        SSetPair.chainComplexMap f integerCoefficient.{u} := by
  exact ((SSetPair.chainComplexFunctorπ (ModuleCat.{u} ℤ)).app
    integerCoefficient.{u}).naturality f

/-- Genuine algebraic excision at the level of the STANDARD relative integral
chain complexes. No preservation, comparison, or isomorphism premise is added.
The pair convention is (ambient,subspace): (C,C ∩ D) → (C ∪ D,D). -/
theorem smallUnion_chainComplexMap_isIso :
    ∀ (X : SSet.{u}) (C D : X.Subcomplex),
      IsIso (SSetPair.chainComplexMap (smallUnionPairMap X C D)
        integerCoefficient.{u}) := by
  intro X C D
  let P := smallUnionSourcePair X C D
  let Q := smallUnionTargetPair X C D
  let f : P ⟶ Q := smallUnionPairMap X C D
  let r : (C : SSet.{u}) ⟶ (C ⊔ D : X.Subcomplex).toSSet :=
    SSet.Subcomplex.homOfLE le_sup_left
  let l : (C ⊓ D : X.Subcomplex).toSSet ⟶ (D : SSet.{u}) :=
    SSet.Subcomplex.homOfLE inf_le_right
  let F := (SSet.chainComplexFunctor (ModuleCat.{u} ℤ)).obj
    integerCoefficient.{u}
  have simplicialSquare : IsPushout P.hom l r Q.hom := by
    exact SSet.Subcomplex.BicartSq.isPushout
      (show SSet.Subcomplex.BicartSq (C ⊓ D) C D (C ⊔ D) from
        { sup_eq := rfl, inf_eq := rfl })
  have chainSquare : IsPushout
      (SSet.chainComplexMap P.hom integerCoefficient.{u})
      (SSet.chainComplexMap l integerCoefficient.{u})
      (SSet.chainComplexMap r integerCoefficient.{u})
      (SSet.chainComplexMap Q.hom integerCoefficient.{u}) := by
    letI := integralChainFunctor_preservesPushouts.{u}
    exact simplicialSquare.map F
  have hnat :
      SSet.chainComplexMap r integerCoefficient.{u} ≫
          Q.chainComplexπ integerCoefficient.{u} =
        P.chainComplexπ integerCoefficient.{u} ≫
          SSetPair.chainComplexMap f integerCoefficient.{u} :=
    relativeChainProjection_naturality P Q f
  let d : (C ⊔ D : X.Subcomplex).toSSet.chainComplex integerCoefficient.{u} ⟶
      P.chainComplex integerCoefficient.{u} :=
    chainSquare.desc (P.chainComplexπ integerCoefficient.{u}) 0 (by
      simp only [P.chainComplex_condition integerCoefficient.{u}, comp_zero])
  have hdC : SSet.chainComplexMap r integerCoefficient.{u} ≫ d =
      P.chainComplexπ integerCoefficient.{u} :=
    chainSquare.inl_desc _ _ _
  have hdD : SSet.chainComplexMap Q.hom integerCoefficient.{u} ≫ d = 0 :=
    chainSquare.inr_desc _ _ _
  let inv : Q.chainComplex integerCoefficient.{u} ⟶
      P.chainComplex integerCoefficient.{u} :=
    (CokernelCofork.IsColimit.desc'
      (Q.isColimitCokernelCoforkChainComplex integerCoefficient.{u}) d hdD).1
  have hinv : Q.chainComplexπ integerCoefficient.{u} ≫ inv = d :=
    (CokernelCofork.IsColimit.desc'
      (Q.isColimitCokernelCoforkChainComplex integerCoefficient.{u}) d hdD).2
  change IsIso (SSetPair.chainComplexMap f integerCoefficient.{u})
  refine ⟨inv, ?_, ?_⟩
  · apply (cancel_epi (P.chainComplexπ integerCoefficient.{u})).1
    calc
      P.chainComplexπ integerCoefficient.{u} ≫
          (SSetPair.chainComplexMap f integerCoefficient.{u} ≫ inv) =
          (SSet.chainComplexMap r integerCoefficient.{u} ≫
            Q.chainComplexπ integerCoefficient.{u}) ≫ inv := by
        rw [← Category.assoc, ← hnat]
      _ = SSet.chainComplexMap r integerCoefficient.{u} ≫ d := by
        rw [Category.assoc, hinv]
      _ = P.chainComplexπ integerCoefficient.{u} := hdC
      _ = P.chainComplexπ integerCoefficient.{u} ≫ 𝟙 _ := by simp
  · apply (cancel_epi (Q.chainComplexπ integerCoefficient.{u})).1
    calc
      Q.chainComplexπ integerCoefficient.{u} ≫
          (inv ≫ SSetPair.chainComplexMap f integerCoefficient.{u}) =
          d ≫ SSetPair.chainComplexMap f integerCoefficient.{u} := by
        rw [← Category.assoc, hinv]
      _ = Q.chainComplexπ integerCoefficient.{u} := by
        apply chainSquare.hom_ext
        · calc
            SSet.chainComplexMap r integerCoefficient.{u} ≫
                (d ≫ SSetPair.chainComplexMap f integerCoefficient.{u}) =
                P.chainComplexπ integerCoefficient.{u} ≫
                  SSetPair.chainComplexMap f integerCoefficient.{u} := by
              rw [← Category.assoc, hdC]
            _ = SSet.chainComplexMap r integerCoefficient.{u} ≫
                Q.chainComplexπ integerCoefficient.{u} := hnat.symm
        · rw [← Category.assoc, hdD, zero_comp,
            Q.chainComplex_condition integerCoefficient.{u}]
      _ = Q.chainComplexπ integerCoefficient.{u} ≫ 𝟙 _ := by simp

/-- Genuine integral algebraic excision in EVERY degree, for the actual
standard homology objects and the actual canonical pair map. -/
theorem smallUnion_homologyMap_isIso :
    ∀ (X : SSet.{u}) (C D : X.Subcomplex) (n : ℕ),
      IsIso (SSetPair.homologyMap (smallUnionPairMap X C D)
        integerCoefficient.{u} n) := by
  intro X C D n
  letI := smallUnion_chainComplexMap_isIso X C D
  change IsIso (HomologicalComplex.homologyMap
    (SSetPair.chainComplexMap (smallUnionPairMap X C D)
      integerCoefficient.{u}) n)
  infer_instance

/-- The requested degree-two integral relative homology isomorphism statement.
There is no conditional excision-provider argument. -/
theorem smallUnion_h2ZMap_isIso :
    ∀ (X : SSet.{u}) (C D : X.Subcomplex),
      IsIso (SSetPair.homologyMap (smallUnionPairMap X C D)
        integerCoefficient.{u} 2) := by
  intro X C D
  exact smallUnion_homologyMap_isIso X C D 2

/-- Literal singular image of a literal subset inclusion. This is DATA, not a
comparison theorem or a replacement singular-homology model. -/
def actualSingularImage (X : Type u) [TopologicalSpace X] (U : Set X) :
    (TopCat.toSSet.obj (TopCat.of X)).Subcomplex :=
  SSet.Subcomplex.range (TopCat.toSSet.map (actualSubsetInclusion X U))

/-- A literal singular simplex lies in the literal image precisely when all
of its values lie in the subset. This uses actual continuous subtype lifts. -/
private theorem actualSingularImage_mem_iff
    (X : Type u) [TopologicalSpace X] (U : Set X)
    (n : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj (TopCat.of X)).obj n) :
    σ ∈ (actualSingularImage X U).obj n ↔
      ∀ t : SimplexCategory.toTop.{u}.obj n.unop, σ.down.hom t ∈ U := by
  change (∃ τ : (TopCat.toSSet.obj (TopCat.of ↥U)).obj n,
    (TopCat.toSSet.map (actualSubsetInclusion X U)).app n τ = σ) ↔ _
  constructor
  · rintro ⟨τ, hτ⟩ t
    have ht := congrArg
      (fun z : (TopCat.toSSet.obj (TopCat.of X)).obj n => z.down.hom t) hτ
    change ((τ.down.hom t : ↥U) : X) = σ.down.hom t at ht
    exact ht ▸ (τ.down.hom t).property
  · intro h
    let f : SimplexCategory.toTop.{u}.obj n.unop ⟶ TopCat.of ↥U :=
      TopCat.ofHom
        ⟨fun t => ⟨σ.down.hom t, h t⟩,
          σ.down.hom.continuous.subtype_mk h⟩
    refine ⟨ULift.up f, ?_⟩
    change ULift.up (f ≫ actualSubsetInclusion X U) = σ
    apply ULift.ext
    exact TopCat.ext (fun _ => rfl)

/-- The intersection is EXACTLY the image of the literal singular simplicial
set of U ∩ A. No preservation of a topological union/pushout is used. -/
theorem actualSingularImage_inf :
    ∀ (X : Type u) [TopologicalSpace X] (U A : Set X),
      actualSingularImage X U ⊓ actualSingularImage X A =
        actualSingularImage X (U ∩ A) := by
  intro X _ U A
  ext n σ
  change (σ ∈ (actualSingularImage X U).obj n ∧
      σ ∈ (actualSingularImage X A).obj n) ↔ _
  simp only [actualSingularImage_mem_iff, Set.mem_inter_iff]
  exact ⟨fun h t => ⟨h.1 t, h.2 t⟩,
    fun h => ⟨fun t => (h t).1, fun t => (h t).2⟩⟩
/-- The SMALL union consists degreewise of the two actual singular images.
Even if U ∪ A = X, no equality with the full Sing(X) is asserted. -/
def actualSmallSingularUnion (X : Type u) [TopologicalSpace X] (U A : Set X) :
    (TopCat.toSSet.obj (TopCat.of X)).Subcomplex :=
  actualSingularImage X U ⊔ actualSingularImage X A

/-- Canonical image-pair map into the SMALL singular union. The source
subobject is the literal intersection of the two image subcomplexes. -/
def actualSmallUnionPairMap (X : Type u) [TopologicalSpace X] (U A : Set X) :=
  smallUnionPairMap (TopCat.toSSet.obj (TopCat.of X))
    (actualSingularImage X U) (actualSingularImage X A)

/-- Actual singular-image small-union algebraic excision. This theorem stops
before the new topological small-chain comparison with the full Sing(X). -/
theorem actualSmallUnion_h2ZMap_isIso :
    ∀ (X : Type u) [TopologicalSpace X] (U A : Set X),
      IsIso (SSetPair.homologyMap (actualSmallUnionPairMap X U A)
        integerCoefficient.{u} 2) := by
  intro X _ U A
  exact smallUnion_h2ZMap_isIso (TopCat.toSSet.obj (TopCat.of X))
    (actualSingularImage X U) (actualSingularImage X A)

end KnotHolonomy.ProofExecution20261021.Task0304ActualSmallUnionExcision


