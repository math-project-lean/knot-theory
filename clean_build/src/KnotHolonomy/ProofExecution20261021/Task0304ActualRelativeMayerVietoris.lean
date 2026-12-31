import KnotHolonomy.ProofExecution20261021.Task0304ActualSmallRelativeComparison
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-!
Actual relative Mayer--Vietoris for two open subsets of an arbitrary space,
with an arbitrary relative subset. The coefficient, chain complexes, relative
cokernels, homology maps and connecting map are the original standard ones.
The only union used simplicially is the degreewise SMALL union of the actual
singular images. No preservation of a TopCat open-cover pushout by Sing is used.

DEVELOPMENT SOURCE ONLY. Writing this file is authorized before registration.
Native Lean/printer execution waits for the Root full model/contract gate,
registration, exact strict parents and resource admission. A proof body here
is not evidence of kernel verification, adoption or completion of 03.04.
-/

noncomputable section
open CategoryTheory Limits AlgebraicTopology Opposite
open scoped Simplicial
open HomologicalComplex
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair
open KnotHolonomy.ProofExecution20261021.Task0304ActualSmallUnionExcision
open KnotHolonomy.ProofExecution20261021.Task0304ActualSmallPairBridge
open KnotHolonomy.ProofExecution20261021.Task0304ActualSmallRelativeComparison
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualRelativeMayerVietoris

/-- The standard image pair (C,C intersect A) inside one actual simplicial set. -/
def imageRelativePair (X : SSet.{u}) (C A : X.Subcomplex) : SSetPair.{u} :=
  SSetPair.of (SSet.Subcomplex.homOfLE (inf_le_left : C ⊓ A ≤ C))

/-- Literal inclusions on both parts of the standard relative pair. -/
def imageRelativeMap {X : SSet.{u}} {C D : X.Subcomplex}
    (A : X.Subcomplex) (h : C ≤ D) :
    imageRelativePair X C A ⟶ imageRelativePair X D A :=
  SSetPair.homMk (SSet.Subcomplex.homOfLE (inf_le_inf_right A h))
    (SSet.Subcomplex.homOfLE h) (by rfl)

private theorem relativeProjection_naturality {P Q : SSetPair.{u}} (f : P ⟶ Q) :
    SSet.chainComplexMap f.right integerCoefficient.{u} ≫
        Q.chainComplexπ integerCoefficient.{u} =
      P.chainComplexπ integerCoefficient.{u} ≫
        SSetPair.chainComplexMap f integerCoefficient.{u} :=
  ((SSetPair.chainComplexFunctorπ (ModuleCat.{u} ℤ)).app
    integerCoefficient.{u}).naturality f

/-- Free integral chains preserve actual simplicial pushouts. This is proved
from evaluation and coproduct preservation, not supplied as a hypothesis. -/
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

/-- A map of actual standard relative complexes is mono when its left
simplicial component is iso and its right chain component is mono. The proof
uses actual cokernel universal properties and the pullback mono theorem. -/
private theorem relativeChainMap_mono_of_left_iso
    {P Q : SSetPair.{u}} (f : P ⟶ Q) [IsIso f.left]
    [Mono (SSet.chainComplexMap f.right integerCoefficient.{u})] :
    Mono (SSetPair.chainComplexMap f integerCoefficient.{u}) := by
  let F := (SSet.chainComplexFunctor (ModuleCat.{u} ℤ)).obj integerCoefficient.{u}
  let a := F.map P.hom
  let b := F.map Q.hom
  let l := F.map f.left
  let r := F.map f.right
  haveI : IsIso l := by dsimp [l]; infer_instance
  haveI : Mono r := by dsimp [r, F]; infer_instance
  have hw : l ≫ b = a ≫ r := by
    simpa only [l, b, a, r, ← Functor.map_comp, Functor.id_map] using congrArg F.map f.w
  have sq : IsPullback a l r b :=
    (IsPullback.of_horiz_isIso_mono (show CommSq l a b r from ⟨hw⟩)).flip
  let c := cokernel.map a b l r sq.w
  haveI : Mono c := Abelian.mono_cokernel_map_of_isPullback sq
  let hP := P.isColimitCokernelCoforkChainComplex integerCoefficient.{u}
  let hQ := Q.isColimitCokernelCoforkChainComplex integerCoefficient.{u}
  let eP : P.chainComplex integerCoefficient.{u} ≅ cokernel a :=
    hP.coconePointUniqueUpToIso (colimit.isColimit (parallelPair a 0))
  let eQ : Q.chainComplex integerCoefficient.{u} ≅ cokernel b :=
    hQ.coconePointUniqueUpToIso (colimit.isColimit (parallelPair b 0))
  have heP : P.chainComplexπ integerCoefficient.{u} ≫ eP.hom = cokernel.π a := by
    have hh := IsColimit.comp_coconePointUniqueUpToIso_hom hP
      (colimit.isColimit (parallelPair a 0)) WalkingParallelPair.one
    change P.chainComplexπ integerCoefficient.{u} ≫ eP.hom = cokernel.π a at hh
    exact hh
  have heQ : Q.chainComplexπ integerCoefficient.{u} ≫ eQ.hom = cokernel.π b := by
    have hh := IsColimit.comp_coconePointUniqueUpToIso_hom hQ
      (colimit.isColimit (parallelPair b 0)) WalkingParallelPair.one
    change Q.chainComplexπ integerCoefficient.{u} ≫ eQ.hom = cokernel.π b at hh
    exact hh
  have hm : SSetPair.chainComplexMap f integerCoefficient.{u} ≫ eQ.hom =
      eP.hom ≫ c := by
    apply (cancel_epi (P.chainComplexπ integerCoefficient.{u})).1
    rw [← Category.assoc, ← relativeProjection_naturality, Category.assoc,
      heQ, ← Category.assoc, heP]
    exact (cokernel.π_desc a (r ≫ cokernel.π b) (by
      rw [← Category.assoc, ← hw, Category.assoc, cokernel.condition, comp_zero])).symm
  haveI : Mono (SSetPair.chainComplexMap f integerCoefficient.{u} ≫ eQ.hom) := by
    rw [hm]
    infer_instance
  exact mono_of_mono _ eQ.hom

/-- A literal relative subcomplex inclusion is mono on the standard chain
complex. Excision is applied only to the actual subcomplex union; then the
remaining quotient map has the SAME relative subobject on both sides. -/
private theorem imageRelativeMap_chain_mono
    (X : SSet.{u}) (C D A : X.Subcomplex) (h : C ≤ D) :
    Mono (SSetPair.chainComplexMap (imageRelativeMap A h)
      integerCoefficient.{u}) := by
  let B := D ⊓ A
  let S := C ⊔ B
  have hS : S ≤ D := sup_le h inf_le_left
  have hCB : C ⊓ B = C ⊓ A := by
    dsimp [B]
    rw [← inf_assoc, inf_eq_left.mpr h]
  let e : imageRelativePair X C A ⟶ smallUnionSourcePair X C B :=
    SSetPair.homMk (SSet.Subcomplex.eqToIso hCB.symm).hom (𝟙 _) (by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro σ
      exact Subtype.ext rfl)
  haveI : IsIso e := by
    haveI : IsIso (SSetPair.forget.map e).left := by
      change IsIso (SSet.Subcomplex.eqToIso hCB.symm).hom
      infer_instance
    haveI : IsIso (SSetPair.forget.map e).right := by
      change IsIso (𝟙 C.toSSet)
      infer_instance
    haveI : IsIso (SSetPair.forget.map e) := Arrow.isIso_of_isIso_left_of_isIso_right _
    exact isIso_of_reflects_iso e SSetPair.forget
  let g : smallUnionTargetPair X C B ⟶ imageRelativePair X D A :=
    SSetPair.homMk (𝟙 _) (SSet.Subcomplex.homOfLE hS) (by rfl)
  haveI : IsIso g.left := by
    change IsIso (𝟙 B.toSSet)
    infer_instance
  haveI : Mono (SSet.chainComplexMap g.right integerCoefficient.{u}) := by
    change Mono (SSet.chainComplexMap (SSet.Subcomplex.homOfLE hS) integerCoefficient.{u})
    exact inferInstanceAs (Mono (SSet.chainComplexMap
      (SSetPair.of (SSet.Subcomplex.homOfLE hS)).hom integerCoefficient.{u}))
  haveI : Mono (SSetPair.chainComplexMap g integerCoefficient.{u}) :=
    relativeChainMap_mono_of_left_iso g
  haveI : IsIso (SSetPair.chainComplexMap (smallUnionPairMap X C B)
      integerCoefficient.{u}) := smallUnion_chainComplexMap_isIso X C B
  have heq : imageRelativeMap A h = e ≫ smallUnionPairMap X C B ≫ g := by
    apply MorphismProperty.Arrow.Hom.ext
    · apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro σ
      exact Subtype.ext rfl
    · rfl
  rw [heq]
  change Mono ((((SSetPair.chainComplexFunctor (ModuleCat.{u} ℤ)).obj
    integerCoefficient.{u}).map (e ≫ smallUnionPairMap X C B ≫ g)))
  rw [Functor.map_comp, Functor.map_comp]
  infer_instance

/-- Relative chains of the actual lattice union form an actual pushout.
Both ambient chains AND their relative subchains use the proved simplicial
lattice pushout; the target is the ORIGINAL standard relative cokernel. -/
private theorem imageRelativeChain_pushout
    (X : SSet.{u}) (C D A : X.Subcomplex) :
    IsPushout
      (SSetPair.chainComplexMap (imageRelativeMap A (inf_le_left : C ⊓ D ≤ C))
        integerCoefficient.{u})
      (SSetPair.chainComplexMap (imageRelativeMap A (inf_le_right : C ⊓ D ≤ D))
        integerCoefficient.{u})
      (SSetPair.chainComplexMap (imageRelativeMap A (le_sup_left : C ≤ C ⊔ D))
        integerCoefficient.{u})
      (SSetPair.chainComplexMap (imageRelativeMap A (le_sup_right : D ≤ C ⊔ D))
        integerCoefficient.{u}) := by
  let E := imageRelativePair X (C ⊓ D) A
  let P := imageRelativePair X C A
  let Q := imageRelativePair X D A
  let T := imageRelativePair X (C ⊔ D) A
  let t : E ⟶ P := imageRelativeMap A inf_le_left
  let l : E ⟶ Q := imageRelativeMap A inf_le_right
  let r : P ⟶ T := imageRelativeMap A le_sup_left
  let b : Q ⟶ T := imageRelativeMap A le_sup_right
  let F := (SSet.chainComplexFunctor (ModuleCat.{u} ℤ)).obj integerCoefficient.{u}
  let G := (SSetPair.chainComplexFunctor (ModuleCat.{u} ℤ)).obj integerCoefficient.{u}
  letI := integralChainFunctor_preservesPushouts.{u}
  have habs : IsPushout (F.map t.right) (F.map l.right)
      (F.map r.right) (F.map b.right) := by
    exact (SSet.Subcomplex.BicartSq.isPushout
      (show SSet.Subcomplex.BicartSq (C ⊓ D) C D (C ⊔ D) from
        { sup_eq := rfl, inf_eq := rfl })).map F
  have hrel : IsPushout (F.map t.left) (F.map l.left)
      (F.map r.left) (F.map b.left) := by
    exact (SSet.Subcomplex.BicartSq.isPushout
      (show SSet.Subcomplex.BicartSq ((C ⊓ D) ⊓ A)
        (C ⊓ A) (D ⊓ A) ((C ⊔ D) ⊓ A) from
        { sup_eq := by
            ext n σ
            change ((σ ∈ C.obj n ∧ σ ∈ A.obj n) ∨
              (σ ∈ D.obj n ∧ σ ∈ A.obj n)) ↔
              ((σ ∈ C.obj n ∨ σ ∈ D.obj n) ∧ σ ∈ A.obj n)
            tauto
          inf_eq := by ac_rfl })).map F
  have hcomm : G.map t ≫ G.map r = G.map l ≫ G.map b := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have hex : ∀ (Z : ChainComplex (ModuleCat.{u} ℤ) ℕ)
      (p : P.chainComplex integerCoefficient.{u} ⟶ Z)
      (q : Q.chainComplex integerCoefficient.{u} ⟶ Z),
      G.map t ≫ p = G.map l ≫ q →
      ∃ d : T.chainComplex integerCoefficient.{u} ⟶ Z,
        G.map r ≫ d = p ∧ G.map b ≫ d = q := by
    intro Z p q hpq
    have hpq' : F.map t.right ≫ (P.chainComplexπ integerCoefficient.{u} ≫ p) =
        F.map l.right ≫ (Q.chainComplexπ integerCoefficient.{u} ≫ q) := by
      rw [← Category.assoc, ← Category.assoc,
        relativeProjection_naturality t, relativeProjection_naturality l,
        Category.assoc, Category.assoc, hpq]
    let d := habs.desc (P.chainComplexπ integerCoefficient.{u} ≫ p)
      (Q.chainComplexπ integerCoefficient.{u} ≫ q) hpq'
    have hdP : F.map r.right ≫ d = P.chainComplexπ integerCoefficient.{u} ≫ p :=
      habs.inl_desc _ _ _
    have hdQ : F.map b.right ≫ d = Q.chainComplexπ integerCoefficient.{u} ≫ q :=
      habs.inr_desc _ _ _
    have hkill : F.map T.hom ≫ d = 0 := by
      apply hrel.hom_ext
      · have hw : F.map r.left ≫ F.map T.hom = F.map P.hom ≫ F.map r.right := by
          simpa only [← Functor.map_comp, Functor.id_map] using congrArg F.map r.w
        rw [← Category.assoc, hw, Category.assoc, hdP,
          ← Category.assoc, P.chainComplex_condition, zero_comp, comp_zero]
      · have hw : F.map b.left ≫ F.map T.hom = F.map Q.hom ≫ F.map b.right := by
          simpa only [← Functor.map_comp, Functor.id_map] using congrArg F.map b.w
        rw [← Category.assoc, hw, Category.assoc, hdQ,
          ← Category.assoc, Q.chainComplex_condition, zero_comp, comp_zero]
    obtain ⟨d', hd'⟩ := CokernelCofork.IsColimit.desc'
      (T.isColimitCokernelCoforkChainComplex integerCoefficient.{u}) d hkill
    change T.chainComplex integerCoefficient.{u} ⟶ Z at d'
    change T.chainComplexπ integerCoefficient.{u} ≫ d' = d at hd'
    refine ⟨d', ?_, ?_⟩
    · apply (cancel_epi (P.chainComplexπ integerCoefficient.{u})).1
      rw [← Category.assoc, ← relativeProjection_naturality r, Category.assoc, hd', hdP]
    · apply (cancel_epi (Q.chainComplexπ integerCoefficient.{u})).1
      rw [← Category.assoc, ← relativeProjection_naturality b, Category.assoc, hd', hdQ]
  choose desc hdescP hdescQ using hex
  change IsPushout (G.map t) (G.map l) (G.map r) (G.map b)
  apply IsPushout.of_isColimit (c := PushoutCocone.mk (G.map r) (G.map b) hcomm)
  refine PushoutCocone.IsColimit.mk hcomm
    (fun s => desc s.pt s.inl s.inr s.condition)
    (fun s => hdescP s.pt s.inl s.inr s.condition)
    (fun s => hdescQ s.pt s.inl s.inr s.condition) ?_
  intro s m hmP hmQ
  apply (cancel_epi (T.chainComplexπ integerCoefficient.{u})).1
  apply habs.hom_ext
  · calc
      F.map r.right ≫ (T.chainComplexπ integerCoefficient.{u} ≫ m) =
          P.chainComplexπ integerCoefficient.{u} ≫ (G.map r ≫ m) := by
        rw [← Category.assoc, relativeProjection_naturality r, Category.assoc]
      _ = P.chainComplexπ integerCoefficient.{u} ≫ s.inl := by rw [hmP]
      _ = F.map r.right ≫ (T.chainComplexπ integerCoefficient.{u} ≫
          desc s.pt s.inl s.inr s.condition) := by
        rw [← Category.assoc, relativeProjection_naturality r, Category.assoc, hdescP]
  · calc
      F.map b.right ≫ (T.chainComplexπ integerCoefficient.{u} ≫ m) =
          Q.chainComplexπ integerCoefficient.{u} ≫ (G.map b ≫ m) := by
        rw [← Category.assoc, relativeProjection_naturality b, Category.assoc]
      _ = Q.chainComplexπ integerCoefficient.{u} ≫ s.inr := by rw [hmQ]
      _ = F.map b.right ≫ (T.chainComplexπ integerCoefficient.{u} ≫
          desc s.pt s.inl s.inr s.condition) := by
        rw [← Category.assoc, relativeProjection_naturality b, Category.assoc, hdescQ]

/-- The actual signed relative lattice row. Its maps are inclusions, with
minus on the SECOND intersection component, and sum on the union component. -/
def imageRelativeMVRow (X : SSet.{u}) (C D A : X.Subcomplex) :
    ShortComplex (ChainComplex (ModuleCat.{u} ℤ) ℕ) :=
  (imageRelativeChain_pushout X C D A).shortComplex

/-- Genuine short exactness, with every algebraic premise discharged. -/
theorem imageRelativeMVRow_shortExact
    (X : SSet.{u}) (C D A : X.Subcomplex) :
    (imageRelativeMVRow X C D A).ShortExact := by
  let hp := imageRelativeChain_pushout X C D A
  haveI : Mono (SSetPair.chainComplexMap
      (imageRelativeMap A (inf_le_left : C ⊓ D ≤ C)) integerCoefficient.{u}) :=
    imageRelativeMap_chain_mono X (C ⊓ D) C A inf_le_left
  haveI : Mono hp.shortComplex.f := by
    have hcomp : hp.shortComplex.f ≫ biprod.fst =
        SSetPair.chainComplexMap
          (imageRelativeMap A (inf_le_left : C ⊓ D ≤ C)) integerCoefficient.{u} := by
      simp only [CommSq.shortComplex_f, biprod.lift_fst]
    haveI : Mono (hp.shortComplex.f ≫ biprod.fst) := by rw [hcomp]; infer_instance
    exact mono_of_mono _ biprod.fst
  haveI : Epi hp.shortComplex.g := hp.epi_shortComplex_g
  change hp.shortComplex.ShortExact
  exact ShortComplex.ShortExact.mk' hp.exact_shortComplex inferInstance inferInstance

/-- The actual SMALL pair for a fixed, arbitrary relative subset A. -/
def actualRelativeSmallPair (X : Type u) [TopologicalSpace X] (U V A : Set X) :
    SSetPair.{u} :=
  imageRelativePair (TopCat.toSSet.obj (TopCat.of X))
    (actualSmallSingularUnion X U V) (actualSingularImage X A)

/-- Actual image membership, proved with actual continuous subtype lifts.
This local lemma repeats the parent's private criterion without changing it. -/
private theorem singularImage_mem_iff
    (X : Type u) [TopologicalSpace X] (B : Set X)
    (n : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj (TopCat.of X)).obj n) :
    σ ∈ (actualSingularImage X B).obj n ↔
      ∀ t : SimplexCategory.toTop.{u}.obj n.unop, σ.down.hom t ∈ B := by
  change (∃ τ : (TopCat.toSSet.obj (TopCat.of ↥B)).obj n,
    (TopCat.toSSet.map (actualSubsetInclusion X B)).app n τ = σ) ↔ _
  constructor
  · rintro ⟨τ, hτ⟩ t
    have ht := congrArg
      (fun z : (TopCat.toSSet.obj (TopCat.of X)).obj n => z.down.hom t) hτ
    change ((τ.down.hom t : ↥B) : X) = σ.down.hom t at ht
    exact ht ▸ (τ.down.hom t).property
  · intro h
    let f : SimplexCategory.toTop.{u}.obj n.unop ⟶ TopCat.of ↥B :=
      TopCat.ofHom ⟨fun t => ⟨σ.down.hom t, h t⟩,
        σ.down.hom.continuous.subtype_mk h⟩
    refine ⟨ULift.up f, ?_⟩
    change ULift.up (f ≫ actualSubsetInclusion X B) = σ
    apply ULift.ext
    exact TopCat.ext (fun _ => rfl)

/-- The SMALL complex inside A maps EXACTLY onto the relative subcomplex
of the SMALL complex inside X. This works for arbitrary A, not only open A. -/
private theorem actualSmallOnA_range
    (X : Type u) [TopologicalSpace X] (U V A : Set X) :
    SSet.Subcomplex.range
      ((actualSmallSingularUnion ↥A
        (actualIntersectionInU X A U) (actualIntersectionInU X A V)).ι ≫
        TopCat.toSSet.map (actualSubsetInclusion X A)) =
      actualSmallSingularUnion X U V ⊓ actualSingularImage X A := by
  let UA : Set ↥A := actualIntersectionInU X A U
  let VA : Set ↥A := actualIntersectionInU X A V
  let SA := actualSmallSingularUnion ↥A UA VA
  let j := TopCat.toSSet.map (actualSubsetInclusion X A)
  change SSet.Subcomplex.range (SA.ι ≫ j) = _
  ext n σ
  change (∃ τ : SA.toSSet.obj n, j.app n τ.val = σ) ↔
    ((σ ∈ (actualSingularImage X U).obj n ∨
      σ ∈ (actualSingularImage X V).obj n) ∧
      σ ∈ (actualSingularImage X A).obj n)
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨?_, ⟨τ.val, hτ⟩⟩
    have hsmall : τ.val ∈ (actualSingularImage ↥A UA).obj n ∨
        τ.val ∈ (actualSingularImage ↥A VA).obj n := τ.property
    rcases hsmall with hU | hV
    · left
      apply (singularImage_mem_iff X U n σ).2
      intro t
      have ht := (singularImage_mem_iff ↥A UA n τ.val).1 hU t
      have heq := congrArg
        (fun z : (TopCat.toSSet.obj (TopCat.of X)).obj n => z.down.hom t) hτ
      change (τ.val.down.hom t).val = σ.down.hom t at heq
      change (τ.val.down.hom t).val ∈ U at ht
      rw [heq] at ht
      exact ht
    · right
      apply (singularImage_mem_iff X V n σ).2
      intro t
      have ht := (singularImage_mem_iff ↥A VA n τ.val).1 hV t
      have heq := congrArg
        (fun z : (TopCat.toSSet.obj (TopCat.of X)).obj n => z.down.hom t) hτ
      change (τ.val.down.hom t).val = σ.down.hom t at heq
      change (τ.val.down.hom t).val ∈ V at ht
      rw [heq] at ht
      exact ht
  · rintro ⟨hsmall, hA⟩
    change ∃ τA : (TopCat.toSSet.obj (TopCat.of ↥A)).obj n,
      j.app n τA = σ at hA
    obtain ⟨τA, hτA⟩ := hA
    have hτsmall : τA ∈ SA.obj n := by
      change τA ∈ (actualSingularImage ↥A UA).obj n ∨
        τA ∈ (actualSingularImage ↥A VA).obj n
      rcases hsmall with hU | hV
      · left
        apply (singularImage_mem_iff ↥A UA n τA).2
        intro t
        change (τA.down.hom t).val ∈ U
        have heq := congrArg
          (fun z : (TopCat.toSSet.obj (TopCat.of X)).obj n => z.down.hom t) hτA
        change (τA.down.hom t).val = σ.down.hom t at heq
        rw [heq]
        exact (singularImage_mem_iff X U n σ).1 hU t
      · right
        apply (singularImage_mem_iff ↥A VA n τA).2
        intro t
        change (τA.down.hom t).val ∈ V
        have heq := congrArg
          (fun z : (TopCat.toSSet.obj (TopCat.of X)).obj n => z.down.hom t) hτA
        change (τA.down.hom t).val = σ.down.hom t at heq
        rw [heq]
        exact (singularImage_mem_iff X V n σ).1 hV t
    exact ⟨⟨τA, hτsmall⟩, hτA⟩

private instance actualSubsetInclusion_mono
    (X : Type u) [TopologicalSpace X] (B : Set X) :
    Mono (actualSubsetInclusion X B) := by
  apply (TopCat.mono_iff_injective _).2
  intro x y h
  exact Subtype.ext h

/-- The actual image factor for SMALL chains in A. -/
private def actualSmallOnAFactor
    (X : Type u) [TopologicalSpace X] (U V A : Set X) :
    (actualSmallSingularUnion ↥A
      (actualIntersectionInU X A U) (actualIntersectionInU X A V)).toSSet ⟶
      (actualRelativeSmallPair X U V A).left :=
  SSet.Subcomplex.toRange
    ((actualSmallSingularUnion ↥A
      (actualIntersectionInU X A U) (actualIntersectionInU X A V)).ι ≫
      TopCat.toSSet.map (actualSubsetInclusion X A)) ≫
    (SSet.Subcomplex.eqToIso (actualSmallOnA_range X U V A)).hom

private theorem actualSmallOnAFactor_isIso
    (X : Type u) [TopologicalSpace X] (U V A : Set X) :
    IsIso (actualSmallOnAFactor X U V A) := by
  dsimp only [actualSmallOnAFactor]
  infer_instance

private theorem actualSmallOnAFactor_ι
    (X : Type u) [TopologicalSpace X] (U V A : Set X) :
    actualSmallOnAFactor X U V A ≫
        (actualSmallSingularUnion X U V ⊓ actualSingularImage X A).ι =
      (actualSmallSingularUnion ↥A
        (actualIntersectionInU X A U) (actualIntersectionInU X A V)).ι ≫
        TopCat.toSSet.map (actualSubsetInclusion X A) := by
  dsimp only [actualSmallOnAFactor]
  rw [Category.assoc]
  have heq : (SSet.Subcomplex.eqToIso (actualSmallOnA_range X U V A)).hom ≫
      (actualSmallSingularUnion X U V ⊓ actualSingularImage X A).ι =
      (SSet.Subcomplex.range
        ((actualSmallSingularUnion ↥A
          (actualIntersectionInU X A U) (actualIntersectionInU X A V)).ι ≫
          TopCat.toSSet.map (actualSubsetInclusion X A))).ι := by
    exact SSet.Subcomplex.homOfLE_ι (actualSmallOnA_range X U V A).le
  rw [heq]
  exact SSet.Subcomplex.toRange_ι _

/-- The literal map from the arbitrary-A SMALL pair to the ORIGINAL pair
(X,A). Its left component is the actual A-small inclusion through its actual
range factor, and its right component is the literal SMALL inclusion. -/
def actualRelativeSmallToFull
    (X : Type u) [TopologicalSpace X] (U V A : Set X) :
    actualRelativeSmallPair X U V A ⟶ actualSingularPair X A := by
  letI := actualSmallOnAFactor_isIso X U V A
  refine SSetPair.homMk
    (inv (actualSmallOnAFactor X U V A) ≫
      (actualSmallSingularUnion ↥A
        (actualIntersectionInU X A U) (actualIntersectionInU X A V)).ι)
    (actualSmallSingularUnion X U V).ι ?_
  apply (cancel_epi (actualSmallOnAFactor X U V A)).1
  rw [← Category.assoc, IsIso.hom_inv_id_assoc]
  change _ = actualSmallOnAFactor X U V A ≫
    (actualSmallSingularUnion X U V ⊓ actualSingularImage X A).ι
  exact (actualSmallOnAFactor_ι X U V A).symm

private def relativeChainRowMap {P Q : SSetPair.{u}} (f : P ⟶ Q) :
    P.chainComplexShortComplex integerCoefficient.{u} ⟶
      Q.chainComplexShortComplex integerCoefficient.{u} where
  τ₁ := SSet.chainComplexMap f.left integerCoefficient.{u}
  τ₂ := SSet.chainComplexMap f.right integerCoefficient.{u}
  τ₃ := SSetPair.chainComplexMap f integerCoefficient.{u}
  comm₁₂ := by
    let F := (SSet.chainComplexFunctor (ModuleCat.{u} ℤ)).obj integerCoefficient.{u}
    change F.map f.left ≫ F.map Q.hom = F.map P.hom ≫ F.map f.right
    simpa only [← Functor.map_comp, Functor.id_map] using congrArg F.map f.w
  comm₂₃ := relativeProjection_naturality f

/-- Genuine arbitrary-relative-A SMALL-to-FULL H2 comparison. The open-cover
comparison is applied on X and on its ACTUAL subspace A. Only positive H1/H2
are used; no H0 or all-degree relative comparison is asserted. -/
theorem actualRelativeSmallToFull_h2ZMap_isIso
    (X : Type u) [TopologicalSpace X] (U V A : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ) :
    IsIso (SSetPair.homologyMap (actualRelativeSmallToFull X U V A)
      integerCoefficient.{u} 2) := by
  let UA : Set ↥A := actualIntersectionInU X A U
  let VA : Set ↥A := actualIntersectionInU X A V
  have hUA : IsOpen UA := hU.preimage continuous_subtype_val
  have hVA : IsOpen VA := hV.preimage continuous_subtype_val
  have hcoverA : UA ∪ VA = Set.univ := by
    ext x
    change (x.val ∈ U ∨ x.val ∈ V) ↔ True
    have hx : x.val ∈ U ∪ V := by rw [hcover]; trivial
    exact ⟨fun _ => trivial, fun _ => hx⟩
  let f := actualRelativeSmallToFull X U V A
  let F := (SSet.chainComplexFunctor (ModuleCat.{u} ℤ)).obj integerCoefficient.{u}
  haveI : IsIso (actualSmallOnAFactor X U V A) := actualSmallOnAFactor_isIso X U V A
  have hleft : ∀ n : ℕ,
      IsIso (homologyMap (SSet.chainComplexMap f.left integerCoefficient.{u}) (n + 1)) := by
    intro n
    haveI : IsIso (homologyMap (actualSmallInclusion ↥A UA VA) (n + 1)) :=
      actualSmallInclusion_positive_homologyMap_isIso ↥A UA VA hUA hVA hcoverA n
    change IsIso (homologyMap
      (F.map (inv (actualSmallOnAFactor X U V A) ≫
        (actualSmallSingularUnion ↥A UA VA).ι)) (n + 1))
    rw [Functor.map_comp, homologyMap_comp]
    infer_instance
  have hright : ∀ n : ℕ,
      IsIso (homologyMap (SSet.chainComplexMap f.right integerCoefficient.{u}) (n + 1)) := by
    intro n
    exact actualSmallInclusion_positive_homologyMap_isIso X U V hU hV hcover n
  let φ := relativeChainRowMap f
  change IsIso (homologyMap φ.τ₃ 2)
  apply HomologicalComplex.HomologySequence.isIso_homologyMap_τ₃ φ
    ((actualRelativeSmallPair X U V A).shortExact_chainComplexShortComplex integerCoefficient.{u})
    ((actualSingularPair X A).shortExact_chainComplexShortComplex integerCoefficient.{u}) 2
  · change Epi (homologyMap (SSet.chainComplexMap f.left integerCoefficient.{u}) 2)
    haveI := hleft 1
    infer_instance
  · exact hright 1
  · intro j hj
    change j + 1 = 2 at hj
    have hj' : j = 1 := Nat.add_right_cancel (show j + 1 = 1 + 1 from hj)
    subst j
    exact hleft 0
  · intro j hj
    change j + 1 = 2 at hj
    have hj' : j = 1 := Nat.add_right_cancel (show j + 1 = 1 + 1 from hj)
    subst j
    change Mono (homologyMap (SSet.chainComplexMap f.right integerCoefficient.{u}) 1)
    haveI := hright 0
    infer_instance

private theorem pair_hom_ext_right {P Q : SSetPair.{u}} (f g : P ⟶ Q)
    (h : f.right = g.right) : f = g := by
  apply MorphismProperty.Arrow.Hom.ext
  · apply (cancel_mono Q.hom).1
    have hf : f.left ≫ Q.hom = P.hom ≫ f.right := by simpa only [Functor.id_map] using f.w
    have hg : g.left ≫ Q.hom = P.hom ≫ g.right := by simpa only [Functor.id_map] using g.w
    rw [hf, hg, h]
  · exact h

/-- The literal map of the two nested topological subset pairs. -/
def actualRelativeSubsetMap (X : Type u) [TopologicalSpace X]
    (B C A : Set X) (h : B ≤ C) :
    actualSubsetSourcePair X B A ⟶ actualSubsetSourcePair X C A :=
  SSetPair.homMk
    (TopCat.toSSet.map (TopCat.ofHom
      (⟨fun x : ↥(actualIntersectionInU X B A) =>
          ⟨⟨x.val.val, h x.val.property⟩, x.property⟩,
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
          (fun x => h x.val.property)).subtype_mk (fun x => x.property)⟩)))
    (TopCat.toSSet.map (TopCat.ofHom
      (⟨fun x : ↥B => ⟨x.val, h x.property⟩,
        continuous_subtype_val.subtype_mk (fun x => h x.property)⟩))) (by
      change TopCat.toSSet.map _ ≫
          TopCat.toSSet.map (actualSubsetInclusion ↥C (actualIntersectionInU X C A)) =
        TopCat.toSSet.map (actualSubsetInclusion ↥B (actualIntersectionInU X B A)) ≫
          TopCat.toSSet.map _
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1)

private theorem imageRelativeMap_isIso_of_eq {X : SSet.{u}}
    (C D A : X.Subcomplex) (h : C = D) :
    IsIso (imageRelativeMap A h.le) := by
  subst D
  change IsIso (𝟙 (imageRelativePair X C A))
  infer_instance

/-- Canonical actual overlap pair to the image intersection pair. The source
has the actual nested relative subspace of the literal set U intersect V. -/
private def actualOverlapToImage
    (X : Type u) [TopologicalSpace X] (U V A : Set X) :
    actualSubsetSourcePair X (U ∩ V) A ⟶
      imageRelativePair (TopCat.toSSet.obj (TopCat.of X))
        (actualSingularImage X U ⊓ actualSingularImage X V)
        (actualSingularImage X A) :=
  actualPairToImage X (U ∩ V) A ≫
    imageRelativeMap (actualSingularImage X A) (actualSingularImage_inf X U V).symm.le

private theorem actualOverlapToImage_isIso
    (X : Type u) [TopologicalSpace X] (U V A : Set X) :
    IsIso (actualOverlapToImage X U V A) := by
  haveI := actualPairToImage_isIso X (U ∩ V) A
  haveI := imageRelativeMap_isIso_of_eq
    (actualSingularImage X (U ∩ V))
    (actualSingularImage X U ⊓ actualSingularImage X V)
    (actualSingularImage X A) (actualSingularImage_inf X U V).symm
  dsimp only [actualOverlapToImage]
  infer_instance

private theorem overlap_image_square_left
    (X : Type u) [TopologicalSpace X] (U V A : Set X) :
    actualOverlapToImage X U V A ≫
        imageRelativeMap (actualSingularImage X A) (inf_le_left :
          actualSingularImage X U ⊓ actualSingularImage X V ≤ actualSingularImage X U) =
      actualRelativeSubsetMap X (U ∩ V) U A Set.inter_subset_left ≫
        actualPairToImage X U A := by
  apply pair_hom_ext_right
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro σ
  apply Subtype.ext
  apply ULift.ext
  exact TopCat.ext (fun _ => rfl)

private theorem overlap_image_square_right
    (X : Type u) [TopologicalSpace X] (U V A : Set X) :
    actualOverlapToImage X U V A ≫
        imageRelativeMap (actualSingularImage X A) (inf_le_right :
          actualSingularImage X U ⊓ actualSingularImage X V ≤ actualSingularImage X V) =
      actualRelativeSubsetMap X (U ∩ V) V A Set.inter_subset_right ≫
        actualPairToImage X V A := by
  apply pair_hom_ext_right
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro σ
  apply Subtype.ext
  apply ULift.ext
  exact TopCat.ext (fun _ => rfl)

private theorem image_small_full_factor_left
    (X : Type u) [TopologicalSpace X] (U V A : Set X) :
    actualPairToImage X U A ≫
        imageRelativeMap (actualSingularImage X A) (le_sup_left :
          actualSingularImage X U ≤ actualSmallSingularUnion X U V) ≫
        actualRelativeSmallToFull X U V A = actualSubsetPairMap X U A := by
  apply pair_hom_ext_right
  change (actualSingularImageFactor X U ≫
      SSet.Subcomplex.homOfLE le_sup_left) ≫
      (actualSmallSingularUnion X U V).ι =
    TopCat.toSSet.map (actualSubsetInclusion X U)
  dsimp only [actualSmallSingularUnion]
  rw [Category.assoc, SSet.Subcomplex.homOfLE_ι]
  exact SSet.Subcomplex.toRange_ι _

private theorem image_small_full_factor_right
    (X : Type u) [TopologicalSpace X] (U V A : Set X) :
    actualPairToImage X V A ≫
        imageRelativeMap (actualSingularImage X A) (le_sup_right :
          actualSingularImage X V ≤ actualSmallSingularUnion X U V) ≫
        actualRelativeSmallToFull X U V A = actualSubsetPairMap X V A := by
  apply pair_hom_ext_right
  change (actualSingularImageFactor X V ≫
      SSet.Subcomplex.homOfLE le_sup_right) ≫
      (actualSmallSingularUnion X U V).ι =
    TopCat.toSSet.map (actualSubsetInclusion X V)
  dsimp only [actualSmallSingularUnion]
  rw [Category.assoc, SSet.Subcomplex.homOfLE_ι]
  exact SSet.Subcomplex.toRange_ι _

/-- The actual signed inclusion map Hn(U intersect V,A) to Hn(U,A) direct-sum
Hn(V,A). All three objects use the actual nested topological subspaces. -/
def actualRelativeMVFirst (X : Type u) [TopologicalSpace X]
    (U V A : Set X) (n : ℕ) :
    (actualSubsetSourcePair X (U ∩ V) A).homology integerCoefficient.{u} n ⟶
      (actualSubsetSourcePair X U A).homology integerCoefficient.{u} n ⊞
        (actualSubsetSourcePair X V A).homology integerCoefficient.{u} n :=
  biprod.lift
    (SSetPair.homologyMap
      (actualRelativeSubsetMap X (U ∩ V) U A Set.inter_subset_left)
      integerCoefficient.{u} n)
    (-SSetPair.homologyMap
      (actualRelativeSubsetMap X (U ∩ V) V A Set.inter_subset_right)
      integerCoefficient.{u} n)

/-- The actual sum of literal subset inclusions to ORIGINAL Hn(X,A). -/
def actualRelativeMVSecond (X : Type u) [TopologicalSpace X]
    (U V A : Set X) (n : ℕ) :
    (actualSubsetSourcePair X U A).homology integerCoefficient.{u} n ⊞
        (actualSubsetSourcePair X V A).homology integerCoefficient.{u} n ⟶
      (actualSingularPair X A).homology integerCoefficient.{u} n :=
  biprod.desc (SSetPair.homologyMap (actualSubsetPairMap X U A) integerCoefficient.{u} n)
    (SSetPair.homologyMap (actualSubsetPairMap X V A) integerCoefficient.{u} n)

private def actualMVRow (X : Type u) [TopologicalSpace X] (U V A : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} ℤ) ℕ) :=
  imageRelativeMVRow (TopCat.toSSet.obj (TopCat.of X))
    (actualSingularImage X U) (actualSingularImage X V) (actualSingularImage X A)

private theorem actualMVRow_shortExact
    (X : Type u) [TopologicalSpace X] (U V A : Set X) :
    (actualMVRow X U V A).ShortExact :=
  imageRelativeMVRow_shortExact (TopCat.toSSet.obj (TopCat.of X))
    (actualSingularImage X U) (actualSingularImage X V) (actualSingularImage X A)

private def actualOverlapHomologyIso
    (X : Type u) [TopologicalSpace X] (U V A : Set X) (n : ℕ) :
    (actualSubsetSourcePair X (U ∩ V) A).homology integerCoefficient.{u} n ≅
      (actualMVRow X U V A).X₁.homology n := by
  haveI := actualOverlapToImage_isIso X U V A
  exact asIso (SSetPair.homologyMap (actualOverlapToImage X U V A) integerCoefficient.{u} n)

private def actualLocalHomologyIso
    (X : Type u) [TopologicalSpace X] (B A : Set X) (n : ℕ) :
    (actualSubsetSourcePair X B A).homology integerCoefficient.{u} n ≅
      (imageRelativePair (TopCat.toSSet.obj (TopCat.of X))
        (actualSingularImage X B) (actualSingularImage X A)).homology
          integerCoefficient.{u} n := by
  haveI := actualPairToImage_isIso X B A
  exact asIso (SSetPair.homologyMap (actualPairToImage X B A) integerCoefficient.{u} n)

private instance homology_preservesBinaryBiproducts (n : ℕ) :
    PreservesBinaryBiproducts
      (homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) n) :=
  preservesBinaryBiproducts_of_preservesBiproducts _

private def actualMiddleHomologyIso
    (X : Type u) [TopologicalSpace X] (U V A : Set X) (n : ℕ) :
    (actualSubsetSourcePair X U A).homology integerCoefficient.{u} n ⊞
        (actualSubsetSourcePair X V A).homology integerCoefficient.{u} n ≅
      (actualMVRow X U V A).X₂.homology n :=
  biprod.mapIso (actualLocalHomologyIso X U A n) (actualLocalHomologyIso X V A n) ≪≫
    ((homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) n).mapBiprod ((imageRelativePair (TopCat.toSSet.obj (TopCat.of X)) (actualSingularImage X U) (actualSingularImage X A)).chainComplex integerCoefficient.{u}) ((imageRelativePair (TopCat.toSSet.obj (TopCat.of X)) (actualSingularImage X V) (actualSingularImage X A)).chainComplex integerCoefficient.{u})).symm

private theorem actual_first_commutes
    (X : Type u) [TopologicalSpace X] (U V A : Set X) (n : ℕ) :
    (actualOverlapHomologyIso X U V A n).hom ≫
        homologyMap (actualMVRow X U V A).f n =
      actualRelativeMVFirst X U V A n ≫ (actualMiddleHomologyIso X U V A n).hom := by
  let H := homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) n
  apply (cancel_mono (H.mapBiprod ((imageRelativePair (TopCat.toSSet.obj (TopCat.of X)) (actualSingularImage X U) (actualSingularImage X A)).chainComplex integerCoefficient.{u}) ((imageRelativePair (TopCat.toSSet.obj (TopCat.of X)) (actualSingularImage X V) (actualSingularImage X A)).chainComplex integerCoefficient.{u})).hom).1
  simp only [Category.assoc]
  change SSetPair.homologyMap (actualOverlapToImage X U V A) integerCoefficient.{u} n ≫
      (H.map (biprod.lift _ (-_)) ≫ (H.mapBiprod ((imageRelativePair (TopCat.toSSet.obj (TopCat.of X)) (actualSingularImage X U) (actualSingularImage X A)).chainComplex integerCoefficient.{u}) ((imageRelativePair (TopCat.toSSet.obj (TopCat.of X)) (actualSingularImage X V) (actualSingularImage X A)).chainComplex integerCoefficient.{u})).hom) = _
  rw [biprod.map_lift_mapBiprod]
  apply biprod.hom_ext
  · simp only [H, Category.assoc, biprod.lift_fst, biprod.lift_fst_assoc, actualRelativeMVFirst,
      actualMiddleHomologyIso, Iso.trans_hom, Iso.symm_hom,
      Iso.inv_hom_id_assoc, biprod.mapIso_hom, biprod.map_fst,
      actualLocalHomologyIso, asIso_hom]
    erw [biprod.map_fst, biprod.lift_fst_assoc]
    change SSetPair.homologyMap (actualOverlapToImage X U V A) integerCoefficient.{u} n ≫
        SSetPair.homologyMap (imageRelativeMap (actualSingularImage X A)
          (inf_le_left : actualSingularImage X U ⊓ actualSingularImage X V ≤
            actualSingularImage X U)) integerCoefficient.{u} n =
      SSetPair.homologyMap (actualRelativeSubsetMap X (U ∩ V) U A Set.inter_subset_left)
        integerCoefficient.{u} n ≫
        SSetPair.homologyMap (actualPairToImage X U A) integerCoefficient.{u} n
    rw [← SSetPair.homologyMap_comp, overlap_image_square_left,
      SSetPair.homologyMap_comp]
  · simp only [H, Category.assoc, biprod.lift_snd, biprod.lift_snd_assoc, actualRelativeMVFirst,
      actualMiddleHomologyIso, Iso.trans_hom, Iso.symm_hom,
      Iso.inv_hom_id_assoc, biprod.mapIso_hom, biprod.map_snd,
      actualLocalHomologyIso, asIso_hom, Functor.map_neg,
      Preadditive.comp_neg, Preadditive.neg_comp]
    erw [biprod.map_snd, biprod.lift_snd_assoc]
    simp only [Preadditive.neg_comp]
    change -(SSetPair.homologyMap (actualOverlapToImage X U V A) integerCoefficient.{u} n ≫
        SSetPair.homologyMap (imageRelativeMap (actualSingularImage X A)
          (inf_le_right : actualSingularImage X U ⊓ actualSingularImage X V ≤
            actualSingularImage X V)) integerCoefficient.{u} n) =
      -(SSetPair.homologyMap (actualRelativeSubsetMap X (U ∩ V) V A Set.inter_subset_right)
        integerCoefficient.{u} n ≫
        SSetPair.homologyMap (actualPairToImage X V A) integerCoefficient.{u} n)
    rw [← SSetPair.homologyMap_comp, overlap_image_square_right,
      SSetPair.homologyMap_comp]

private theorem actual_second_commutes
    (X : Type u) [TopologicalSpace X] (U V A : Set X) (n : ℕ) :
    (actualMiddleHomologyIso X U V A n).hom ≫
        homologyMap (actualMVRow X U V A).g n ≫
        SSetPair.homologyMap (actualRelativeSmallToFull X U V A)
          integerCoefficient.{u} n = actualRelativeMVSecond X U V A n := by
  let H := homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) n
  change (biprod.mapIso (actualLocalHomologyIso X U A n)
      (actualLocalHomologyIso X V A n)).hom ≫
      ((H.mapBiprod ((imageRelativePair (TopCat.toSSet.obj (TopCat.of X)) (actualSingularImage X U) (actualSingularImage X A)).chainComplex integerCoefficient.{u}) ((imageRelativePair (TopCat.toSSet.obj (TopCat.of X)) (actualSingularImage X V) (actualSingularImage X A)).chainComplex integerCoefficient.{u})).inv ≫ H.map (biprod.desc _ _)) ≫ _ = _
  rw [biprod.mapBiprod_inv_map_desc]
  apply biprod.hom_ext'
  · simp only [H, biprod.mapIso_hom, biprod.inl_map_assoc,
      biprod.inl_desc_assoc, biprod.inl_desc, actualLocalHomologyIso, asIso_hom,
      actualRelativeMVSecond]
    change SSetPair.homologyMap (actualPairToImage X U A) integerCoefficient.{u} n ≫
        SSetPair.homologyMap (imageRelativeMap (actualSingularImage X A)
          (le_sup_left : actualSingularImage X U ≤ actualSmallSingularUnion X U V))
          integerCoefficient.{u} n ≫
        SSetPair.homologyMap (actualRelativeSmallToFull X U V A) integerCoefficient.{u} n =
      SSetPair.homologyMap (actualSubsetPairMap X U A) integerCoefficient.{u} n
    rw [← SSetPair.homologyMap_comp, ← SSetPair.homologyMap_comp,
      image_small_full_factor_left]
  · simp only [H, biprod.mapIso_hom, biprod.inr_map_assoc,
      biprod.inr_desc_assoc, biprod.inr_desc, actualLocalHomologyIso, asIso_hom,
      actualRelativeMVSecond]
    change SSetPair.homologyMap (actualPairToImage X V A) integerCoefficient.{u} n ≫
        SSetPair.homologyMap (imageRelativeMap (actualSingularImage X A)
          (le_sup_right : actualSingularImage X V ≤ actualSmallSingularUnion X U V))
          integerCoefficient.{u} n ≫
        SSetPair.homologyMap (actualRelativeSmallToFull X U V A) integerCoefficient.{u} n =
      SSetPair.homologyMap (actualSubsetPairMap X V A) integerCoefficient.{u} n
    rw [← SSetPair.homologyMap_comp, ← SSetPair.homologyMap_comp,
      image_small_full_factor_right]

/-- The actual Mayer--Vietoris boundary. It is DERIVED from the standard
short-exact-chain LES, transported by the proved actual relative H2 comparison
and actual overlap image iso. It is not a supplied connecting provider. -/
def actualRelativeMVBoundary
    (X : Type u) [TopologicalSpace X] (U V A : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ) :
    (actualSingularPair X A).homology integerCoefficient.{u} 2 ⟶
      (actualSubsetSourcePair X (U ∩ V) A).homology integerCoefficient.{u} 1 := by
  haveI := actualRelativeSmallToFull_h2ZMap_isIso X U V A hU hV hcover
  exact inv (SSetPair.homologyMap (actualRelativeSmallToFull X U V A)
      integerCoefficient.{u} 2) ≫
    (actualMVRow_shortExact X U V A).δ 2 1 (by rfl) ≫
    (actualOverlapHomologyIso X U V A 1).inv

/-- Exactness is transported only through actual isomorphisms of the three
objects; this generic algebra lemma creates no Mayer--Vietoris hypothesis. -/
private theorem exact_range_transfer
    (S : ShortComplex (ModuleCat.{u} ℤ)) (hS : S.Exact)
    (P Q R : ModuleCat.{u} ℤ) (eP : P ≅ S.X₁) (eQ : Q ≅ S.X₂) (eR : R ≅ S.X₃)
    (f : P ⟶ Q) (g : Q ⟶ R)
    (hf : eP.hom ≫ S.f = f ≫ eQ.hom)
    (hg : eQ.hom ≫ S.g = g ≫ eR.hom) :
    f ≫ g = 0 ∧ LinearMap.range f.hom = LinearMap.ker g.hom := by
  have hzero : f ≫ g = 0 := by
    apply (cancel_mono eR.hom).1
    rw [Category.assoc, ← hg, ← Category.assoc, ← hf, Category.assoc, S.zero,
      comp_zero, zero_comp]
  let T := ShortComplex.mk f g hzero
  let e : T ≅ S := ShortComplex.isoMk eP eQ eR hf hg
  exact ⟨hzero, (ShortComplex.exact_of_iso e.symm hS).moduleCat_range_eq_ker⟩

/-- ACTUAL relative Mayer--Vietoris H2 segment for TWO actual open sets
covering X and an arbitrary relative subset A. The displayed maps are the
literal inclusion maps with the explicit (i,-j) sign and the derived boundary.
No excision, exactness, pushout, H0, or desired functional is an input. -/
theorem actual_relative_mayer_vietoris_h2_exact
    (X : Type u) [TopologicalSpace X] (U V A : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ) :
    (actualRelativeMVFirst X U V A 2 ≫ actualRelativeMVSecond X U V A 2 = 0) ∧
    (LinearMap.range (actualRelativeMVFirst X U V A 2).hom =
      LinearMap.ker (actualRelativeMVSecond X U V A 2).hom) ∧
    (actualRelativeMVSecond X U V A 2 ≫
      actualRelativeMVBoundary X U V A hU hV hcover = 0) ∧
    (LinearMap.range (actualRelativeMVSecond X U V A 2).hom =
      LinearMap.ker (actualRelativeMVBoundary X U V A hU hV hcover).hom) := by
  haveI := actualRelativeSmallToFull_h2ZMap_isIso X U V A hU hV hcover
  let eT := asIso (SSetPair.homologyMap (actualRelativeSmallToFull X U V A)
    integerCoefficient.{u} 2)
  let S := actualMVRow X U V A
  let hS := actualMVRow_shortExact X U V A
  have hsecond : (actualMiddleHomologyIso X U V A 2).hom ≫
      homologyMap S.g 2 = actualRelativeMVSecond X U V A 2 ≫ eT.inv := by
    apply (cancel_mono eT.hom).1
    simpa only [S, eT, asIso_hom, asIso_inv, Category.assoc, IsIso.inv_hom_id, Category.comp_id] using
      actual_second_commutes X U V A 2
  have hmid := exact_range_transfer
    (ShortComplex.mk (homologyMap S.f 2) (homologyMap S.g 2)
      (by rw [← homologyMap_comp, S.zero, homologyMap_zero]))
    (hS.homology_exact₂ 2) _ _ _
    (actualOverlapHomologyIso X U V A 2)
    (actualMiddleHomologyIso X U V A 2) eT.symm
    (actualRelativeMVFirst X U V A 2) (actualRelativeMVSecond X U V A 2)
    (actual_first_commutes X U V A 2) hsecond
  have hboundary : eT.inv ≫ hS.δ 2 1 (by rfl) =
      actualRelativeMVBoundary X U V A hU hV hcover ≫
        (actualOverlapHomologyIso X U V A 1).hom := by
    simp only [actualRelativeMVBoundary, eT, S, hS, asIso_inv, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have htarget := exact_range_transfer
    (ShortComplex.mk (homologyMap S.g 2) (hS.δ 2 1 (by rfl))
      (hS.comp_δ 2 1 (by rfl))) (hS.homology_exact₃ 2 1 (by rfl)) _ _ _
    (actualMiddleHomologyIso X U V A 2) eT.symm
    (actualOverlapHomologyIso X U V A 1)
    (actualRelativeMVSecond X U V A 2)
    (actualRelativeMVBoundary X U V A hU hV hcover) hsecond hboundary
  exact ⟨hmid.1, hmid.2, htarget.1, htarget.2⟩


/-- Exact full type of actual DATA. This is a guard, not a mathematical result. -/
theorem native_data_full_type_00 :
    ((@imageRelativePair.{u} : ∀ (X : SSet.{u}) (C A : X.Subcomplex), SSetPair.{u}) =
      @imageRelativePair.{u}) := rfl

/-- Exact full type of actual DATA. This is a guard, not a mathematical result. -/
theorem native_data_full_type_01 :
    ((@imageRelativeMap.{u} : ∀ {X : SSet.{u}} {C D : X.Subcomplex}
      (A : X.Subcomplex) (h : C ≤ D),
      imageRelativePair X C A ⟶ imageRelativePair X D A) = @imageRelativeMap.{u}) := rfl

/-- Exact full type of actual DATA. This is a guard, not a mathematical result. -/
theorem native_data_full_type_02 :
    ((@imageRelativeMVRow.{u} : ∀ (X : SSet.{u}) (C D A : X.Subcomplex),
      ShortComplex (ChainComplex (ModuleCat.{u} ℤ) ℕ)) = @imageRelativeMVRow.{u}) := rfl

/-- Exact full type of actual DATA. This is a guard, not a mathematical result. -/
theorem native_data_full_type_03 :
    ((@actualRelativeSmallPair.{u} : ∀ (X : Type u) [TopologicalSpace X]
      (U V A : Set X), SSetPair.{u}) = @actualRelativeSmallPair.{u}) := rfl

/-- Exact full type of actual DATA. This is a guard, not a mathematical result. -/
theorem native_data_full_type_04 :
    ((@actualRelativeSmallToFull.{u} : ∀ (X : Type u) [TopologicalSpace X]
      (U V A : Set X), actualRelativeSmallPair X U V A ⟶ actualSingularPair X A) =
      @actualRelativeSmallToFull.{u}) := rfl

/-- Exact full type of actual DATA. This is a guard, not a mathematical result. -/
theorem native_data_full_type_05 :
    ((@actualRelativeSubsetMap.{u} : ∀ (X : Type u) [TopologicalSpace X]
      (B C A : Set X) (h : B ≤ C),
      actualSubsetSourcePair X B A ⟶ actualSubsetSourcePair X C A) =
      @actualRelativeSubsetMap.{u}) := rfl

/-- Exact full type of actual DATA. This is a guard, not a mathematical result. -/
theorem native_data_full_type_06 :
    ((@actualRelativeMVFirst.{u} : ∀ (X : Type u) [TopologicalSpace X]
      (U V A : Set X) (n : ℕ),
      (actualSubsetSourcePair X (U ∩ V) A).homology integerCoefficient.{u} n ⟶
        (actualSubsetSourcePair X U A).homology integerCoefficient.{u} n ⊞
          (actualSubsetSourcePair X V A).homology integerCoefficient.{u} n) =
      @actualRelativeMVFirst.{u}) := rfl

/-- Exact full type of actual DATA. This is a guard, not a mathematical result. -/
theorem native_data_full_type_07 :
    ((@actualRelativeMVSecond.{u} : ∀ (X : Type u) [TopologicalSpace X]
      (U V A : Set X) (n : ℕ),
      (actualSubsetSourcePair X U A).homology integerCoefficient.{u} n ⊞
          (actualSubsetSourcePair X V A).homology integerCoefficient.{u} n ⟶
        (actualSingularPair X A).homology integerCoefficient.{u} n) =
      @actualRelativeMVSecond.{u}) := rfl

/-- Exact full type of actual DATA. This is a guard, not a mathematical result. -/
theorem native_data_full_type_08 :
    ((@actualRelativeMVBoundary.{u} : ∀ (X : Type u) [TopologicalSpace X]
      (U V A : Set X) (hU : IsOpen U) (hV : IsOpen V)
      (hcover : U ∪ V = Set.univ),
      (actualSingularPair X A).homology integerCoefficient.{u} 2 ⟶
        (actualSubsetSourcePair X (U ∩ V) A).homology integerCoefficient.{u} 1) =
      @actualRelativeMVBoundary.{u}) := rfl

end KnotHolonomy.ProofExecution20261021.Task0304ActualRelativeMayerVietoris