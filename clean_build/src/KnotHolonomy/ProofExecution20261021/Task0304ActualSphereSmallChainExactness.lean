import KnotHolonomy.ProofExecution20261021.Task0304ActualSingularCup11
import KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair
import KnotHolonomy.Unknotting.SphereChart
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Prod
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.AlgebraicTopology.SingularSet

/-! M566 SOURCE ONLY. SAME rational singular chain model and coefficient.
The full original-chain/Finsupp conjugacy and actual overlap kernel proof are
developed here. No abstract intersection/exactness provider is assumed.
No native/import/printer/probe/tests/registration or kernel claim. -/
noncomputable section
open CategoryTheory AlgebraicTopology Convexity
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Geometry.SurfaceGenusUniverse
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularCup11
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair
open KnotHolonomy.Unknotting
open scoped Simplicial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u

namespace M566SmallChainIntersection

/- BEGIN necessary exact M562 declarations; original M562 remains immutable. -/
private abbrev actualChainFunctorQ :
    TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient.{u}

private def actualChainInclusion
    (X : Type u) [TopologicalSpace X] (U : Set X) :
    actualChains ↥U ⟶ actualChains X :=
  actualChainFunctorQ.map (actualSubsetInclusion X U)

private def actualSmallChains
    (X : Type u) [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    Submodule ℚ ((actualChains X).X n) :=
  LinearMap.range ((actualChainInclusion X U).f n).hom ⊔
    LinearMap.range ((actualChainInclusion X V).f n).hom

private def actualSmallSum
    (X : Type u) [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    (actualChains ↥U).X n × (actualChains ↥V).X n →ₗ[ℚ]
      actualSmallChains X U V n :=
  LinearMap.codRestrict (actualSmallChains X U V n)
    (((actualChainInclusion X U).f n).hom.coprod
      ((actualChainInclusion X V).f n).hom)
    (fun z => Submodule.mem_sup.mpr
      ⟨((actualChainInclusion X U).f n).hom z.1,⟨z.1,rfl⟩,
        ((actualChainInclusion X V).f n).hom z.2,⟨z.2,rfl⟩,rfl⟩)

private def actualSubsetToSubset (X : Type u) [TopologicalSpace X]
    (A B : Set X) (h : A ⊆ B) : TopCat.of ↥A ⟶ TopCat.of ↥B :=
  TopCat.ofHom ⟨fun x => ⟨x.val,h x.property⟩,
    continuous_subtype_val.subtype_mk (fun x => h x.property)⟩

private theorem actualChain_nested_comp
    (X : Type u) [TopologicalSpace X] (A B : Set X) (h : A ⊆ B) :
    actualChainFunctorQ.map (actualSubsetToSubset X A B h) ≫
        actualChainInclusion X B = actualChainInclusion X A := by
  change actualChainFunctorQ.map (actualSubsetToSubset X A B h) ≫
    actualChainFunctorQ.map (actualSubsetInclusion X B) =
      actualChainFunctorQ.map (actualSubsetInclusion X A)
  rw [← actualChainFunctorQ.map_comp]
  congr 1

private def actualOverlapDifference
    (X : Type u) [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    (actualChains ↥(U ∩ V)).X n →ₗ[ℚ]
      (actualChains ↥U).X n × (actualChains ↥V).X n :=
  (((actualChainFunctorQ.map
      (actualSubsetToSubset X (U ∩ V) U (fun _ hx => hx.1))).f n).hom).prod
    (-((actualChainFunctorQ.map
      (actualSubsetToSubset X (U ∩ V) V (fun _ hx => hx.2))).f n).hom)

private theorem actualSmallSum_overlapDifference_zero
    (X : Type u) [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    (actualSmallSum X U V n).comp (actualOverlapDifference X U V n) = 0 := by
  apply LinearMap.ext
  intro a
  have hU : ((actualChainInclusion X U).f n).hom
      (((actualChainFunctorQ.map
        (actualSubsetToSubset X (U ∩ V) U (fun _ hx => hx.1))).f n).hom a) =
      ((actualChainInclusion X (U ∩ V)).f n).hom a := by
    exact congrArg
      (fun f : actualChains ↥(U ∩ V) ⟶ actualChains X => (f.f n).hom a)
      (actualChain_nested_comp X (U ∩ V) U (fun _ hx => hx.1))
  have hV : ((actualChainInclusion X V).f n).hom
      (((actualChainFunctorQ.map
        (actualSubsetToSubset X (U ∩ V) V (fun _ hx => hx.2))).f n).hom a) =
      ((actualChainInclusion X (U ∩ V)).f n).hom a := by
    exact congrArg
      (fun f : actualChains ↥(U ∩ V) ⟶ actualChains X => (f.f n).hom a)
      (actualChain_nested_comp X (U ∩ V) V (fun _ hx => hx.2))
  apply Subtype.ext
  change ((actualChainInclusion X U).f n).hom
      (((actualChainFunctorQ.map
        (actualSubsetToSubset X (U ∩ V) U (fun _ hx => hx.1))).f n).hom a) +
    ((actualChainInclusion X V).f n).hom
      (-(((actualChainFunctorQ.map
        (actualSubsetToSubset X (U ∩ V) V (fun _ hx => hx.2))).f n).hom a)) = 0
  rw [map_neg,hU,hV,add_neg_cancel]

/- END selected M562 declarations. -/

/-- These are degreewise coordinates on the SAME actual chain object.
The coefficient equivalence is the canonical rationalCoefficient.u→Q map. -/
private def degreeCoordinates (X : Type u) [TopologicalSpace X] (n : ℕ) :
    (actualChains X).X n ≃ₗ[ℚ] ((actualSingularSet X) _⦋n⦌ →₀ ℚ) :=
  (chainFinsuppIso X n).toLinearEquiv.trans
    (Finsupp.mapRange.linearEquiv rationalCoefficientLinearEquiv.{u})

private theorem degreeCoordinates_coefficient
    (X : Type u) [TopologicalSpace X] {n : ℕ}
    (sigma : (actualSingularSet X) _⦋n⦌) (r : rationalCoefficient.{u}) :
    degreeCoordinates X n
      (((actualSingularSet X).ιChainComplex (R := rationalCoefficient.{u}) sigma).hom r) =
        Finsupp.single sigma (rationalCoefficientLinearEquiv r) := by
  classical
  have hi : (chainFinsuppIso X n).hom.hom
      (((actualSingularSet X).ιChainComplex (R := rationalCoefficient.{u}) sigma).hom r) =
        Finsupp.single sigma r := by
    have h := congrArg
      (fun k : rationalCoefficient.{u} ⟶
        ModuleCat.of ℚ ((actualSingularSet X) _⦋n⦌ →₀ rationalCoefficient.{u}) => k.hom r)
      (singularι_chainFinsuppIso X sigma)
    exact h
  change Finsupp.mapRange (fun q : rationalCoefficient.{u} => q.down) (by rfl)
    ((chainFinsuppIso X n).hom.hom
      (((actualSingularSet X).ιChainComplex (R := rationalCoefficient.{u}) sigma).hom r)) = _
  rw [hi]
  simp [rationalCoefficientLinearEquiv]

private theorem degreeCoordinates_unit
    (X : Type u) [TopologicalSpace X] {n : ℕ}
    (sigma : (actualSingularSet X) _⦋n⦌) :
    degreeCoordinates X n (simplexChain X sigma) = Finsupp.single sigma 1 := by
  have h := degreeCoordinates_coefficient X sigma (ULift.up (1 : ℚ))
  have hunit : rationalCoefficientLinearEquiv.{u} (ULift.up (1 : ℚ)) = 1 := rfl
  rw [hunit] at h
  exact h

private theorem degreeCoordinates_symm_single
    (X : Type u) [TopologicalSpace X] (n : ℕ)
    (sigma : (actualSingularSet X) _⦋n⦌) (q : ℚ) :
    (degreeCoordinates X n).symm (Finsupp.single sigma q) = q • simplexChain X sigma := by
  apply (degreeCoordinates X n).injective
  rw [LinearEquiv.apply_symm_apply,map_smul,degreeCoordinates_unit]
  simp

private theorem actualSimplexChain_map
    (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) {n : ℕ} (sigma : (actualSingularSet X) _⦋n⦌) :
    ((((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient.{u}).map
      (TopCat.ofHom f)).f n).hom (simplexChain X sigma) =
        simplexChain Y ((TopCat.toSSet.map (TopCat.ofHom f)).app _ sigma) := by
  have h := congrArg
    (fun k : rationalCoefficient.{u} ⟶ (actualChains Y).X n => k.hom (ULift.up (1 : ℚ)))
    (SSet.ι_chainComplexMap_f (actualSingularSet X) (actualSingularSet Y)
      (TopCat.toSSet.map (TopCat.ofHom f)) rationalCoefficient.{u} sigma)
  exact h

/-- Full degree n naturality: the actual chain map is conjugated to the
literal Finsupp.mapDomain, not replaced by an abstract free-chain model. -/
private theorem degreeCoordinates_map
    (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (n : ℕ) (z : (actualChains X).X n) :
    degreeCoordinates Y n
        (((actualChainFunctorQ.map (TopCat.ofHom f)).f n).hom z) =
      Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom f)).app _)
        (degreeCoordinates X n z) := by
  classical
  let F := actualChainFunctorQ.map (TopCat.ofHom f)
  let k := (TopCat.toSSet.map (TopCat.ofHom f)).app (Opposite.op ⦋n⦌)
  have hL :
      (degreeCoordinates Y n).toLinearMap.comp
          ((F.f n).hom.comp (degreeCoordinates X n).symm.toLinearMap) =
        Finsupp.lmapDomain ℚ ℚ k := by
    apply Finsupp.lhom_ext
    intro sigma q
    change degreeCoordinates Y n
      ((F.f n).hom ((degreeCoordinates X n).symm (Finsupp.single sigma q))) =
        Finsupp.mapDomain k (Finsupp.single sigma q)
    rw [degreeCoordinates_symm_single,map_smul,actualSimplexChain_map,
      map_smul,degreeCoordinates_unit]
    simp only [Finsupp.mapDomain_single,Finsupp.smul_single,smul_eq_mul,mul_one]
    rfl
  have hz := LinearMap.congr_fun hL (degreeCoordinates X n z)
  change degreeCoordinates Y n
      ((F.f n).hom ((degreeCoordinates X n).symm (degreeCoordinates X n z))) =
    Finsupp.mapDomain k (degreeCoordinates X n z) at hz
  rw [LinearEquiv.symm_apply_apply] at hz
  exact hz

/- Append-ready private helper. Requires the existing environment to expose
   Mathlib.Data.Finsupp.Basic,
   Mathlib.LinearAlgebra.Finsupp.Defs, and
   Mathlib.Algebra.Module.Submodule.Range.
   Source-only candidate: not elaborated in this child task. -/

private theorem finsupp_lmapDomain_range_inf_of_range_inter
    {α β γ δ : Type*}
    (f : α → γ) (g : β → γ) (h : δ → γ)
    (hf : Function.Injective f)
    (hg : Function.Injective g)
    (hh : Function.Injective h)
    (hRange : Set.range h = Set.range f ∩ Set.range g) :
    LinearMap.range (Finsupp.lmapDomain ℚ ℚ h) =
      LinearMap.range (Finsupp.lmapDomain ℚ ℚ f) ⊓
        LinearMap.range (Finsupp.lmapDomain ℚ ℚ g) := by
  classical
  ext x
  change
    x ∈ Set.range (Finsupp.mapDomain h) ↔
      x ∈ Set.range (Finsupp.mapDomain f) ∧
        x ∈ Set.range (Finsupp.mapDomain g)
  rw [Finsupp.mem_range_mapDomain_iff (f := h) hh x,
    Finsupp.mem_range_mapDomain_iff (f := f) hf x,
    Finsupp.mem_range_mapDomain_iff (f := g) hg x]
  constructor
  · intro hx
    constructor
    · intro c hcf
      apply hx c
      intro hch
      rw [hRange] at hch
      exact hcf hch.1
    · intro c hcg
      apply hx c
      intro hch
      rw [hRange] at hch
      exact hcg hch.2
  · rintro ⟨hxf, hxg⟩ c hch
    by_cases hcf : c ∈ Set.range f
    · apply hxg c
      intro hcg
      apply hch
      rw [hRange]
      exact ⟨hcf, hcg⟩
    · exact hxf c hcf


/-! Append in the owner's existing noncomputable section and namespace.
Existing universe u and opens CategoryTheory Convexity are required.
The generic index n : SimplexCategory.op is instantiated at op[nat-degree]. -/
private abbrev actualSimplexSubsetMap
    (X : Type u) [TopologicalSpace X] (U : Set X) (n : SimplexCategoryᵒᵖ) :
    (TopCat.toSSet.obj (TopCat.of ↥U)).obj n →
      (TopCat.toSSet.obj (TopCat.of X)).obj n :=
  (TopCat.toSSet.map
    (KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSubsetInclusion X U)).app n

private theorem actualSimplexSubsetMap_eval
    (X : Type u) [TopologicalSpace X] (U : Set X) (n : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj (TopCat.of ↥U)).obj n)
    (t : StdSimplex ℝ (Fin (n.unop.len + 1))) :
    (TopCat.toSSetObjEquiv (TopCat.of X) n) (actualSimplexSubsetMap X U n σ) t =
      ((TopCat.toSSetObjEquiv (TopCat.of ↥U) n) σ t).val := rfl

private theorem actualSimplexSubsetMap_range_iff
    (X : Type u) [TopologicalSpace X] (U : Set X) (n : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj (TopCat.of X)).obj n) :
    σ ∈ Set.range (actualSimplexSubsetMap X U n) ↔
      ∀ t : StdSimplex ℝ (Fin (n.unop.len + 1)),
        (TopCat.toSSetObjEquiv (TopCat.of X) n) σ t ∈ U := by
  constructor
  · rintro ⟨τ,rfl⟩ t
    rw [actualSimplexSubsetMap_eval]
    exact ((TopCat.toSSetObjEquiv (TopCat.of ↥U) n) τ t).property
  · intro hσ
    let τc : C(StdSimplex ℝ (Fin (n.unop.len + 1)), ↥U) :=
      ⟨fun t => ⟨(TopCat.toSSetObjEquiv (TopCat.of X) n) σ t,hσ t⟩,
        ((TopCat.toSSetObjEquiv (TopCat.of X) n) σ).continuous.subtype_mk hσ⟩
    let τ : (TopCat.toSSet.obj (TopCat.of ↥U)).obj n :=
      (TopCat.toSSetObjEquiv (TopCat.of ↥U) n).symm τc
    refine ⟨τ,?_⟩
    apply (TopCat.toSSetObjEquiv (TopCat.of X) n).injective
    ext t
    rw [actualSimplexSubsetMap_eval]
    change ((TopCat.toSSetObjEquiv (TopCat.of ↥U) n)
      ((TopCat.toSSetObjEquiv (TopCat.of ↥U) n).symm τc) t).val =
        (TopCat.toSSetObjEquiv (TopCat.of X) n) σ t
    exact congrArg
      (fun c : C(StdSimplex ℝ (Fin (n.unop.len + 1)), ↥U) => (c t).val)
      ((TopCat.toSSetObjEquiv (TopCat.of ↥U) n).apply_symm_apply τc)

private theorem actualSimplexSubsetMap_injective
    (X : Type u) [TopologicalSpace X] (U : Set X) (n : SimplexCategoryᵒᵖ) :
    Function.Injective (actualSimplexSubsetMap X U n) := by
  intro σ τ h
  apply (TopCat.toSSetObjEquiv (TopCat.of ↥U) n).injective
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  have ht := congrArg
    (fun a : (TopCat.toSSet.obj (TopCat.of X)).obj n =>
      (TopCat.toSSetObjEquiv (TopCat.of X) n) a t) h
  exact (actualSimplexSubsetMap_eval X U n σ t).symm.trans
    (ht.trans (actualSimplexSubsetMap_eval X U n τ t))

private theorem actualSimplexSubsetMap_range_inter
    (X : Type u) [TopologicalSpace X] (U V : Set X) (n : SimplexCategoryᵒᵖ) :
    Set.range (actualSimplexSubsetMap X (U ∩ V) n) =
      Set.range (actualSimplexSubsetMap X U n) ∩
        Set.range (actualSimplexSubsetMap X V n) := by
  ext σ
  constructor
  · intro hA
    have hAt := (actualSimplexSubsetMap_range_iff X (U ∩ V) n σ).1 hA
    exact ⟨(actualSimplexSubsetMap_range_iff X U n σ).2 (fun t => (hAt t).1),
      (actualSimplexSubsetMap_range_iff X V n σ).2 (fun t => (hAt t).2)⟩
  · rintro ⟨hU,hV⟩
    apply (actualSimplexSubsetMap_range_iff X (U ∩ V) n σ).2
    intro t
    exact ⟨(actualSimplexSubsetMap_range_iff X U n σ).1 hU t,
      (actualSimplexSubsetMap_range_iff X V n σ).1 hV t⟩

/-- Actual inclusion naturality in the degree coordinates, with the original
simplex map and the original singular chain map on both sides. -/
private theorem degreeCoordinates_inclusion
    (X : Type u) [TopologicalSpace X] (U : Set X) (n : ℕ)
    (a : (actualChains ↥U).X n) :
    degreeCoordinates X n (((actualChainInclusion X U).f n).hom a) =
      Finsupp.mapDomain (actualSimplexSubsetMap X U (Opposite.op ⦋n⦌))
        (degreeCoordinates ↥U n a) := by
  exact degreeCoordinates_map ↥U X (actualSubsetInclusion X U).hom n a

private theorem actualChainInclusion_injective
    (X : Type u) [TopologicalSpace X] (U : Set X) (n : ℕ) :
    Function.Injective ((actualChainInclusion X U).f n).hom := by
  intro a b hab
  apply (degreeCoordinates ↥U n).injective
  apply Finsupp.mapDomain_injective
    (actualSimplexSubsetMap_injective X U (Opposite.op ⦋n⦌))
  calc
    Finsupp.mapDomain (actualSimplexSubsetMap X U (Opposite.op ⦋n⦌))
        (degreeCoordinates ↥U n a) =
      degreeCoordinates X n (((actualChainInclusion X U).f n).hom a) :=
        (degreeCoordinates_inclusion X U n a).symm
    _ = degreeCoordinates X n (((actualChainInclusion X U).f n).hom b) :=
      congrArg (degreeCoordinates X n) hab
    _ = Finsupp.mapDomain (actualSimplexSubsetMap X U (Opposite.op ⦋n⦌))
        (degreeCoordinates ↥U n b) := degreeCoordinates_inclusion X U n b

private theorem mem_actualChain_range_iff_coordinates
    (X : Type u) [TopologicalSpace X] (U : Set X) (n : ℕ)
    (z : (actualChains X).X n) :
    z ∈ LinearMap.range ((actualChainInclusion X U).f n).hom ↔
      degreeCoordinates X n z ∈ LinearMap.range
        (Finsupp.lmapDomain ℚ ℚ (actualSimplexSubsetMap X U (Opposite.op ⦋n⦌))) := by
  constructor
  · rintro ⟨a,rfl⟩
    refine ⟨degreeCoordinates ↥U n a,?_⟩
    exact (degreeCoordinates_inclusion X U n a).symm
  · rintro ⟨a,ha⟩
    refine ⟨(degreeCoordinates ↥U n).symm a,?_⟩
    apply (degreeCoordinates X n).injective
    calc
      degreeCoordinates X n
          (((actualChainInclusion X U).f n).hom ((degreeCoordinates ↥U n).symm a)) =
        Finsupp.mapDomain (actualSimplexSubsetMap X U (Opposite.op ⦋n⦌))
          (degreeCoordinates ↥U n ((degreeCoordinates ↥U n).symm a)) :=
        degreeCoordinates_inclusion X U n ((degreeCoordinates ↥U n).symm a)
      _ = Finsupp.mapDomain (actualSimplexSubsetMap X U (Opposite.op ⦋n⦌)) a := by
        rw [LinearEquiv.apply_symm_apply]
      _ = degreeCoordinates X n z := ha

/-- THE ACTUAL FREE-CHAIN INTERSECTION. Every auxiliary injectivity and
simplex range equality is derived above for the concrete inclusion maps.
There is no intersection/exactness provider among the theorem inputs. -/
private theorem actualChain_inclusion_range_intersection
    (X : Type u) [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    LinearMap.range ((actualChainInclusion X (U ∩ V)).f n).hom =
      LinearMap.range ((actualChainInclusion X U).f n).hom ⊓
        LinearMap.range ((actualChainInclusion X V).f n).hom := by
  have hF := finsupp_lmapDomain_range_inf_of_range_inter
    (actualSimplexSubsetMap X U (Opposite.op ⦋n⦌))
    (actualSimplexSubsetMap X V (Opposite.op ⦋n⦌))
    (actualSimplexSubsetMap X (U ∩ V) (Opposite.op ⦋n⦌))
    (actualSimplexSubsetMap_injective X U (Opposite.op ⦋n⦌))
    (actualSimplexSubsetMap_injective X V (Opposite.op ⦋n⦌))
    (actualSimplexSubsetMap_injective X (U ∩ V) (Opposite.op ⦋n⦌))
    (actualSimplexSubsetMap_range_inter X U V (Opposite.op ⦋n⦌))
  ext z
  change z ∈ LinearMap.range ((actualChainInclusion X (U ∩ V)).f n).hom ↔
    z ∈ LinearMap.range ((actualChainInclusion X U).f n).hom ∧
      z ∈ LinearMap.range ((actualChainInclusion X V).f n).hom
  rw [mem_actualChain_range_iff_coordinates X (U ∩ V) n z,
    mem_actualChain_range_iff_coordinates X U n z,
    mem_actualChain_range_iff_coordinates X V n z]
  rw [hF]
  exact Submodule.mem_inf

private theorem actualChain_nested_apply
    (X : Type u) [TopologicalSpace X] (A B : Set X) (h : A ⊆ B)
    (n : ℕ) (a : (actualChains ↥A).X n) :
    ((actualChainInclusion X B).f n).hom
        (((actualChainFunctorQ.map (actualSubsetToSubset X A B h)).f n).hom a) =
      ((actualChainInclusion X A).f n).hom a := by
  exact congrArg
    (fun f : actualChains ↥A ⟶ actualChains X => (f.f n).hom a)
    (actualChain_nested_comp X A B h)

/-- The remaining reverse kernel inclusion, now on the ORIGINAL chain modules.
The required intersection witness is constructed using the proved actual range
intersection; it is not an input or an axiom. -/
private theorem actualSmallSum_kernel_le_overlap_range
    (X : Type u) [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    LinearMap.ker (actualSmallSum X U V n) ≤
      LinearMap.range (actualOverlapDifference X U V n) := by
  intro z hz
  rcases z with ⟨a,b⟩
  have hzeroSmall : actualSmallSum X U V n (a,b) = 0 := hz
  have hzero : ((actualChainInclusion X U).f n).hom a +
      ((actualChainInclusion X V).f n).hom b = 0 := by
    exact congrArg Subtype.val hzeroSmall
  have hab : ((actualChainInclusion X U).f n).hom a =
      ((actualChainInclusion X V).f n).hom (-b) := by
    calc
      ((actualChainInclusion X U).f n).hom a =
          (((actualChainInclusion X U).f n).hom a +
            ((actualChainInclusion X V).f n).hom b) -
              ((actualChainInclusion X V).f n).hom b :=
        (add_sub_cancel_right _ _).symm
      _ = 0 - ((actualChainInclusion X V).f n).hom b := by rw [hzero]
      _ = ((actualChainInclusion X V).f n).hom (-b) := by rw [zero_sub,map_neg]
  have hmem : ((actualChainInclusion X U).f n).hom a ∈
      LinearMap.range ((actualChainInclusion X (U ∩ V)).f n).hom := by
    rw [actualChain_inclusion_range_intersection X U V n]
    exact ⟨⟨a,rfl⟩,⟨-b,hab.symm⟩⟩
  obtain ⟨c,hc⟩ := hmem
  have hca :
      ((actualChainFunctorQ.map
        (actualSubsetToSubset X (U ∩ V) U (fun _ hx => hx.1))).f n).hom c = a := by
    apply actualChainInclusion_injective X U n
    exact (actualChain_nested_apply X (U ∩ V) U (fun _ hx => hx.1) n c).trans hc
  have hcb :
      ((actualChainFunctorQ.map
        (actualSubsetToSubset X (U ∩ V) V (fun _ hx => hx.2))).f n).hom c = -b := by
    apply actualChainInclusion_injective X V n
    exact (actualChain_nested_apply X (U ∩ V) V (fun _ hx => hx.2) n c).trans
      (hc.trans hab)
  refine ⟨c,?_⟩
  apply Prod.ext
  · exact hca
  · change -(((actualChainFunctorQ.map
      (actualSubsetToSubset X (U ∩ V) V (fun _ hx => hx.2))).f n).hom c) = b
    rw [hcb,neg_neg]

private theorem actualSmallSum_kernel_eq_overlap_range
    (X : Type u) [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    LinearMap.ker (actualSmallSum X U V n) =
      LinearMap.range (actualOverlapDifference X U V n) := by
  apply le_antisymm
  · exact actualSmallSum_kernel_le_overlap_range X U V n
  · intro z hz
    rcases hz with ⟨a,rfl⟩
    exact congrArg
      (fun f : (actualChains ↥(U ∩ V)).X n →ₗ[ℚ]
        actualSmallChains X U V n => f a)
      (actualSmallSum_overlapDifference_zero X U V n)

private abbrev actualLiftedSphere2 : Type u :=
  ULift.{u} ↥(Metric.sphere (0 : SphereChart.E3) 1)

private def upperOpen : Set (actualLiftedSphere2.{u}) :=
  {x | -(1 : ℝ) < x.down.val 0}

private def lowerOpen : Set (actualLiftedSphere2.{u}) :=
  {x | x.down.val 0 < (1 : ℝ)}

/-- Closed-body candidate for the EXACT M562 open chain-kernel obligation,
for every degree (hence in particular the required degrees2 and3). -/
private theorem actualSphereChainKernel :
    ∀ n : ℕ,
      LinearMap.range
          (actualOverlapDifference (actualLiftedSphere2.{u}) upperOpen lowerOpen n) =
        LinearMap.ker (actualSmallSum actualLiftedSphere2 upperOpen lowerOpen n) := by
  intro n
  exact (actualSmallSum_kernel_eq_overlap_range
    actualLiftedSphere2 upperOpen lowerOpen n).symm

end M566SmallChainIntersection

/- M569 concrete actual-chain exactness consumer.
The entire preceding M566 private prefix is reused literally.
This public type exposes the original coefficient, space, cover and both maps.
Subdivision, MV connecting maps and H2 generators remain separate obligations. -/
namespace KnotHolonomy.ProofExecution20261021.Task0304ActualSphereSmallChainExactness
open M566SmallChainIntersection

theorem actual_sphere_small_chain_exactness :
∀ n : ℕ,
  let X : Type u := ULift.{u} ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  let U : Set X := {x | -(1 : ℝ) < x.down.val 0}
  let V : Set X := {x | x.down.val 0 < (1 : ℝ)}
  let A : Set X := U ∩ V
  let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
  let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
    (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
  let iU : TopCat.of ↥U ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
  let iV : TopCat.of ↥V ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
  let kU : TopCat.of ↥A ⟶ TopCat.of ↥U :=
    TopCat.ofHom
      ⟨fun x => ⟨x.val,x.property.1⟩,
        continuous_subtype_val.subtype_mk (fun x => x.property.1)⟩
  let kV : TopCat.of ↥A ⟶ TopCat.of ↥V :=
    TopCat.ofHom
      ⟨fun x => ⟨x.val,x.property.2⟩,
        continuous_subtype_val.subtype_mk (fun x => x.property.2)⟩
  let fU : (C.obj (TopCat.of ↥U)).X n →ₗ[ℚ] (C.obj (TopCat.of X)).X n :=
    ((C.map iU).f n).hom
  let fV : (C.obj (TopCat.of ↥V)).X n →ₗ[ℚ] (C.obj (TopCat.of X)).X n :=
    ((C.map iV).f n).hom
  let M : Submodule ℚ ((C.obj (TopCat.of X)).X n) :=
    LinearMap.range fU ⊔ LinearMap.range fV
  let sigma : (C.obj (TopCat.of ↥U)).X n × (C.obj (TopCat.of ↥V)).X n →ₗ[ℚ] M :=
    LinearMap.codRestrict M (fU.coprod fV)
      (fun z => Submodule.mem_sup.mpr
        ⟨fU z.1,⟨z.1,rfl⟩,fV z.2,⟨z.2,rfl⟩,rfl⟩)
  let tau : (C.obj (TopCat.of ↥A)).X n →ₗ[ℚ]
      (C.obj (TopCat.of ↥U)).X n × (C.obj (TopCat.of ↥V)).X n :=
    (((C.map kU).f n).hom).prod (-((C.map kV).f n).hom)
  LinearMap.ker sigma = LinearMap.range tau := by
  intro n
  exact (actualSphereChainKernel.{u} n).symm

end KnotHolonomy.ProofExecution20261021.Task0304ActualSphereSmallChainExactness
