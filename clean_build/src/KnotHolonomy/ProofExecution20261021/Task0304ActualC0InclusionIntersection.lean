import KnotHolonomy.ProofExecution20261021.Task0304SingularMidpointSubdivisionOne
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.LinearAlgebra.Finsupp.Supported

set_option autoImplicit false

universe u

noncomputable section

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualC0InclusionIntersection

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Simplicial Opposite
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.ProofExecution20261021.Task0304SingularMidpointSubdivisionOne

/-- The continuous inclusion of an arbitrary subset with its inherited topology. -/
def subtypeInclusion (X : TopCat.{u}) (U : Set X) : TopCat.of U ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The inherited continuous map from the intersection to its left subset. -/
def intersectionToLeft (X : TopCat.{u}) (U V : Set X) :
    TopCat.of (U ∩ V : Set X) ⟶ TopCat.of U :=
  TopCat.ofHom ⟨fun p ↦ ⟨p.val, p.property.1⟩,
    continuous_subtype_val.subtype_mk (fun p ↦ p.property.1)⟩

/-- The inherited continuous map from the intersection to its right subset. -/
def intersectionToRight (X : TopCat.{u}) (U V : Set X) :
    TopCat.of (U ∩ V : Set X) ⟶ TopCat.of V :=
  TopCat.ofHom ⟨fun p ↦ ⟨p.val, p.property.2⟩,
    continuous_subtype_val.subtype_mk (fun p ↦ p.property.2)⟩

private def actualC0Iso (X : TopCat.{u}) :
    (rationalSingularChains X).X 0 ≅
      ModuleCat.of ℚ (singularSimplex X 0 →₀ ULift.{u} ℚ) :=
  IsColimit.coconePointUniqueUpToIso
    ((TopCat.toSSet.obj X).isColimitChainComplexXCofan rationalCoefficient.{u} 0)
    (ModuleCat.finsuppCoconeIsColimit ℚ (ULift.{u} ℚ) (singularSimplex X 0))

private theorem actualC0Iso_ι (X : TopCat.{u}) (σ : singularSimplex X 0) :
    (TopCat.toSSet.obj X).ιChainComplex (R := rationalCoefficient.{u}) σ ≫
        (actualC0Iso X).hom =
      ModuleCat.ofHom
        (Finsupp.lsingle σ (R := ℚ) (M := ULift.{u} ℚ)) := by
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    ((TopCat.toSSet.obj X).isColimitChainComplexXCofan rationalCoefficient.{u} 0)
    (ModuleCat.finsuppCoconeIsColimit ℚ (ULift.{u} ℚ) (singularSimplex X 0))
    (Discrete.mk σ)

/-- Coordinates in the original coproduct of all actual singular zero-simplices. -/
def actualC0Coordinates (X : TopCat.{u}) :
    (rationalSingularChains X).X 0 ≃ₗ[ℚ]
      (singularSimplex X 0 →₀ ULift.{u} ℚ) :=
  (actualC0Iso X).toLinearEquiv

/-- The coordinates preserve the actual coproduct generators and their coefficients. -/
theorem actualC0Coordinates_ι (X : TopCat.{u})
    (σ : singularSimplex X 0) (a : ULift.{u} ℚ) :
    actualC0Coordinates X
      (((TopCat.toSSet.obj X).ιChainComplex
        (R := rationalCoefficient.{u}) σ).hom a) = Finsupp.single σ a := by
  exact congrArg
    (fun f : rationalCoefficient.{u} ⟶
      ModuleCat.of ℚ (singularSimplex X 0 →₀ ULift.{u} ℚ) ↦ f.hom a)
    (actualC0Iso_ι X σ)

/-- The original singular-chain map reindexes these same actual simplex coordinates. -/
theorem actualC0Coordinates_map {X Y : TopCat.{u}} (f : X ⟶ Y)
    (a : (rationalSingularChains X).X 0) :
    actualC0Coordinates Y (((rationalSingularChainMap f).f 0).hom a) =
      Finsupp.lmapDomain (ULift.{u} ℚ) ℚ
        ((TopCat.toSSet.map f).app (op ⦋0⦌)) (actualC0Coordinates X a) := by
  have h :
      (rationalSingularChainMap f).f 0 ≫ (actualC0Iso Y).hom =
        (actualC0Iso X).hom ≫ ModuleCat.ofHom
          (Finsupp.lmapDomain (ULift.{u} ℚ) ℚ
            ((TopCat.toSSet.map f).app (op ⦋0⦌))) := by
    apply SSet.chainComplex_hom_ext
    intro σ
    let i : singularSimplex X 0 → singularSimplex Y 0 :=
      (TopCat.toSSet.map f).app (op ⦋0⦌)
    have hnat :
        (TopCat.toSSet.obj X).ιChainComplex (R := rationalCoefficient.{u}) σ ≫
            (rationalSingularChainMap f).f 0 =
          (TopCat.toSSet.obj Y).ιChainComplex (R := rationalCoefficient.{u}) (i σ) := by
      exact SSet.ι_chainComplexMap_f
        (X := TopCat.toSSet.obj X) (Y := TopCat.toSSet.obj Y)
        (f := TopCat.toSSet.map f) (R := rationalCoefficient.{u}) (x := σ)
    calc
      (TopCat.toSSet.obj X).ιChainComplex (R := rationalCoefficient.{u}) σ ≫
          ((rationalSingularChainMap f).f 0 ≫ (actualC0Iso Y).hom) =
        ((TopCat.toSSet.obj X).ιChainComplex (R := rationalCoefficient.{u}) σ ≫
          (rationalSingularChainMap f).f 0) ≫ (actualC0Iso Y).hom :=
        (Category.assoc _ _ _).symm
      _ = (TopCat.toSSet.obj Y).ιChainComplex (R := rationalCoefficient.{u}) (i σ) ≫
          (actualC0Iso Y).hom := congrArg (fun k ↦ k ≫ (actualC0Iso Y).hom) hnat
      _ = ModuleCat.ofHom
          (Finsupp.lsingle (i σ) (R := ℚ) (M := ULift.{u} ℚ)) :=
        actualC0Iso_ι Y (i σ)
      _ = ModuleCat.ofHom
          (Finsupp.lsingle σ (R := ℚ) (M := ULift.{u} ℚ)) ≫
          ModuleCat.ofHom (Finsupp.lmapDomain (ULift.{u} ℚ) ℚ i) := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro k
        change Finsupp.single (i σ) k =
          Finsupp.mapDomain i (Finsupp.single σ k)
        exact Finsupp.mapDomain_single.symm
      _ = ((TopCat.toSSet.obj X).ιChainComplex (R := rationalCoefficient.{u}) σ ≫
          (actualC0Iso X).hom) ≫
          ModuleCat.ofHom (Finsupp.lmapDomain (ULift.{u} ℚ) ℚ i) :=
        congrArg (fun k ↦ k ≫ ModuleCat.ofHom
          (Finsupp.lmapDomain (ULift.{u} ℚ) ℚ i)) (actualC0Iso_ι X σ).symm
      _ = (TopCat.toSSet.obj X).ιChainComplex (R := rationalCoefficient.{u}) σ ≫
          ((actualC0Iso X).hom ≫
            ModuleCat.ofHom (Finsupp.lmapDomain (ULift.{u} ℚ) ℚ i)) :=
        Category.assoc _ _ _
  exact congrArg
    (fun k : (rationalSingularChains X).X 0 ⟶
      ModuleCat.of ℚ (singularSimplex Y 0 →₀ ULift.{u} ℚ) ↦ k.hom a) h

private theorem finsupp_lmapDomain_range {α β : Type u} (i : α → β) :
    LinearMap.range (Finsupp.lmapDomain (ULift.{u} ℚ) ℚ i) =
      Finsupp.supported (ULift.{u} ℚ) ℚ (Set.range i) := by
  simpa only [Finsupp.supported_univ, Submodule.map_top, Set.image_univ] using
    (Finsupp.lmapDomain_supported (ULift.{u} ℚ) ℚ i Set.univ)

private theorem actualC0_map_comp {X Y Z : TopCat.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (a : (rationalSingularChains X).X 0) :
    ((rationalSingularChainMap g).f 0).hom
        (((rationalSingularChainMap f).f 0).hom a) =
      ((rationalSingularChainMap (f ≫ g)).f 0).hom a := by
  have h := congrArg
    (fun k : rationalSingularChains X ⟶ rationalSingularChains Z ↦ (k.f 0).hom a)
    (((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj
      rationalCoefficient.{u}).map_comp f g)
  exact h.symm

/-- The original ULift projection, with its actual TopCat morphism type made explicit. -/
private abbrev singular0Morphism (X : TopCat.{u}) (σ : singularSimplex X 0) :
    SimplexCategory.toTop.{u}.obj ⦋0⦌ ⟶ X :=
  σ.down

private theorem singular0_subtypeInclusion_injective
    (X : TopCat.{u}) (U : Set X) :
    Function.Injective
      ((TopCat.toSSet.map (subtypeInclusion X U)).app (op ⦋0⦌)) := by
  intro σ τ h
  apply ULift.down_injective
  apply TopCat.ext
  intro p
  apply Subtype.ext
  have hp := congrArg (fun z : singularSimplex X 0 ↦ (singular0Morphism X z).hom p) h
  change (((singular0Morphism (TopCat.of U) σ).hom p : U) : X) =
    (((singular0Morphism (TopCat.of U) τ).hom p : U) : X) at hp
  exact hp

private theorem intersectionToLeft_comp_subtypeInclusion
    (X : TopCat.{u}) (U V : Set X) :
    intersectionToLeft X U V ≫ subtypeInclusion X U =
      subtypeInclusion X (U ∩ V) := by
  rfl

private theorem intersectionToRight_comp_subtypeInclusion
    (X : TopCat.{u}) (U V : Set X) :
    intersectionToRight X U V ≫ subtypeInclusion X V =
      subtypeInclusion X (U ∩ V) := by
  rfl

private theorem singular0_subtypeInclusion_range_inter
    (X : TopCat.{u}) (U V : Set X) :
    Set.range ((TopCat.toSSet.map (subtypeInclusion X (U ∩ V))).app (op ⦋0⦌)) =
      Set.range ((TopCat.toSSet.map (subtypeInclusion X U)).app (op ⦋0⦌)) ∩
        Set.range ((TopCat.toSSet.map (subtypeInclusion X V)).app (op ⦋0⦌)) := by
  ext σ
  constructor
  · rintro ⟨τ, rfl⟩
    constructor
    · refine ⟨(TopCat.toSSet.map (intersectionToLeft X U V)).app (op ⦋0⦌) τ, ?_⟩
      apply ULift.down_injective
      apply TopCat.ext
      intro p
      rfl
    · refine ⟨(TopCat.toSSet.map (intersectionToRight X U V)).app (op ⦋0⦌) τ, ?_⟩
      apply ULift.down_injective
      apply TopCat.ext
      intro p
      rfl
  · rintro ⟨⟨τU, hU⟩, ⟨τV, hV⟩⟩
    have hσU (p : SimplexCategory.toTop.{u}.obj ⦋0⦌) :
        (singular0Morphism X σ).hom p ∈ U := by
      have hp := congrArg (fun z : singularSimplex X 0 ↦ (singular0Morphism X z).hom p) hU
      change (((singular0Morphism (TopCat.of U) τU).hom p : U) : X) =
        (singular0Morphism X σ).hom p at hp
      exact hp ▸ ((singular0Morphism (TopCat.of U) τU).hom p : U).property
    have hσV (p : SimplexCategory.toTop.{u}.obj ⦋0⦌) :
        (singular0Morphism X σ).hom p ∈ V := by
      have hp := congrArg (fun z : singularSimplex X 0 ↦ (singular0Morphism X z).hom p) hV
      change (((singular0Morphism (TopCat.of V) τV).hom p : V) : X) =
        (singular0Morphism X σ).hom p at hp
      exact hp ▸ ((singular0Morphism (TopCat.of V) τV).hom p : V).property
    let τ : singularSimplex (TopCat.of (U ∩ V : Set X)) 0 :=
      ULift.up <| TopCat.ofHom
        ⟨fun p ↦ ⟨(singular0Morphism X σ).hom p, ⟨hσU p, hσV p⟩⟩,
          (singular0Morphism X σ).hom.continuous.subtype_mk
            (fun p ↦ ⟨hσU p, hσV p⟩)⟩
    refine ⟨τ, ?_⟩
    apply ULift.down_injective
    apply TopCat.ext
    intro p
    rfl

/-- Every inherited subtype inclusion induces an injective map on the original C0. -/
theorem actualC0_subtype_inclusion_injective (X : TopCat.{u}) (U : Set X) :
    Function.Injective
      (((rationalSingularChainMap (subtypeInclusion X U)).f 0).hom) := by
  intro a b hab
  let i : singularSimplex (TopCat.of U) 0 → singularSimplex X 0 :=
    (TopCat.toSSet.map (subtypeInclusion X U)).app (op ⦋0⦌)
  have hi : Function.Injective i := singular0_subtypeInclusion_injective X U
  have hmap :
      Finsupp.lmapDomain (ULift.{u} ℚ) ℚ i (actualC0Coordinates (TopCat.of U) a) =
        Finsupp.lmapDomain (ULift.{u} ℚ) ℚ i (actualC0Coordinates (TopCat.of U) b) := by
    with_unfolding_all
      have ha :
          Finsupp.lmapDomain (ULift.{u} ℚ) ℚ i
              (actualC0Coordinates (TopCat.of U) a) =
            actualC0Coordinates X
              (((rationalSingularChainMap (subtypeInclusion X U)).f 0).hom a) :=
        (actualC0Coordinates_map (subtypeInclusion X U) a).symm
      have heq :
          actualC0Coordinates X
              (((rationalSingularChainMap (subtypeInclusion X U)).f 0).hom a) =
            actualC0Coordinates X
              (((rationalSingularChainMap (subtypeInclusion X U)).f 0).hom b) :=
        congrArg (actualC0Coordinates X) hab
      have hb :
          actualC0Coordinates X
              (((rationalSingularChainMap (subtypeInclusion X U)).f 0).hom b) =
            Finsupp.lmapDomain (ULift.{u} ℚ) ℚ i
              (actualC0Coordinates (TopCat.of U) b) :=
        actualC0Coordinates_map (subtypeInclusion X U) b
      exact Eq.trans ha (Eq.trans heq hb)
  change Finsupp.mapDomain i (actualC0Coordinates (TopCat.of U) a) =
    Finsupp.mapDomain i (actualC0Coordinates (TopCat.of U) b) at hmap
  exact (actualC0Coordinates (TopCat.of U)).injective
    ((Finsupp.mapDomain_injective hi) hmap)

/-- Two actual C0 chains with the same ambient image lift simultaneously to the intersection. -/
theorem actualC0_intersection_lift (X : TopCat.{u}) (U V : Set X)
    (a : (rationalSingularChains (TopCat.of U)).X 0)
    (b : (rationalSingularChains (TopCat.of V)).X 0)
    (hab : ((rationalSingularChainMap (subtypeInclusion X U)).f 0).hom a =
      ((rationalSingularChainMap (subtypeInclusion X V)).f 0).hom b) :
    ∃ c : (rationalSingularChains (TopCat.of (U ∩ V : Set X))).X 0,
      ((rationalSingularChainMap (intersectionToLeft X U V)).f 0).hom c = a ∧
      ((rationalSingularChainMap (intersectionToRight X U V)).f 0).hom c = b := by
  let iU : singularSimplex (TopCat.of U) 0 → singularSimplex X 0 :=
    (TopCat.toSSet.map (subtypeInclusion X U)).app (op ⦋0⦌)
  let iV : singularSimplex (TopCat.of V) 0 → singularSimplex X 0 :=
    (TopCat.toSSet.map (subtypeInclusion X V)).app (op ⦋0⦌)
  let iI : singularSimplex (TopCat.of (U ∩ V : Set X)) 0 → singularSimplex X 0 :=
    (TopCat.toSSet.map (subtypeInclusion X (U ∩ V))).app (op ⦋0⦌)
  let z := actualC0Coordinates X
    (((rationalSingularChainMap (subtypeInclusion X U)).f 0).hom a)
  have hzU : z ∈ LinearMap.range (Finsupp.lmapDomain (ULift.{u} ℚ) ℚ iU) := by
    exact ⟨actualC0Coordinates (TopCat.of U) a,
      (actualC0Coordinates_map (subtypeInclusion X U) a).symm⟩
  have hzV : z ∈ LinearMap.range (Finsupp.lmapDomain (ULift.{u} ℚ) ℚ iV) := by
    refine ⟨actualC0Coordinates (TopCat.of V) b, ?_⟩
    calc
      Finsupp.lmapDomain (ULift.{u} ℚ) ℚ iV
          (actualC0Coordinates (TopCat.of V) b) =
        actualC0Coordinates X
          (((rationalSingularChainMap (subtypeInclusion X V)).f 0).hom b) :=
        (actualC0Coordinates_map (subtypeInclusion X V) b).symm
      _ = z := congrArg (actualC0Coordinates X) hab.symm
  have hsupportU : z ∈
      Finsupp.supported (ULift.{u} ℚ) ℚ (Set.range iU) := by
    rw [← finsupp_lmapDomain_range]
    exact hzU
  have hsupportV : z ∈
      Finsupp.supported (ULift.{u} ℚ) ℚ (Set.range iV) := by
    rw [← finsupp_lmapDomain_range]
    exact hzV
  have hzI : z ∈ LinearMap.range (Finsupp.lmapDomain (ULift.{u} ℚ) ℚ iI) := by
    rw [finsupp_lmapDomain_range]
    change z ∈ Finsupp.supported (ULift.{u} ℚ) ℚ
      (Set.range ((TopCat.toSSet.map (subtypeInclusion X (U ∩ V))).app (op ⦋0⦌)))
    rw [singular0_subtypeInclusion_range_inter, Finsupp.supported_inter]
    exact ⟨hsupportU, hsupportV⟩
  obtain ⟨d, hd⟩ := (LinearMap.mem_range).mp hzI
  let c : (rationalSingularChains (TopCat.of (U ∩ V : Set X))).X 0 :=
    (actualC0Coordinates (TopCat.of (U ∩ V : Set X))).symm d
  have hc :
      ((rationalSingularChainMap (subtypeInclusion X (U ∩ V))).f 0).hom c =
        ((rationalSingularChainMap (subtypeInclusion X U)).f 0).hom a := by
    apply (actualC0Coordinates X).injective
    with_unfolding_all
      have hinv :
          actualC0Coordinates (TopCat.of (U ∩ V : Set X)) c = d :=
        (actualC0Coordinates (TopCat.of (U ∩ V : Set X))).apply_symm_apply d
      have hnat :
          actualC0Coordinates X
              (((rationalSingularChainMap (subtypeInclusion X (U ∩ V))).f 0).hom c) =
            Finsupp.lmapDomain (ULift.{u} ℚ) ℚ iI
              (actualC0Coordinates (TopCat.of (U ∩ V : Set X)) c) :=
        actualC0Coordinates_map (subtypeInclusion X (U ∩ V)) c
      have hpush :
          Finsupp.lmapDomain (ULift.{u} ℚ) ℚ iI
              (actualC0Coordinates (TopCat.of (U ∩ V : Set X)) c) =
            Finsupp.lmapDomain (ULift.{u} ℚ) ℚ iI d :=
        congrArg
          (fun v : singularSimplex (TopCat.of (U ∩ V : Set X)) 0 →₀ ULift.{u} ℚ ↦
            Finsupp.lmapDomain (ULift.{u} ℚ) ℚ iI v) hinv
      have hambient :
          Finsupp.lmapDomain (ULift.{u} ℚ) ℚ iI d =
            actualC0Coordinates X
              (((rationalSingularChainMap (subtypeInclusion X U)).f 0).hom a) :=
        hd
      exact Eq.trans hnat (Eq.trans hpush hambient)
  refine ⟨c, ?_, ?_⟩
  · apply actualC0_subtype_inclusion_injective X U
    calc
      ((rationalSingularChainMap (subtypeInclusion X U)).f 0).hom
          (((rationalSingularChainMap (intersectionToLeft X U V)).f 0).hom c) =
        ((rationalSingularChainMap (subtypeInclusion X (U ∩ V))).f 0).hom c := by
        simpa only [intersectionToLeft_comp_subtypeInclusion] using
          actualC0_map_comp (intersectionToLeft X U V) (subtypeInclusion X U) c
      _ = ((rationalSingularChainMap (subtypeInclusion X U)).f 0).hom a := hc
  · apply actualC0_subtype_inclusion_injective X V
    calc
      ((rationalSingularChainMap (subtypeInclusion X V)).f 0).hom
          (((rationalSingularChainMap (intersectionToRight X U V)).f 0).hom c) =
        ((rationalSingularChainMap (subtypeInclusion X (U ∩ V))).f 0).hom c := by
        simpa only [intersectionToRight_comp_subtypeInclusion] using
          actualC0_map_comp (intersectionToRight X U V) (subtypeInclusion X V) c
      _ = ((rationalSingularChainMap (subtypeInclusion X V)).f 0).hom b := hc.trans hab

end KnotHolonomy.ProofExecution20261021.Task0304ActualC0InclusionIntersection
