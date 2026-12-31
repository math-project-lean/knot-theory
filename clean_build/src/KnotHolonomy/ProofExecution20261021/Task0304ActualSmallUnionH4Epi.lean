import KnotHolonomy.ProofExecution20261021.Task0304ActualSubdivisionDegreeFour
import KnotHolonomy.ProofExecution20261021.Task0304ActualSimplexCycleBounding
import KnotHolonomy.ProofExecution20261021.Task0304ActualControlledCycleLift
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-! Actual absolute open-cover small-image H4 epimorphism.
A new P4 is constructed from one selected M664 B4/P3 package using the actual
M605 universal4cycle filler. The old n3 wrapper is not asserted at n4.
Source only before Root model gate, registration and resource admission. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Convexity
open scoped BigOperators Simplicial

open private universalSimplex universalDomain universalCoefficient universalChainFunctor
  universalChains chainPush liftSimplex simplexGenerator generatorExtension
  generatorExtension_on_simplex generatorExtension_naturality
  generatorExtension_preserves_subtype_range chain_linear_ext_on_iota1
  universalSimplexUnit chainPush_universal_simplex push_boundary_along_linear_maps
  chainPush_comm_linear simplexGenerator_naturality
  from KnotHolonomy.ProofExecution20261021.Task0304ActualLocalSubdivisionChainHomotopy
open private M709SubdivisionSupport.subdivision_pow_preserves_cycle
  M709SubdivisionSupport.cycle_subdivision_difference_is_boundary
  from KnotHolonomy.ProofExecution20261021.Task0304ActualControlledCycleLift

namespace M761P4Author

private theorem m761_construct_P4
    (B3 : ∀ (X : Type u) [TopologicalSpace X],
      (universalChains X).X 3 →ₗ[ℚ] (universalChains X).X 3)
    (B4 : ∀ (X : Type u) [TopologicalSpace X],
      (universalChains X).X 4 →ₗ[ℚ] (universalChains X).X 4)
    (P2 : ∀ (X : Type u) [TopologicalSpace X],
      (universalChains X).X 2 →ₗ[ℚ] (universalChains X).X 3)
    (P3 : ∀ (X : Type u) [TopologicalSpace X],
      (universalChains X).X 3 →ₗ[ℚ] (universalChains X).X 4)
    (hChain4 : ∀ (X : Type u) [TopologicalSpace X],
      ((universalChains X).d 4 3).hom.comp (B4 X) =
        (B3 X).comp ((universalChains X).d 4 3).hom)
    (hHom3 : ∀ (X : Type u) [TopologicalSpace X],
      ((universalChains X).d 4 3).hom.comp (P3 X) +
        (P2 X).comp ((universalChains X).d 3 2).hom =
          LinearMap.id (R := ℚ) (M := (universalChains X).X 3) - B3 X)
    (hNatB4 : ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
        (f : C(X, Y)),
      (chainPush X Y f 4).comp (B4 X) =
        (B4 Y).comp (chainPush X Y f 4))
    (hNatP3 : ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
        (f : C(X, Y)),
      (chainPush X Y f 4).comp (P3 X) =
        (P3 Y).comp (chainPush X Y f 3)) :
    ∃ P4 : ∀ (X : Type u) [TopologicalSpace X],
        (universalChains X).X 4 →ₗ[ℚ] (universalChains X).X 5,
      (∀ (X : Type u) [TopologicalSpace X],
        ((universalChains X).d 5 4).hom.comp (P4 X) +
          (P3 X).comp ((universalChains X).d 4 3).hom =
            LinearMap.id (R := ℚ) (M := (universalChains X).X 4) - B4 X) ∧
      (∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
          (f : C(X, Y)),
        (chainPush X Y f 5).comp (P4 X) =
          (P4 Y).comp (chainPush X Y f 4)) ∧
      (∀ (X : Type u) [TopologicalSpace X] (S : Set X),
        let j : C(↥S, X) := ⟨Subtype.val, continuous_subtype_val⟩
        let j4 := chainPush ↥S X j 4
        let j5 := chainPush ↥S X j 5
        ∀ z, z ∈ LinearMap.range j4 → P4 X z ∈ LinearMap.range j5) := by
  let V4 : Type u := universalDomain.{u} 4
  let v4 : (universalChains V4).X 4 := universalSimplexUnit.{u} 4
  let z4 : (universalChains V4).X 4 :=
    v4 - B4 V4 v4 - P3 V4 (((universalChains V4).d 4 3).hom v4)
  have hBv :
      ((universalChains V4).d 4 3).hom (B4 V4 v4) =
        B3 V4 (((universalChains V4).d 4 3).hom v4) := by
    simpa only [LinearMap.comp_apply] using
      (LinearMap.congr_fun (hChain4 V4) v4)
  have hdd :
      ((universalChains V4).d 3 2).hom
        (((universalChains V4).d 4 3).hom v4) = 0 := by
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_zero, LinearMap.zero_apply] using
      (congrArg
        (fun f : (universalChains V4).X 4 ⟶ (universalChains V4).X 2 => f.hom v4)
        ((universalChains V4).d_comp_d 4 3 2))
  have hPpoint :
      ((universalChains V4).d 4 3).hom
          (P3 V4 (((universalChains V4).d 4 3).hom v4)) =
        ((universalChains V4).d 4 3).hom v4 -
          B3 V4 (((universalChains V4).d 4 3).hom v4) := by
    simpa only [LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.sub_apply, LinearMap.id_apply, hdd, map_zero, add_zero] using
      (LinearMap.congr_fun (hHom3 V4)
        (((universalChains V4).d 4 3).hom v4))
  have hz4 : ((universalChains V4).d 4 3).hom z4 = 0 := by
    dsimp only [z4]
    simp only [map_sub]
    rw [hBv, hPpoint, sub_self]
  obtain ⟨_, hbound4⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualSimplexCycleBounding.actual_simplex_positive_homology_and_cycle_bounding.{u}
      4 4 (by decide)
  obtain ⟨b4, hb4⟩ := hbound4 z4 hz4
  let E4 : ∀ (X : Type u) [TopologicalSpace X],
      (universalChains X).X 4 →ₗ[ℚ] (universalChains X).X 5 :=
    generatorExtension 4 b4
  refine ⟨E4, ?_, ?_, ?_⟩
  · intro X _
    apply chain_linear_ext_on_iota1 X 4
    intro σ
    change ((universalChains X).d 5 4).hom
        (generatorExtension 4 b4 X (simplexGenerator X 4 σ)) +
        P3 X (((universalChains X).d 4 3).hom (simplexGenerator X 4 σ)) =
      simplexGenerator X 4 σ - B4 X (simplexGenerator X 4 σ)
    rw [generatorExtension_on_simplex]
    let f : C(V4, X) := liftSimplex X 4 σ
    have hb : ((universalChains V4).d 5 4).hom b4 =
        v4 - B4 V4 v4 - P3 V4 (((universalChains V4).d 4 3).hom v4) := by
      simpa only [z4] using hb4
    have h := push_boundary_along_linear_maps
      ((universalChains V4).d 5 4).hom ((universalChains V4).d 4 3).hom
      ((universalChains X).d 5 4).hom ((universalChains X).d 4 3).hom
      (chainPush V4 X f 5) (chainPush V4 X f 4) (chainPush V4 X f 3)
      (P3 V4) (P3 X) (B4 V4) (B4 X)
      (chainPush_comm_linear V4 X f 5 4) (chainPush_comm_linear V4 X f 4 3)
      (hNatB4 V4 X f) (hNatP3 V4 X f) v4 b4 hb
    simpa only [V4, f, v4, chainPush_universal_simplex] using h
  · intro X Y _ _ f
    simpa only [E4] using (generatorExtension_naturality 4 b4 X Y f)
  · intro X _ S
    simpa only [E4] using (generatorExtension_preserves_subtype_range 4 b4 X S)

end M761P4Author

namespace M761H4EpiFoundation

private theorem m761_down_next_four : (ComplexShape.down ℕ).next 4 = 3 :=
  (ComplexShape.down ℕ).next_eq' (by decide : (ComplexShape.down ℕ).Rel 4 3)

private theorem m761_down_prev_four : (ComplexShape.down ℕ).prev 4 = 5 :=
  (ComplexShape.down ℕ).prev_eq' (by decide : (ComplexShape.down ℕ).Rel 5 4)

/-- A genuinely closed chain gives an element of the canonical cycles object. -/
private theorem m761_exists_canonical_cycle_four
    (K : ChainComplex (ModuleCat.{u} ℚ) ℕ) (s : K.X 4)
    (hs : (K.d 4 3).hom s = 0) :
    ∃ c : K.cycles 4, (K.iCycles 4).hom c = s := by
  let sK : LinearMap.ker ((K.sc 4).g).hom := ⟨s, by
    change (K.d 4 ((ComplexShape.down ℕ).next 4)).hom s = 0
    rw [m761_down_next_four]
    exact hs⟩
  refine ⟨((K.sc 4).moduleCatCyclesIso.inv).hom sK, ?_⟩
  exact congrArg
    (fun f : (K.sc 4).moduleCatLeftHomologyData.K ⟶ (K.sc 4).X₂ => f.hom sK)
    ((K.sc 4).moduleCatCyclesIso_inv_iCycles)

/-- Actual cycle lift modulo an actual degree-five boundary implies that the
canonical degree-four homology map is epi. A Mono i hypothesis is not needed
because the lift premise already supplies a CLOSED source representative. -/
private theorem m761_epi_homologyMap_four_of_actual_cycle_lift
    (S T : ChainComplex (ModuleCat.{u} ℚ) ℕ) (i : S ⟶ T)
    (hLift : ∀ z : T.X 4, (T.d 4 3).hom z = 0 →
      ∃ s : S.X 4, (S.d 4 3).hom s = 0 ∧
        ∃ b : T.X 5, (T.d 5 4).hom b = z - (i.f 4).hom s) :
    Epi (HomologicalComplex.homologyMap i 4) := by
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro h
  have hπsur : Function.Surjective ((T.homologyπ 4).hom) :=
    (ModuleCat.epi_iff_surjective (T.homologyπ 4)).mp inferInstance
  rcases hπsur h with ⟨cT, hcT⟩
  let z : T.X 4 := (T.iCycles 4).hom cT
  have hz : (T.d 4 3).hom z = 0 := by
    exact congrArg (fun f : T.cycles 4 ⟶ T.X 3 => f.hom cT) (T.iCycles_d 4 3)
  rcases hLift z hz with ⟨s, hs, b, hb⟩
  rcases m761_exists_canonical_cycle_four S s hs with ⟨cS, hcS⟩
  have hop : (T.pOpcycles 4).hom z =
      (T.pOpcycles 4).hom ((i.f 4).hom s) := by
    apply ((T.sc 4).moduleCat_pOpcycles_eq_iff z ((i.f 4).hom s)).mpr
    change z - (i.f 4).hom s ∈
      LinearMap.range (T.d ((ComplexShape.down ℕ).prev 4) 4).hom
    rw [m761_down_prev_four]
    exact ⟨b, hb⟩
  have hmap : S.homologyπ 4 ≫ HomologicalComplex.homologyMap i 4 ≫ T.homologyι 4 =
      S.iCycles 4 ≫ i.f 4 ≫ T.pOpcycles 4 := by
    exact CategoryTheory.ShortComplex.π_homologyMap_ι
      ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℚ)
        (ComplexShape.down ℕ) 4).map i)
  have himage : (T.homologyι 4).hom
      ((HomologicalComplex.homologyMap i 4).hom ((S.homologyπ 4).hom cS)) =
        (T.pOpcycles 4).hom ((i.f 4).hom s) := by
    have hx := congrArg (fun f : S.cycles 4 ⟶ T.opcycles 4 => f.hom cS) hmap
    change (T.homologyι 4).hom
        ((HomologicalComplex.homologyMap i 4).hom ((S.homologyπ 4).hom cS)) =
      (T.pOpcycles 4).hom ((i.f 4).hom ((S.iCycles 4).hom cS)) at hx
    simpa only [hcS] using hx
  have hclassT : (T.homologyι 4).hom ((T.homologyπ 4).hom cT) =
      (T.pOpcycles 4).hom z := by
    exact congrArg (fun f : T.cycles 4 ⟶ T.opcycles 4 => f.hom cT)
      (T.homology_π_ι 4)
  refine ⟨(S.homologyπ 4).hom cS, ?_⟩
  apply (ModuleCat.mono_iff_injective (T.homologyι 4)).mp inferInstance
  calc
    (T.homologyι 4).hom
        ((HomologicalComplex.homologyMap i 4).hom ((S.homologyπ 4).hom cS)) =
      (T.pOpcycles 4).hom ((i.f 4).hom s) := himage
    _ = (T.pOpcycles 4).hom z := hop.symm
    _ = (T.homologyι 4).hom ((T.homologyπ 4).hom cT) := hclassT.symm
    _ = (T.homologyι 4).hom h := congrArg ((T.homologyι 4).hom) hcT

end M761H4EpiFoundation

namespace M761SmallImageInternal

private def small4 (Y : Type u) [TopologicalSpace Y] (U : Set (Set Y)) :
    Submodule ℚ ((universalChains Y).X 4) :=
  Submodule.span ℚ ((simplexGenerator Y 4) '' Set.ofPred
    (fun sigma : C(universalSimplex 4, Y) => ∃ V ∈ U, Set.range sigma ⊆ V))

private theorem cycle_small_representative4
    (Y : Type u) [TopologicalSpace Y]
    (B3 : Module.End ℚ ((universalChains Y).X 3))
    (B4 : Module.End ℚ ((universalChains Y).X 4))
    (P3 : (universalChains Y).X 3 →ₗ[ℚ] (universalChains Y).X 4)
    (P4 : (universalChains Y).X 4 →ₗ[ℚ] (universalChains Y).X 5)
    (hB : (((universalChains Y).d 4 3).hom).comp B4 =
      B3.comp (((universalChains Y).d 4 3).hom))
    (hP : (((universalChains Y).d 5 4).hom).comp P4 +
      P3.comp (((universalChains Y).d 4 3).hom) = LinearMap.id - B4)
    (U : Set (Set Y))
    (hSmall : ∀ z : (universalChains Y).X 4,
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k → (B4 ^ k) z ∈ small4 Y U)
    (z : (universalChains Y).X 4)
    (hz : ((universalChains Y).d 4 3).hom z = 0) :
    ∃ zSmall : (universalChains Y).X 4,
      ((universalChains Y).d 4 3).hom zSmall = 0 ∧
      zSmall ∈ small4 Y U ∧
      ∃ b : (universalChains Y).X 5,
        ((universalChains Y).d 5 4).hom b = z - zSmall := by
  obtain ⟨N, hN⟩ := hSmall z
  refine ⟨(B4 ^ N) z, ?_, hN N le_rfl, ?_⟩
  · exact M709SubdivisionSupport.subdivision_pow_preserves_cycle
      ((universalChains Y).d 4 3).hom B3 B4 hB z hz N
  · exact M709SubdivisionSupport.cycle_subdivision_difference_is_boundary
      ((universalChains Y).d 4 3).hom ((universalChains Y).d 5 4).hom
      B3 B4 P3 P4 hB hP z hz N

private def subsetInclusion (Y : Type u) [TopologicalSpace Y] (U : Set Y) : C(↥U, Y) :=
  ⟨Subtype.val, continuous_subtype_val⟩
private abbrev inclusionMap (Y : Type u) [TopologicalSpace Y] (U : Set Y) :
    universalChains ↥U ⟶ universalChains Y :=
  universalChainFunctor.map (TopCat.ofHom (subsetInclusion Y U))
private abbrev coverSum (Y : Type u) [TopologicalSpace Y] (A B : Set Y) :
    universalChains ↥A ⊞ universalChains ↥B ⟶ universalChains Y :=
  biprod.desc (inclusionMap Y A) (inclusionMap Y B)
private abbrev coverImage (Y : Type u) [TopologicalSpace Y] (A B : Set Y) :=
  image (coverSum Y A B)
private abbrev coverImageInclusion (Y : Type u) [TopologicalSpace Y] (A B : Set Y) :
    coverImage Y A B ⟶ universalChains Y := image.ι (coverSum Y A B)
private def coverLeft (Y : Type u) [TopologicalSpace Y] (A B : Set Y) :
    universalChains ↥A ⟶ coverImage Y A B :=
  biprod.inl ≫ factorThruImage (coverSum Y A B)
private def coverRight (Y : Type u) [TopologicalSpace Y] (A B : Set Y) :
    universalChains ↥B ⟶ coverImage Y A B :=
  biprod.inr ≫ factorThruImage (coverSum Y A B)

private theorem coverLeft_factor (Y : Type u) [TopologicalSpace Y] (A B : Set Y) :
    coverLeft Y A B ≫ coverImageInclusion Y A B = inclusionMap Y A := by
  change (biprod.inl ≫ factorThruImage (coverSum Y A B)) ≫
    image.ι (coverSum Y A B) = inclusionMap Y A
  rw [Category.assoc, image.fac]
  exact biprod.inl_desc _ _
private theorem coverRight_factor (Y : Type u) [TopologicalSpace Y] (A B : Set Y) :
    coverRight Y A B ≫ coverImageInclusion Y A B = inclusionMap Y B := by
  change (biprod.inr ≫ factorThruImage (coverSum Y A B)) ≫
    image.ι (coverSum Y A B) = inclusionMap Y B
  rw [Category.assoc, image.fac]
  exact biprod.inr_desc _ _

private theorem generator_in_image_of_subset
    (Y : Type u) [TopologicalSpace Y] (A B U : Set Y)
    (j : universalChains ↥U ⟶ coverImage Y A B)
    (hj : j ≫ coverImageInclusion Y A B = inclusionMap Y U)
    (sigma : C(universalSimplex 4, Y)) (hSigma : Set.range sigma ⊆ U) :
    simplexGenerator Y 4 sigma ∈
      LinearMap.range ((coverImageInclusion Y A B).f 4).hom := by
  let sigmaU : C(universalSimplex 4, ↥U) :=
    ⟨fun w => ⟨sigma w, hSigma ⟨w, rfl⟩⟩,
      sigma.continuous.subtype_mk (fun w => hSigma ⟨w, rfl⟩)⟩
  refine ⟨(j.f 4).hom (simplexGenerator ↥U 4 sigmaU), ?_⟩
  have hc := congrArg
    (fun f : universalChains ↥U ⟶ universalChains Y =>
      (f.f 4).hom (simplexGenerator ↥U 4 sigmaU)) hj
  have hComp : (subsetInclusion Y U).comp sigmaU = sigma := by
    ext w
    rfl
  have hNat := simplexGenerator_naturality ↥U Y (subsetInclusion Y U) 4 sigmaU
  rw [hComp] at hNat
  have hc' : ((coverImageInclusion Y A B).f 4).hom
      ((j.f 4).hom (simplexGenerator ↥U 4 sigmaU)) =
      chainPush ↥U Y (subsetInclusion Y U) 4 (simplexGenerator ↥U 4 sigmaU) := by
    simpa only [HomologicalComplex.comp_f, ModuleCat.hom_comp,
      LinearMap.comp_apply, inclusionMap, chainPush] using hc
  exact hc'.trans hNat

private def coverFamily {Y : Type u} (A B : Set Y) : Set (Set Y) :=
  Set.ofPred (fun U : Set Y => U = A ∨ U = B)

private theorem small4_le_image (Y : Type u) [TopologicalSpace Y] (A B : Set Y) :
    small4 Y (coverFamily A B) ≤
      LinearMap.range ((coverImageInclusion Y A B).f 4).hom := by
  apply Submodule.span_le.mpr
  rintro _ ⟨sigma, ⟨U, hU, hSigma⟩, rfl⟩
  change U = A ∨ U = B at hU
  rcases hU with hUA | hUB
  · subst U
    exact generator_in_image_of_subset Y A B A (coverLeft Y A B)
      (coverLeft_factor Y A B) sigma hSigma
  · subst U
    exact generator_in_image_of_subset Y A B B (coverRight Y A B)
      (coverRight_factor Y A B) sigma hSigma

private theorem cycle_lifts_to_actual_image
    (Y : Type u) [TopologicalSpace Y] (A B : Set Y)
    (z : (universalChains Y).X 4)
    (zSmall : (universalChains Y).X 4)
    (hCycle : ((universalChains Y).d 4 3).hom zSmall = 0)
    (hSmall : zSmall ∈ small4 Y (coverFamily A B))
    (b : (universalChains Y).X 5)
    (hb : ((universalChains Y).d 5 4).hom b = z - zSmall) :
    ∃ s : (coverImage Y A B).X 4,
      ((coverImage Y A B).d 4 3).hom s = 0 ∧
      ∃ b : (universalChains Y).X 5,
        ((universalChains Y).d 5 4).hom b =
          z - ((coverImageInclusion Y A B).f 4).hom s := by
  obtain ⟨s, hs⟩ := small4_le_image Y A B hSmall
  refine ⟨s, ?_, b, ?_⟩
  · haveI : Mono ((coverImageInclusion Y A B).f 3) := inferInstance
    have hi := (ModuleCat.mono_iff_injective ((coverImageInclusion Y A B).f 3)).mp
      (inferInstance : Mono ((coverImageInclusion Y A B).f 3))
    apply hi
    have hc := congrArg
      (fun f : (coverImage Y A B).X 4 ⟶ (universalChains Y).X 3 => f.hom s)
      ((coverImageInclusion Y A B).comm 4 3)
    have hc' : ((coverImageInclusion Y A B).f 3).hom
        (((coverImage Y A B).d 4 3).hom s) =
        ((universalChains Y).d 4 3).hom
          (((coverImageInclusion Y A B).f 4).hom s) := by
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using hc.symm
    simpa only [hs, hCycle, map_zero] using hc'
  · simpa only [hs] using hb

end M761SmallImageInternal

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualSmallUnionH4Epi
open M761P4Author M761H4EpiFoundation M761SmallImageInternal

theorem actual_small_union_h4_epi :
let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
∀ (Y : Type u) [TopologicalSpace Y] (A B : Set Y),
  IsOpen A → IsOpen B → A ∪ B = Set.univ →
  let iA : TopCat.of ↥A ⟶ TopCat.of Y :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let iB : TopCat.of ↥B ⟶ TopCat.of Y :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let sumMap : C.obj (TopCat.of ↥A) ⊞ C.obj (TopCat.of ↥B) ⟶
      C.obj (TopCat.of Y) := biprod.desc (C.map iA) (C.map iB)
  Epi (HomologicalComplex.homologyMap (image.ι sumMap) 4) := by
  dsimp only
  have hPackage :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualSubdivisionDegreeFour.actual_subdivision_degree_four_extension.{u}
  dsimp only at hPackage
  obtain ⟨beta, _hbeta, B, _hBformula, _hBzero, _hBchain, _hBnatural, _hBsupport, _hBrange,
    P, _hPzero, _hPbase, _hPhigher, _hPnatural, _hPsupport, _hSmall,
    B4, _hB4formula, hB4chain, hB4natural, _hB4support, _hB4pow, hSmall4,
    P3, hP3hom, hP3natural, _hP3support⟩ := hPackage
  obtain ⟨P4, hP4hom, _hP4natural, _hP4support⟩ :=
    m761_construct_P4 (fun X _ => B X 3) B4 (fun X _ => P X 2) P3
      hB4chain hP3hom hB4natural hP3natural
  intro Y _ A Bset hA hB hCover
  change Epi (HomologicalComplex.homologyMap (coverImageInclusion Y A Bset) 4)
  have hFamilyOpen : ∀ U ∈ coverFamily A Bset, IsOpen U := by
    intro U hU
    change U = A ∨ U = Bset at hU
    rcases hU with rfl | rfl
    · exact hA
    · exact hB
  have hFamilyCover : ∀ y : Y, ∃ U ∈ coverFamily A Bset, y ∈ U := by
    intro y
    have hy : y ∈ A ∪ Bset := by
      rw [hCover]
      exact Set.mem_univ y
    rcases hy with hy | hy
    · exact ⟨A, Or.inl rfl, hy⟩
    · exact ⟨Bset, Or.inr rfl, hy⟩
  have hSmallActual : ∀ z : (universalChains Y).X 4,
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k → (B4 Y ^ k) z ∈ small4 Y (coverFamily A Bset) := by
    intro z
    exact hSmall4 Y (coverFamily A Bset) hFamilyOpen hFamilyCover z
  apply m761_epi_homologyMap_four_of_actual_cycle_lift
    (coverImage Y A Bset) (universalChains Y) (coverImageInclusion Y A Bset)
  intro z hz
  obtain ⟨zSmall, hzSmall, hSmall, b, hb⟩ :=
    cycle_small_representative4 Y (B Y 3) (B4 Y) (P3 Y) (P4 Y)
      (hB4chain Y) (hP4hom Y) (coverFamily A Bset) hSmallActual z hz
  exact cycle_lifts_to_actual_image Y A Bset z zSmall hzSmall hSmall b hb

end KnotHolonomy.ProofExecution20261021.Task0304ActualSmallUnionH4Epi
