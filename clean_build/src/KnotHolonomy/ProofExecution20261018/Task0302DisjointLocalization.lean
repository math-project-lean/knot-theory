import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.OpenExcision
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-! Two disjoint open neighbourhoods split the ORIGINAL relative integral
homology by the sum of the two ORIGINAL inclusion maps. The proof uses the
actual three-member small complex and its actual cokernel comparison.
No finite-fibre, Gauss degree, or full 03.02 Contract is asserted. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set Module
universe u
namespace KnotHolonomy.ProofExecution20261018.Task0302.DisjointLocalization
open DifferentialGeometry.Topology
attribute [local instance 2000] Prod.instModule
variable {X : Type u} [TopologicalSpace X]

private def neighbourhoods (U V : Set X) : Bool → Set X := fun b => if b then V else U
private def cover (A U V : Set X) : Option Bool → Set X
  | none => A
  | some b => neighbourhoods U V b
private abbrev localRelative (A W : Set X) := integralRelativeChains (subspaceIntersection A W)

private theorem small_decompose (n : ℕ) (A U V : Set X)
    (c : integralSingularSmallChains n (cover A U V)) :
    ∃ a : (integralSingularChains A).X n, ∃ b : (integralSingularChains U).X n,
      ∃ d : (integralSingularChains V).X n,
      (integralSingularChainMap (singularSubspaceInclusion A)).f n a +
        ((integralSingularChainMap (singularSubspaceInclusion U)).f n b +
          (integralSingularChainMap (singularSubspaceInclusion V)).f n d) = c.val := by
  have he : integralSingularSmallChains n (cover A U V) =
      integralSingularChainsIn n A ⊔ (integralSingularChainsIn n U ⊔ integralSingularChainsIn n V) := by
    apply le_antisymm
    · apply iSup_le
      intro i
      cases i with
      | none => exact le_sup_left
      | some b =>
        cases b
        · exact le_sup_of_le_right le_sup_left
        · exact le_sup_of_le_right le_sup_right
    · refine sup_le (le_iSup_of_le none le_rfl) (sup_le ?_ ?_)
      · exact le_iSup_of_le (some false) le_rfl
      · exact le_iSup_of_le (some true) le_rfl
  have hc := he.le c.property
  rw [Submodule.mem_sup] at hc
  obtain ⟨a, ha, e, he, hae⟩ := hc
  rw [Submodule.mem_sup] at he
  obtain ⟨b, hb, d, hd, hbd⟩ := he
  rw [integralSingularChainsIn_eq_range] at ha hb hd
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  obtain ⟨d', rfl⟩ := hd
  exact ⟨a', b', d', hbd.symm ▸ hae⟩

private theorem disjoint_carriers (n : ℕ) (A U V : Set X) (hUV : Disjoint U V)
    (c d : (integralSingularChains X).X n)
    (hc : c ∈ integralSingularChainsIn n U) (hd : d ∈ integralSingularChainsIn n V)
    (hcd : c + d ∈ integralSingularChainsIn n A) :
    c ∈ integralSingularChainsIn n A ∧ d ∈ integralSingularChainsIn n A := by
  simp only [integralSingularChainsIn_mem_iff] at hc hd hcd ⊢
  have hz (σ : integralSingularSimplex n X) :
      integralSingularChainRepr n X c σ = 0 ∨ integralSingularChainRepr n X d σ = 0 := by
    by_contra h
    obtain ⟨h₁, h₂⟩ := not_or.mp h
    obtain ⟨y, hy⟩ := range_nonempty (integralSingularSimplexEquiv n X σ)
    exact Set.disjoint_left.mp hUV (hc σ h₁ hy) (hd σ h₂ hy)
  constructor
  · intro σ hσ
    apply hcd σ
    simpa only [map_add, Finsupp.add_apply, (hz σ).resolve_left hσ, add_zero] using hσ
  · intro σ hσ
    apply hcd σ
    simpa only [map_add, Finsupp.add_apply, (hz σ).resolve_right hσ, zero_add] using hσ

private theorem small_square (A U V : Set X) (b : Bool) :
    integralSingularChainMap (singularSubspaceInclusion (subspaceIntersection A (neighbourhoods U V b))) ≫
      integralSingularChainToSmall (cover A U V) (some b) =
    integralSingularChainMap (singularPairRestriction (singularSubspaceInclusion (neighbourhoods U V b))
      (subspaceIntersection_mapsTo A (neighbourhoods U V b))) ≫
      integralSingularChainToSmall (cover A U V) none := by
  apply (cancel_mono (integralSingularSmallInclusion (cover A U V))).mp
  simp only [Category.assoc, integralSingularChainToSmall_inclusion]
  exact integralSingularChainMap_pair_square _ _

private def smallMap (A U V : Set X) (b : Bool) :
    localRelative A (neighbourhoods U V b) ⟶ integralSmallRelativeChains (cover A U V) none :=
  cokernel.map _ _ (integralSingularChainMap (singularPairRestriction
    (singularSubspaceInclusion (neighbourhoods U V b))
      (subspaceIntersection_mapsTo A (neighbourhoods U V b))))
    (integralSingularChainToSmall (cover A U V) (some b)) (small_square A U V b)

private theorem smallMap_π (n : ℕ) (A U V : Set X) (b : Bool)
    (c : (integralSingularChains (neighbourhoods U V b)).X n) :
    (smallMap A U V b).f n ((cokernel.π (integralSingularChainMap
      (singularSubspaceInclusion (subspaceIntersection A (neighbourhoods U V b))))).f n c) =
    (cokernel.π (integralSingularChainToSmall (cover A U V) none)).f n
      ((integralSingularChainToSmall (cover A U V) (some b)).f n c) :=
  chainCokernelMap_π
    (integralSingularChainMap
      (singularSubspaceInclusion (subspaceIntersection A (neighbourhoods U V b))))
    (integralSingularChainToSmall (cover A U V) none)
    (integralSingularChainMap (singularPairRestriction
      (singularSubspaceInclusion (neighbourhoods U V b))
      (subspaceIntersection_mapsTo A (neighbourhoods U V b))))
    (integralSingularChainToSmall (cover A U V) (some b)) (small_square A U V b) n c

private def smallSum (A U V : Set X) :
    localRelative A U ⊞ localRelative A V ⟶ integralSmallRelativeChains (cover A U V) none :=
  biprod.desc (smallMap A U V false) (smallMap A U V true)

private def smallSumAt (n : ℕ) (A U V : Set X) :
    (localRelative A U).X n × (localRelative A V).X n →ₗ[ℤ]
      (integralSmallRelativeChains (cover A U V) none).X n :=
  ((smallMap A U V false).f n).hom.coprod ((smallMap A U V true).f n).hom

private theorem smallSumAt_bijective (n : ℕ) (A U V : Set X) (hUV : Disjoint U V) :
    Function.Bijective (smallSumAt n A U V) := by
  constructor
  · apply (injective_iff_map_eq_zero (smallSumAt n A U V)).mpr
    rintro ⟨x, y⟩ hz
    obtain ⟨c, rfl⟩ := chainCokernelπ_surjective (integralSingularChainMap
      (singularSubspaceInclusion (subspaceIntersection A U))) n x
    obtain ⟨d, rfl⟩ := chainCokernelπ_surjective (integralSingularChainMap
      (singularSubspaceInclusion (subspaceIntersection A V))) n y
    change (smallMap A U V false).f n _ + (smallMap A U V true).f n _ = 0 at hz
    erw [smallMap_π n A U V false c, smallMap_π n A U V true d] at hz
    have hz' : (cokernel.π (integralSingularChainToSmall (cover A U V) none)).f n
        ((integralSingularChainToSmall (cover A U V) (some false)).f n c +
          (integralSingularChainToSmall (cover A U V) (some true)).f n d) = 0 :=
      (((cokernel.π (integralSingularChainToSmall (cover A U V) none)).f n).hom.map_add _ _).trans hz
    obtain ⟨a, ha⟩ := (chainCokernelπ_eq_zero_iff
      (integralSingularChainToSmall (cover A U V) none) n _).mp hz'
    have hA : (integralSingularChainMap (singularSubspaceInclusion U)).f n c +
        (integralSingularChainMap (singularSubspaceInclusion V)).f n d ∈
        integralSingularChainsIn n A := by
      rw [integralSingularChainsIn_eq_range]
      exact ⟨a, congrArg Subtype.val ha⟩
    have hU : (integralSingularChainMap (singularSubspaceInclusion U)).f n c ∈
        integralSingularChainsIn n U := by
      rw [integralSingularChainsIn_eq_range]
      exact ⟨c, rfl⟩
    have hV : (integralSingularChainMap (singularSubspaceInclusion V)).f n d ∈
        integralSingularChainsIn n V := by
      rw [integralSingularChainsIn_eq_range]
      exact ⟨d, rfl⟩
    have hs := disjoint_carriers n A U V hUV _ _ hU hV hA
    have hcz : (cokernel.π (integralSingularChainMap
        (singularSubspaceInclusion (subspaceIntersection A U)))).f n c = 0 := by
      apply (chainCokernelπ_eq_zero_iff _ n c).mpr
      have hmem := (integralSingularChainsIn_subspace_iff n A U c).mpr hs.1
      rw [integralSingularChainsIn_eq_range] at hmem
      exact hmem
    have hdz : (cokernel.π (integralSingularChainMap
        (singularSubspaceInclusion (subspaceIntersection A V)))).f n d = 0 := by
      apply (chainCokernelπ_eq_zero_iff _ n d).mpr
      have hmem := (integralSingularChainsIn_subspace_iff n A V d).mpr hs.2
      rw [integralSingularChainsIn_eq_range] at hmem
      exact hmem
    exact Prod.ext hcz hdz
  · intro z
    obtain ⟨c, rfl⟩ := chainCokernelπ_surjective (integralSingularChainToSmall (cover A U V) none) n z
    obtain ⟨a, b, d, habd⟩ := small_decompose n A U V c
    refine ⟨⟨(cokernel.π (integralSingularChainMap
      (singularSubspaceInclusion (subspaceIntersection A U)))).f n b,
      (cokernel.π (integralSingularChainMap
        (singularSubspaceInclusion (subspaceIntersection A V)))).f n d⟩, ?_⟩
    change (smallMap A U V false).f n _ + (smallMap A U V true).f n _ = _
    erw [smallMap_π n A U V false b, smallMap_π n A U V true d]
    refine (((cokernel.π (integralSingularChainToSmall (cover A U V) none)).f n).hom.map_add
      ((integralSingularChainToSmall (cover A U V) (some false)).f n b)
      ((integralSingularChainToSmall (cover A U V) (some true)).f n d)).symm.trans ?_
    symm
    apply (chainCokernelπ_eq_iff (integralSingularChainToSmall (cover A U V) none) n c _).mpr
    refine ⟨a, ?_⟩
    apply Subtype.ext
    change (integralSingularChainMap (singularSubspaceInclusion A)).f n a =
      c.val - ((integralSingularChainMap (singularSubspaceInclusion U)).f n b +
        (integralSingularChainMap (singularSubspaceInclusion V)).f n d)
    rw [← habd]
    abel

private theorem product_desc {M N P : ModuleCat.{u} ℤ} (f : M ⟶ P) (g : N ⟶ P) :
    (ModuleCat.biprodIsoProd M N).inv ≫ biprod.desc f g = ModuleCat.ofHom (f.hom.coprod g.hom) := by
  simp only [biprod.desc_eq, Preadditive.comp_add, ← Category.assoc,
    ModuleCat.biprodIsoProd_inv_comp_fst, ModuleCat.biprodIsoProd_inv_comp_snd]
  rfl

private theorem smallSum_isIso (A U V : Set X) (hUV : Disjoint U V) : IsIso (smallSum A U V) := by
  have hcomp (n : ℕ) : IsIso ((smallSum A U V).f n) := by
    let e := HomologicalComplex.biprodXIso (localRelative A U) (localRelative A V) n ≪≫
      ModuleCat.biprodIsoProd ((localRelative A U).X n) ((localRelative A V).X n)
    have he : e.inv ≫ (smallSum A U V).f n = ModuleCat.ofHom (smallSumAt n A U V) := by
      change ((ModuleCat.biprodIsoProd _ _).inv ≫
        (HomologicalComplex.biprodXIso _ _ n).inv) ≫ (smallSum A U V).f n = _
      rw [Category.assoc]
      have hd : (HomologicalComplex.biprodXIso _ _ n).inv ≫ (smallSum A U V).f n =
          biprod.desc ((smallMap A U V false).f n) ((smallMap A U V true).f n) := by
        apply biprod.hom_ext' <;> simp [Category.assoc, smallSum]
      rw [hd, product_desc]
      rfl
    haveI : IsIso (ModuleCat.ofHom (smallSumAt n A U V)) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr (smallSumAt_bijective n A U V hUV)
    haveI : IsIso (e.inv ≫ (smallSum A U V).f n) := by
      rw [he]
      infer_instance
    have hi : IsIso (e.hom ≫ (e.inv ≫ (smallSum A U V).f n)) := inferInstance
    simpa only [Iso.hom_inv_id_assoc] using hi
  letI := hcomp
  exact HomologicalComplex.Hom.isIso_of_components _

private theorem smallMap_comparison (A U V : Set X) (b : Bool) :
    smallMap A U V b ≫ integralSmallRelativeComparison (cover A U V) none =
      integralRelativeChainMap (singularSubspaceInclusion (neighbourhoods U V b))
        (subspaceIntersection_mapsTo A (neighbourhoods U V b)) := by
  apply (cancel_epi (cokernel.π (integralSingularChainMap
    (singularSubspaceInclusion (subspaceIntersection A (neighbourhoods U V b)))))).mp
  simp only [Category.assoc, smallMap, integralSmallRelativeComparison,
    integralRelativeChainMap, cokernel.π_desc_assoc, cokernel.π_desc]
  rw [← Category.assoc, integralSingularChainToSmall_inclusion]
  rfl

private theorem inclusionSum_quasiIso (A U V : Set X)
    (hA : IsOpen A) (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hc : A ∪ U ∪ V = univ) :
    QuasiIso (biprod.desc
      (integralRelativeChainMap (singularSubspaceInclusion U) (subspaceIntersection_mapsTo A U))
      (integralRelativeChainMap (singularSubspaceInclusion V) (subspaceIntersection_mapsTo A V))) := by
  have hopen : ∀ i, IsOpen (cover A U V i) := by
    intro i
    cases i with
    | none => exact hA
    | some b => cases b <;> assumption
  have hcover : ∀ x, ∃ i, x ∈ cover A U V i := by
    intro x
    have hx : x ∈ A ∪ U ∪ V := hc.symm ▸ mem_univ x
    rcases hx with (hx | hx) | hx
    · exact ⟨none, hx⟩
    · exact ⟨some false, hx⟩
    · exact ⟨some true, hx⟩
  haveI := smallSum_isIso A U V hUV
  haveI := integralSmallRelativeComparison_quasiIso (cover A U V) none hopen hcover
  have he : smallSum A U V ≫ integralSmallRelativeComparison (cover A U V) none =
      biprod.desc
        (integralRelativeChainMap (singularSubspaceInclusion U) (subspaceIntersection_mapsTo A U))
        (integralRelativeChainMap (singularSubspaceInclusion V) (subspaceIntersection_mapsTo A V)) := by
    apply biprod.hom_ext' <;> simp [smallSum, ← Category.assoc, smallMap_comparison, neighbourhoods]
  rw [← he]
  infer_instance

/-- The two actual inclusion-induced homomorphisms, added on the product. -/
def disjointRelativeSum (n : ℕ) (A U V : Set X) :
    integralRelativeHomology n (subspaceIntersection A U) ×
      integralRelativeHomology n (subspaceIntersection A V) →ₗ[ℤ] integralRelativeHomology n A :=
  (integralRelativeHomologyMap n (singularSubspaceInclusion U) (subspaceIntersection_mapsTo A U)).coprod
    (integralRelativeHomologyMap n (singularSubspaceInclusion V) (subspaceIntersection_mapsTo A V))

/-- Disjoint open neighbourhoods covering the complement give an actual split
in every degree, with the original relative complexes and original pair maps. -/
theorem disjointRelativeSum_bijective (n : ℕ) (A U V : Set X)
    (hA : IsOpen A) (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hc : A ∪ U ∪ V = univ) : Function.Bijective (disjointRelativeSum n A U V) := by
  let K := localRelative A U
  let L := localRelative A V
  let f := integralRelativeChainMap (singularSubspaceInclusion U) (subspaceIntersection_mapsTo A U)
  let g := integralRelativeChainMap (singularSubspaceInclusion V) (subspaceIntersection_mapsTo A V)
  let F := HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) n
  letI : PreservesBinaryBiproduct K L F := preservesBinaryBiproduct_of_preservesBiproduct F K L
  haveI : QuasiIso (biprod.desc f g) := inclusionSum_quasiIso A U V hA hU hV hUV hc
  haveI : IsIso (F.map (biprod.desc f g)) := by
    change IsIso (HomologicalComplex.homologyMap (biprod.desc f g) n)
    exact (quasiIsoAt_iff_isIso_homologyMap _ n).mp inferInstance
  have he : (ModuleCat.biprodIsoProd (F.obj K) (F.obj L)).inv ≫
      (F.mapBiprod K L).inv ≫ F.map (biprod.desc f g) =
      ModuleCat.ofHom (disjointRelativeSum n A U V) := by
    rw [biprod.mapBiprod_inv_map_desc, product_desc]
    rfl
  haveI : IsIso (ModuleCat.ofHom (disjointRelativeSum n A U V)) := by
    rw [← he]
    infer_instance
  exact (ConcreteCategory.isIso_iff_bijective
    (ModuleCat.ofHom (disjointRelativeSum n A U V))).mp inferInstance

/-- An equivalence whose forward map is exactly the sum of original pair maps. -/
def disjointRelativeEquiv (n : ℕ) (A U V : Set X)
    (hA : IsOpen A) (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hc : A ∪ U ∪ V = univ) :
    (integralRelativeHomology n (subspaceIntersection A U) ×
      integralRelativeHomology n (subspaceIntersection A V)) ≃ₗ[ℤ] integralRelativeHomology n A :=
  LinearEquiv.ofBijective (disjointRelativeSum n A U V)
    (disjointRelativeSum_bijective n A U V hA hU hV hUV hc)

/-- No generator or summand map is redefined by the equivalence. -/
theorem disjointRelativeEquiv_apply (n : ℕ) (A U V : Set X)
    (hA : IsOpen A) (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hc : A ∪ U ∪ V = univ)
    (x : integralRelativeHomology n (subspaceIntersection A U))
    (y : integralRelativeHomology n (subspaceIntersection A V)) :
    disjointRelativeEquiv n A U V hA hU hV hUV hc (x, y) =
      integralRelativeHomologyMap n (singularSubspaceInclusion U) (subspaceIntersection_mapsTo A U) x +
      integralRelativeHomologyMap n (singularSubspaceInclusion V) (subspaceIntersection_mapsTo A V) y := rfl

#check disjointRelativeSum
#check disjointRelativeSum_bijective
#check disjointRelativeEquiv
#check disjointRelativeEquiv_apply
#print axioms disjointRelativeSum
#print axioms disjointRelativeSum_bijective
#print axioms disjointRelativeEquiv
#print axioms disjointRelativeEquiv_apply
#print smallSumAt_bijective
#print disjointRelativeSum_bijective
end KnotHolonomy.ProofExecution20261018.Task0302.DisjointLocalization
