import KnotHolonomy.ProofExecution20261021.Task0304ActualSubdivisionDegreeFour
import KnotHolonomy.ProofExecution20261021.Task0304ActualSmallFullH2Comparison
import KnotHolonomy.ProofExecution20261021.Task0304ActualSphereSmallChainShortExact
import KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair
import KnotHolonomy.ProofExecution20261021.Task0304ActualEuclideanRelativeH3
import Batteries.Tactic.OpenPrivate

/-! Actual rational relative H3 excision at a point.
The relative map is fixed by the literal quotient/inclusion diagram.
Verification status belongs to the source/runtime metadata; no native run is made here. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Convexity
open scoped BigOperators Simplicial
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair

namespace M669Internal
private abbrev qR : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
private abbrev qC : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj qR.{u}
private abbrev qChains (X : Type u) [TopologicalSpace X] := qC.{u}.obj (TopCat.of X)
end M669Internal

/- AUTHOR support fragment for M669, not an independent review.
   Required imports in the enclosing file:
     import KnotHolonomy.ProofExecution20261021.Task0304ActualSubdivisionDegreeFour
     import KnotHolonomy.ProofExecution20261021.Task0304ActualSmallFullH2Comparison
     import Batteries.Tactic.OpenPrivate
   The enclosing file declares universe u. No Lean execution accompanies this draft.
   Only M644's index-fixed categorical bridge is copied and reindexed;
   the general module/telescope arguments remain imported private theorems. -/
namespace M669H3Internal

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

open private actualR actualC actualChains actualInclusion inclusionDegree actualSum
  actualSmall actualSmall_two_range small_is_actual_image_range map_mem_sup
  cycle_has_small_representative small_cycle_boundary_has_small_chain
  from KnotHolonomy.ProofExecution20261021.Task0304ActualSmallFullH2Comparison

private noncomputable def m669_cycleOf3
    (K : ChainComplex (ModuleCat.{u} ℚ) ℕ)
    (x : K.X 3) (hx : K.d 3 2 x = 0) : K.cycles 3 :=
  (K.cyclesIsoSc' 4 3 2 (by simp) (by simp)).inv
    ((K.sc' 4 3 2).moduleCatCyclesIso.inv
      (⟨x, hx⟩ : LinearMap.ker (K.d 3 2).hom))

private lemma m669_i_cycleOf3
    (K : ChainComplex (ModuleCat.{u} ℚ) ℕ)
    (x : K.X 3) (hx : K.d 3 2 x = 0) :
    K.iCycles 3 (m669_cycleOf3 K x hx) = x := by
  change (((K.sc' 4 3 2).moduleCatCyclesIso.inv ≫
    (K.cyclesIsoSc' 4 3 2 (by simp) (by simp)).inv ≫ K.iCycles 3)
    (⟨x, hx⟩ : LinearMap.ker (K.d 3 2).hom)) = x
  rw [HomologicalComplex.cyclesIsoSc'_inv_iCycles,
    ShortComplex.moduleCatCyclesIso_inv_iCycles]
  rfl

private lemma m669_cycle_closed3
    (K : ChainComplex (ModuleCat.{u} ℚ) ℕ) (z : K.cycles 3) :
    K.d 3 2 (K.iCycles 3 z) = 0 := by
  change ((K.iCycles 3 ≫ K.d 3 2) z) = 0
  rw [HomologicalComplex.iCycles_d]
  rfl

private lemma m669_homologyPi_eq_zero_iff_boundary3
    (K : ChainComplex (ModuleCat.{u} ℚ) ℕ) (z : K.cycles 3) :
    K.homologyπ 3 z = 0 ↔
      ∃ b : K.X 4, K.iCycles 3 z = K.d 4 3 b := by
  have hι : Function.Injective (K.homologyι 3) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have hcomp : K.homologyι 3 (K.homologyπ 3 z) =
      K.pOpcycles 3 (K.iCycles 3 z) := by
    change ((K.homologyπ 3 ≫ K.homologyι 3) z) =
      ((K.iCycles 3 ≫ K.pOpcycles 3) z)
    rw [HomologicalComplex.homology_π_ι]
  have hboundary : K.pOpcycles 3 (K.iCycles 3 z) = 0 ↔
      ∃ b : K.X 4, K.iCycles 3 z = K.d 4 3 b := by
    let e : K.opcycles 3 ≅ (K.sc' 4 3 2).opcycles :=
      K.opcyclesIsoSc' 4 3 2 (by simp) (by simp)
    have he : Function.Injective e.hom :=
      (ModuleCat.mono_iff_injective e.hom).1 inferInstance
    have htransport : e.hom (K.pOpcycles 3 (K.iCycles 3 z)) =
        (K.sc' 4 3 2).pOpcycles (K.iCycles 3 z) := by
      change ((K.pOpcycles 3 ≫
        (K.opcyclesIsoSc' 4 3 2 (by simp) (by simp)).hom)
        (K.iCycles 3 z)) = (K.sc' 4 3 2).pOpcycles (K.iCycles 3 z)
      rw [HomologicalComplex.pOpcycles_opcyclesIsoSc'_hom]
      rfl
    have hzeroiff : K.pOpcycles 3 (K.iCycles 3 z) = 0 ↔
        (K.sc' 4 3 2).pOpcycles (K.iCycles 3 z) = 0 := by
      constructor
      · intro h
        rw [← htransport, h, map_zero]
      · intro h
        apply he
        rw [map_zero, htransport]
        exact h
    rw [hzeroiff, ShortComplex.moduleCat_pOpcycles_eq_zero_iff]
    change (∃ b : K.X 4, K.d 4 3 b = K.iCycles 3 z) ↔ _
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨b, hb.symm⟩
    · rintro ⟨b, hb⟩
      exact ⟨b, hb.symm⟩
  constructor
  · intro hz
    apply hboundary.1
    rw [← hcomp, hz, map_zero]
  · intro hz
    apply hι
    rw [map_zero, hcomp]
    exact hboundary.2 hz

private lemma m669_isIso_homologyMap3_of_cycle_surj_boundary_reflection
    {K L : ChainComplex (ModuleCat.{u} ℚ) ℕ} (f : K ⟶ L)
    (hsurj : ∀ z : L.X 3, L.d 3 2 z = 0 →
      ∃ a : K.X 3, K.d 3 2 a = 0 ∧
        ∃ y : L.X 4, f.f 3 a - z = L.d 4 3 y)
    (hinj : ∀ a : K.X 3, K.d 3 2 a = 0 →
      (∃ y : L.X 4, f.f 3 a = L.d 4 3 y) →
        ∃ b : K.X 4, a = K.d 4 3 b) :
    IsIso (HomologicalComplex.homologyMap f 3) := by
  have hπ : ∀ z : K.cycles 3,
      HomologicalComplex.homologyMap f 3 (K.homologyπ 3 z) =
        L.homologyπ 3 (HomologicalComplex.cyclesMap f 3 z) := by
    intro z
    change ((K.homologyπ 3 ≫ HomologicalComplex.homologyMap f 3) z) =
      ((HomologicalComplex.cyclesMap f 3 ≫ L.homologyπ 3) z)
    rw [HomologicalComplex.homologyπ_naturality]
  have hi : ∀ z : K.cycles 3,
      L.iCycles 3 (HomologicalComplex.cyclesMap f 3 z) = f.f 3 (K.iCycles 3 z) := by
    intro z
    change ((HomologicalComplex.cyclesMap f 3 ≫ L.iCycles 3) z) =
      ((K.iCycles 3 ≫ f.f 3) z)
    rw [HomologicalComplex.cyclesMap_i]
  have hKπ : Function.Surjective (K.homologyπ 3) :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  have hLπ : Function.Surjective (L.homologyπ 3) :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  have hmap_surj : Function.Surjective (HomologicalComplex.homologyMap f 3) := by
    intro η
    obtain ⟨z, rfl⟩ := hLπ η
    obtain ⟨a, ha, y, hy⟩ := hsurj (L.iCycles 3 z) (m669_cycle_closed3 L z)
    let az : K.cycles 3 := m669_cycleOf3 K a ha
    have haz : K.iCycles 3 az = a := m669_i_cycleOf3 K a ha
    have hz0 : L.homologyπ 3 (HomologicalComplex.cyclesMap f 3 az - z) = 0 := by
      apply (m669_homologyPi_eq_zero_iff_boundary3 L _).2
      refine ⟨y, ?_⟩
      rw [map_sub, hi, haz]
      exact hy
    refine ⟨K.homologyπ 3 az, ?_⟩
    rw [hπ]
    apply sub_eq_zero.mp
    simpa only [map_sub] using hz0
  have hmap_inj : Function.Injective (HomologicalComplex.homologyMap f 3) := by
    intro η θ hηθ
    obtain ⟨z, rfl⟩ := hKπ η
    obtain ⟨w, rfl⟩ := hKπ θ
    have htarget : L.homologyπ 3 (HomologicalComplex.cyclesMap f 3 (z - w)) = 0 := by
      rw [← hπ]
      simpa only [map_sub] using (sub_eq_zero.mpr hηθ)
    obtain ⟨y, hy⟩ := (m669_homologyPi_eq_zero_iff_boundary3 L _).1 htarget
    have hraw : f.f 3 (K.iCycles 3 (z - w)) = L.d 4 3 y := by
      rw [← hi]
      exact hy
    obtain ⟨b, hb⟩ := hinj (K.iCycles 3 (z - w))
      (m669_cycle_closed3 K (z - w)) ⟨y, hraw⟩
    have hz0 : K.homologyπ 3 (z - w) = 0 :=
      (m669_homologyPi_eq_zero_iff_boundary3 K _).2 ⟨b, hb⟩
    apply sub_eq_zero.mp
    simpa only [map_sub] using hz0
  let e : K.homology 3 ≃ₗ[ℚ] L.homology 3 :=
    { (HomologicalComplex.homologyMap f 3).hom,
      Equiv.ofBijective (HomologicalComplex.homologyMap f 3) ⟨hmap_inj, hmap_surj⟩ with }
  change IsIso e.toModuleIso.hom
  infer_instance

/-- Internal actual-chain-map criterion. Every algebraic input is supplied below
from ONE M664 family; the small chain complex remains the literal image object. -/
private theorem m669_subdivision_h3_iso
    {K L : ChainComplex (ModuleCat.{u} ℚ) ℕ} (i : K ⟶ L)
    (hi : ∀ n : ℕ, Function.Injective ((i.f n).hom))
    (B2 : Module.End ℚ (L.X 2)) (B3 : Module.End ℚ (L.X 3))
    (B4 : Module.End ℚ (L.X 4))
    (P2 : L.X 2 →ₗ[ℚ] L.X 3) (P3 : L.X 3 →ₗ[ℚ] L.X 4)
    (hcomm3 : ((L.d 3 2).hom).comp B3 = B2.comp ((L.d 3 2).hom))
    (hcomm4 : ((L.d 4 3).hom).comp B4 = B3.comp ((L.d 4 3).hom))
    (hP : ((L.d 4 3).hom).comp P3 + P2.comp ((L.d 3 2).hom) =
      LinearMap.id (R := ℚ) (M := L.X 3) - B3)
    (hBsmall : ∀ z ∈ LinearMap.range ((i.f 3).hom),
      B3 z ∈ LinearMap.range ((i.f 3).hom))
    (hPsmall : ∀ z ∈ LinearMap.range ((i.f 3).hom),
      P3 z ∈ LinearMap.range ((i.f 4).hom))
    (hevent3 : ∀ z : L.X 3, ∃ N : ℕ,
      (B3 ^ N) z ∈ LinearMap.range ((i.f 3).hom))
    (hevent4 : ∀ y : L.X 4, ∃ N : ℕ,
      (B4 ^ N) y ∈ LinearMap.range ((i.f 4).hom)) :
    IsIso (HomologicalComplex.homologyMap i 3) := by
  have hmap_d (n m : ℕ) (a : K.X n) :
      (i.f m).hom ((K.d n m).hom a) = (L.d n m).hom ((i.f n).hom a) := by
    exact congrArg (fun f : K.X n ⟶ L.X m => f.hom a) (i.comm n m).symm
  apply m669_isIso_homologyMap3_of_cycle_surj_boundary_reflection i
  · intro z hz
    obtain ⟨z', hzS, hzcycle, y, hy⟩ :=
      cycle_has_small_representative (L.d 3 2).hom (L.d 4 3).hom
        B2 B3 P2 P3 hcomm3 hP (LinearMap.range ((i.f 3).hom)) hz (hevent3 z)
    obtain ⟨a, ha⟩ := hzS
    have hac : (K.d 3 2).hom a = 0 := by
      apply hi 2
      rw [map_zero,hmap_d,ha]
      exact hzcycle
    refine ⟨a,hac,-y,?_⟩
    change (i.f 3).hom a - z = (L.d 4 3).hom (-y)
    rw [ha,map_neg]
    have hh : z' - z = -((L.d 4 3).hom y) := by
      rw [← hy]
      abel
    exact hh
  · intro a ha hboundary
    obtain ⟨y, hy⟩ := hboundary
    have hzcycle : (L.d 3 2).hom ((i.f 3).hom a) = 0 := by
      rw [← hmap_d,ha,map_zero]
    obtain ⟨b,hb,hbd⟩ := small_cycle_boundary_has_small_chain
      (L.d 3 2).hom (L.d 4 3).hom B2 B3 B4 P2 P3
      hcomm3 hcomm4 hP (LinearMap.range ((i.f 3).hom))
      (LinearMap.range ((i.f 4).hom)) hBsmall hPsmall
      (show (i.f 3).hom a ∈ LinearMap.range ((i.f 3).hom) from ⟨a,rfl⟩)
      hzcycle hy.symm (hevent4 y)
    obtain ⟨b', hb'⟩ := hb
    refine ⟨b', ?_⟩
    apply hi 3
    rw [hmap_d,hb']
    exact hbd.symm


private theorem actual_small_full_h3_comparison :
let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
∀ (X : Type u) [TopologicalSpace X] (U V : Set X),
  IsOpen U → IsOpen V → U ∪ V = Set.univ →
  let iU : TopCat.of ↥U ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let iV : TopCat.of ↥V ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let s : (C.obj (TopCat.of ↥U)) ⊞ (C.obj (TopCat.of ↥V)) ⟶
      C.obj (TopCat.of X) := biprod.desc (C.map iU) (C.map iV)
  IsIso ((HomologicalComplex.homologyFunctor (ModuleCat.{u} ℚ)
    (ComplexShape.down ℕ) 3).map (CategoryTheory.Limits.image.ι s)) := by
  classical
  dsimp only
  obtain ⟨β, hβ, B, oldBformula, oldBzero, oldBchain, oldBnatural,
      oldBsupport, oldBrange, P, oldPzero, oldPbase, oldPhigher,
      oldPnatural, oldPsupport, oldeventual, B4, B4formula, B4chain,
      B4natural, B4support, B4powers, neweventual4, P3, P3homotopy,
      P3natural, P3support⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualSubdivisionDegreeFour.actual_subdivision_degree_four_extension.{u}
  intro X instX U V hU hV hCover
  change IsIso (HomologicalComplex.homologyMap (image.ι (actualSum X U V)) 3)
  let i := image.ι (actualSum X U V)
  let S : (n : ℕ) → Submodule ℚ ((actualChains X).X n) :=
    fun n => LinearMap.range ((i.f n).hom)
  have hS (n : ℕ) : S n =
      LinearMap.range (inclusionDegree X U n) ⊔
        LinearMap.range (inclusionDegree X V n) :=
    (small_is_actual_image_range X U V n).symm.trans (actualSmall_two_range X U V n)
  have hBsmall3 : ∀ z ∈ S 3, B X 3 z ∈ S 3 := by
    simpa only [hS 3, inclusionDegree, actualInclusion, actualChains, actualC, actualR] using
      (map_mem_sup (B X 3) _ _ _ _
        (oldBsupport X U 3 (by decide)) (oldBsupport X V 3 (by decide)))
  have hPsmall3 : ∀ z ∈ S 3, P3 X z ∈ S 4 := by
    simpa only [hS 3, hS 4, inclusionDegree, actualInclusion, actualChains, actualC, actualR] using
      (map_mem_sup (P3 X) _ _ _ _ (P3support X U) (P3support X V))
  have hOpen : ∀ A ∈ ({U,V} : Set (Set X)), IsOpen A := by
    intro A hA
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA
    rcases hA with rfl | rfl
    · exact hU
    · exact hV
  have hCov : ∀ x : X, ∃ A ∈ ({U,V} : Set (Set X)), x ∈ A := by
    intro x
    have hx : x ∈ U ∪ V := by rw [hCover]; trivial
    rcases hx with hx | hx
    · exact ⟨U, by simp, hx⟩
    · exact ⟨V, by simp, hx⟩
  have hEvent3 (z : (actualChains X).X 3) :
      ∃ N : ℕ, ((B X 3) ^ N) z ∈ S 3 := by
    obtain ⟨N, hN⟩ := oldeventual X {U,V} hOpen hCov 3 (by decide) z
    refine ⟨N, ?_⟩
    have hz := hN N (Nat.le_refl N)
    change ((B X 3) ^ N) z ∈ actualSmall X {U,V} 3 at hz
    rw [small_is_actual_image_range X U V 3] at hz
    exact hz
  have hEvent4 (z : (actualChains X).X 4) :
      ∃ N : ℕ, ((B4 X) ^ N) z ∈ S 4 := by
    obtain ⟨N, hN⟩ := neweventual4 X {U,V} hOpen hCov z
    refine ⟨N, ?_⟩
    have hz := hN N (Nat.le_refl N)
    change ((B4 X) ^ N) z ∈ actualSmall X {U,V} 4 at hz
    rw [small_is_actual_image_range X U V 4] at hz
    exact hz
  have hi : ∀ n : ℕ, Function.Injective ((i.f n).hom) := by
    intro n
    haveI : Mono (i.f n) := inferInstance
    exact (ModuleCat.mono_iff_injective _).mp inferInstance
  exact m669_subdivision_h3_iso i hi (B X 2) (B X 3) (B4 X)
    (P X 2) (P3 X) (oldBchain X 2 (by decide)) (B4chain X)
    (P3homotopy X) hBsmall3 hPsmall3 hEvent3 hEvent4

end M669H3Internal

/-! M669 AUTHOR support: actual generic rational MV row and literal subtype comparison.
Requires the main imports of M575 and Batteries.Tactic.OpenPrivate, universe u,
and the main noncomputable section. This is unelaborated source; native/import/
printer/probe/test runs are zero. -/

namespace M669MVInternal
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair

open private actualChainFunctorQ actualChainInclusion actualSmallSum
  actualOverlapDifference actualSubsetToSubset actualSmallSum_kernel_eq_overlap_range
  from KnotHolonomy.ProofExecution20261021.Task0304ActualSphereSmallChainExactness
open private imageSum_shortExact
  from KnotHolonomy.ProofExecution20261021.Task0304ActualSphereSmallChainShortExact

/-- The actual generic two-subset MV row, with no exactness/provider input. -/
private theorem m669_actual_two_subset_small_shortExact
    (X : Type u) [TopologicalSpace X] (U V : Set X) :
    let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
    let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
      (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
    let iU : TopCat.of ↥U ⟶ TopCat.of X := actualSubsetInclusion X U
    let iV : TopCat.of ↥V ⟶ TopCat.of X := actualSubsetInclusion X V
    let kU : TopCat.of ↥(U ∩ V) ⟶ TopCat.of ↥U :=
      actualSubsetToSubset X (U ∩ V) U (fun _ hx => hx.1)
    let kV : TopCat.of ↥(U ∩ V) ⟶ TopCat.of ↥V :=
      actualSubsetToSubset X (U ∩ V) V (fun _ hx => hx.2)
    let f := biprod.desc (C.map iU) (C.map iV)
    let tau := biprod.lift (C.map kU) (-(C.map kV))
    let sigma := factorThruImage f
    ∃ hzero : tau ≫ sigma = 0,
      (ShortComplex.mk tau sigma hzero).ShortExact := by
  dsimp only
  let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ := actualChainFunctorQ.{u}
  let iU : TopCat.of ↥U ⟶ TopCat.of X := actualSubsetInclusion X U
  let iV : TopCat.of ↥V ⟶ TopCat.of X := actualSubsetInclusion X V
  let kU : TopCat.of ↥(U ∩ V) ⟶ TopCat.of ↥U :=
    actualSubsetToSubset X (U ∩ V) U (fun _ hx => hx.1)
  let kV : TopCat.of ↥(U ∩ V) ⟶ TopCat.of ↥V :=
    actualSubsetToSubset X (U ∩ V) V (fun _ hx => hx.2)
  have hcomm : C.map kU ≫ C.map iU = C.map kV ≫ C.map iV := by
    rw [← C.map_comp, ← C.map_comp]
    congr 1
  haveI : Mono kU := (TopCat.mono_iff_injective _).mpr (by
    intro a b h
    apply Subtype.ext
    exact congrArg (fun z : ↥U => z.val) h)
  have hmono : Mono (C.map kU) := by infer_instance
  have hkernel : ∀ (n : ℕ)
      (a : (C.obj (TopCat.of ↥U)).X n)
      (b : (C.obj (TopCat.of ↥V)).X n),
      ((C.map iU).f n).hom a + ((C.map iV).f n).hom b = 0 →
      ∃ c : (C.obj (TopCat.of ↥(U ∩ V))).X n,
        ((C.map kU).f n).hom c = a ∧ -((C.map kV).f n).hom c = b := by
    intro n a b hab
    have hker := actualSmallSum_kernel_eq_overlap_range X U V n
    have hz : (a,b) ∈ LinearMap.ker (actualSmallSum X U V n) := by
      change actualSmallSum X U V n (a,b) = 0
      apply Subtype.ext
      exact hab
    rw [hker] at hz
    obtain ⟨c,hc⟩ := hz
    exact ⟨c,congrArg Prod.fst hc,congrArg Prod.snd hc⟩
  exact imageSum_shortExact (C.map kU) (C.map kV) (C.map iU) (C.map iV)
    hcomm hmono hkernel

/-- The literal intersection subtype and the literal nested subtype are explicitly homeomorphic. -/
private def m669_intersectionSubtypeHomeomorph
    (X : Type u) [TopologicalSpace X] (U V : Set X) :
    ↥(U ∩ V) ≃ₜ {a : ↥U // a.val ∈ V} where
  toFun a := ⟨⟨a.val,a.property.1⟩,a.property.2⟩
  invFun a := ⟨a.val.val,⟨a.val.property,a.property⟩⟩
  left_inv a := Subtype.ext rfl
  right_inv a := Subtype.ext (Subtype.ext rfl)
  continuous_toFun :=
    (continuous_subtype_val.subtype_mk (fun a => a.property.1)).subtype_mk
      (fun a => a.property.2)
  continuous_invFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
      (fun a => ⟨a.val.property,a.property⟩)

private def m669_intersectionSubtypeForward
    (X : Type u) [TopologicalSpace X] (U V : Set X) :
    TopCat.of ↥(U ∩ V) ⟶ TopCat.of {a : ↥U // a.val ∈ V} :=
  TopCat.ofHom ⟨m669_intersectionSubtypeHomeomorph X U V,
    (m669_intersectionSubtypeHomeomorph X U V).continuous_toFun⟩

private def m669_intersectionSubtypeBackward
    (X : Type u) [TopologicalSpace X] (U V : Set X) :
    TopCat.of {a : ↥U // a.val ∈ V} ⟶ TopCat.of ↥(U ∩ V) :=
  TopCat.ofHom ⟨(m669_intersectionSubtypeHomeomorph X U V).symm,
    (m669_intersectionSubtypeHomeomorph X U V).symm.continuous_toFun⟩

private def m669_doubleSubtypeRight
    (X : Type u) [TopologicalSpace X] (U V : Set X) :
    TopCat.of {a : ↥U // a.val ∈ V} ⟶ TopCat.of ↥V :=
  TopCat.ofHom ⟨fun a => ⟨a.val.val,a.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
      (fun a => a.property)⟩

private theorem m669_intersection_forward_left
    (X : Type u) [TopologicalSpace X] (U V : Set X) :
    m669_intersectionSubtypeForward X U V ≫
        actualSubsetInclusion ↥U (Set.ofPred (fun a : ↥U => a.val ∈ V)) =
      actualSubsetToSubset X (U ∩ V) U (fun _ hx => hx.1) := by
  ext a <;> rfl

private theorem m669_intersection_forward_right
    (X : Type u) [TopologicalSpace X] (U V : Set X) :
    m669_intersectionSubtypeForward X U V ≫ m669_doubleSubtypeRight X U V =
      actualSubsetToSubset X (U ∩ V) V (fun _ hx => hx.2) := by
  ext a <;> rfl

/-- Actual chain isomorphism induced by the displayed homeomorphism, not an opaque identification. -/
private noncomputable def m669_intersectionSubtypeChainIso
    (X : Type u) [TopologicalSpace X] (U V : Set X) :
    let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
    let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
      (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
    C.obj (TopCat.of ↥(U ∩ V)) ≅ C.obj (TopCat.of {a : ↥U // a.val ∈ V}) := by
  dsimp only
  let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ := actualChainFunctorQ.{u}
  let h := m669_intersectionSubtypeForward X U V
  let k := m669_intersectionSubtypeBackward X U V
  have hhk : h ≫ k = 𝟙 (TopCat.of ↥(U ∩ V)) := by
    ext a <;> rfl
  have hkh : k ≫ h = 𝟙 (TopCat.of {a : ↥U // a.val ∈ V}) := by
    ext a <;> rfl
  exact
    { hom := C.map h
      inv := C.map k
      hom_inv_id := by rw [← C.map_comp, hhk, C.map_id]
      inv_hom_id := by rw [← C.map_comp, hkh, C.map_id] }

private theorem m669_intersectionSubtypeChainIso_hom_left
    (X : Type u) [TopologicalSpace X] (U V : Set X) :
    let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
    let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
      (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
    (m669_intersectionSubtypeChainIso X U V).hom ≫
        C.map (actualSubsetInclusion ↥U (Set.ofPred (fun a : ↥U => a.val ∈ V))) =
      C.map (actualSubsetToSubset X (U ∩ V) U (fun _ hx => hx.1)) := by
  dsimp only
  change actualChainFunctorQ.map (m669_intersectionSubtypeForward X U V) ≫
      actualChainFunctorQ.map
        (actualSubsetInclusion ↥U (Set.ofPred (fun a : ↥U => a.val ∈ V))) = _
  rw [← actualChainFunctorQ.map_comp, m669_intersection_forward_left]

private theorem m669_intersectionSubtypeChainIso_hom_right
    (X : Type u) [TopologicalSpace X] (U V : Set X) :
    let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
    let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
      (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
    (m669_intersectionSubtypeChainIso X U V).hom ≫
        C.map (m669_doubleSubtypeRight X U V) =
      C.map (actualSubsetToSubset X (U ∩ V) V (fun _ hx => hx.2)) := by
  dsimp only
  change actualChainFunctorQ.map (m669_intersectionSubtypeForward X U V) ≫
      actualChainFunctorQ.map (m669_doubleSubtypeRight X U V) = _
  rw [← actualChainFunctorQ.map_comp, m669_intersection_forward_right]


/-- The same actual MV row, now with the literal nested-subtype source used by PU. -/
private theorem m669_actual_nested_subset_small_shortExact
    (X : Type u) [TopologicalSpace X] (U V : Set X) :
    let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
    let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
      (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
    let AU : Set ↥U := Set.ofPred (fun a : ↥U => a.val ∈ V)
    let aU : TopCat.of ↥AU ⟶ TopCat.of ↥U := actualSubsetInclusion ↥U AU
    let aV : TopCat.of ↥AU ⟶ TopCat.of ↥V := m669_doubleSubtypeRight X U V
    let iU : TopCat.of ↥U ⟶ TopCat.of X := actualSubsetInclusion X U
    let iV : TopCat.of ↥V ⟶ TopCat.of X := actualSubsetInclusion X V
    let f := biprod.desc (C.map iU) (C.map iV)
    let tau := biprod.lift (C.map aU) (-(C.map aV))
    let sigma := factorThruImage f
    ∃ hzero : tau ≫ sigma = 0,
      (ShortComplex.mk tau sigma hzero).ShortExact := by
  dsimp only
  let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ := actualChainFunctorQ.{u}
  let AU : Set ↥U := Set.ofPred (fun a : ↥U => a.val ∈ V)
  let aU : TopCat.of ↥AU ⟶ TopCat.of ↥U := actualSubsetInclusion ↥U AU
  let aV : TopCat.of ↥AU ⟶ TopCat.of ↥V := m669_doubleSubtypeRight X U V
  let iU : TopCat.of ↥U ⟶ TopCat.of X := actualSubsetInclusion X U
  let iV : TopCat.of ↥V ⟶ TopCat.of X := actualSubsetInclusion X V
  let kU : TopCat.of ↥(U ∩ V) ⟶ TopCat.of ↥U :=
    actualSubsetToSubset X (U ∩ V) U (fun _ hx => hx.1)
  let kV : TopCat.of ↥(U ∩ V) ⟶ TopCat.of ↥V :=
    actualSubsetToSubset X (U ∩ V) V (fun _ hx => hx.2)
  let e := m669_intersectionSubtypeChainIso X U V
  have hcomm : C.map aU ≫ C.map iU = C.map aV ≫ C.map iV := by
    rw [← C.map_comp, ← C.map_comp]
    congr 1
  haveI : Mono aU := (TopCat.mono_iff_injective _).mpr (by
    intro a b h
    exact Subtype.ext h)
  have hmono : Mono (C.map aU) := by infer_instance
  have hkernel : ∀ (n : ℕ)
      (a : (C.obj (TopCat.of ↥U)).X n)
      (b : (C.obj (TopCat.of ↥V)).X n),
      ((C.map iU).f n).hom a + ((C.map iV).f n).hom b = 0 →
      ∃ c : (C.obj (TopCat.of ↥AU)).X n,
        ((C.map aU).f n).hom c = a ∧ -((C.map aV).f n).hom c = b := by
    intro n a b hab
    have hker := actualSmallSum_kernel_eq_overlap_range X U V n
    have hz : (a,b) ∈ LinearMap.ker (actualSmallSum X U V n) := by
      change actualSmallSum X U V n (a,b) = 0
      apply Subtype.ext
      exact hab
    rw [hker] at hz
    obtain ⟨cInt,hc⟩ := hz
    have hcU : ((C.map kU).f n).hom cInt = a := congrArg Prod.fst hc
    have hcV : -((C.map kV).f n).hom cInt = b := congrArg Prod.snd hc
    have heU : ((C.map aU).f n).hom ((e.hom.f n).hom cInt) =
        ((C.map kU).f n).hom cInt := by
      exact congrArg
        (fun f : C.obj (TopCat.of ↥(U ∩ V)) ⟶ C.obj (TopCat.of ↥U) =>
          (f.f n).hom cInt)
        (m669_intersectionSubtypeChainIso_hom_left X U V)
    have heV : ((C.map aV).f n).hom ((e.hom.f n).hom cInt) =
        ((C.map kV).f n).hom cInt := by
      exact congrArg
        (fun f : C.obj (TopCat.of ↥(U ∩ V)) ⟶ C.obj (TopCat.of ↥V) =>
          (f.f n).hom cInt)
        (m669_intersectionSubtypeChainIso_hom_right X U V)
    exact ⟨(e.hom.f n).hom cInt, heU.trans hcU,
      (congrArg (fun z : (C.obj (TopCat.of ↥V)).X n => -z) heV).trans hcV⟩
  exact imageSum_shortExact (C.map aU) (C.map aV) (C.map iU) (C.map iV)
    hcomm hmono hkernel

end M669MVInternal

/-! AUTHOR helper fragment for M669; inlined by the source owner.
Primary imports needed:
  Mathlib.Algebra.Homology.HomologySequenceLemmas
  Mathlib.Algebra.Homology.HomologicalComplexAbelian
  Mathlib.Algebra.Category.ModuleCat.Abelian
The source owner's universe u is in scope. No native/import/printer/probe/test
verification has been performed on this fragment. -/

namespace M669LESInternal

open CategoryTheory CategoryTheory.Limits

private theorem m669_relative_h3_cokernel_comparison
    (A S X : ChainComplex (ModuleCat.{u} ℚ) ℕ)
    (a : A ⟶ S) (b : A ⟶ X) (i : S ⟶ X)
    (w : a ≫ i = b) [Mono a] [Mono b]
    (h3 : IsIso (HomologicalComplex.homologyMap i 3))
    (h2 : Mono (HomologicalComplex.homologyMap i 2)) :
    ∃ q : cokernel a ⟶ cokernel b,
      cokernel.π a ≫ q = i ≫ cokernel.π b ∧
        IsIso (HomologicalComplex.homologyMap q 3) := by
  have hkill : a ≫ (i ≫ cokernel.π b) = 0 := by
    rw [← Category.assoc, w, cokernel.condition]
  let q : cokernel a ⟶ cokernel b :=
    cokernel.desc a (i ≫ cokernel.π b) hkill
  have hπq : cokernel.π a ≫ q = i ≫ cokernel.π b := by
    simpa only [q] using (cokernel.π_desc a (i ≫ cokernel.π b) hkill)
  let S1 : ShortComplex (ChainComplex (ModuleCat.{u} ℚ) ℕ) :=
    ShortComplex.mk a (cokernel.π a) (cokernel.condition a)
  let S2 : ShortComplex (ChainComplex (ModuleCat.{u} ℚ) ℕ) :=
    ShortComplex.mk b (cokernel.π b) (cokernel.condition b)
  have hS1 : S1.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel S1 (cokernelIsCokernel a)
      mono_f := by
        change Mono a
        infer_instance
      epi_g := by
        change Epi (cokernel.π a)
        infer_instance }
  have hS2 : S2.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel S2 (cokernelIsCokernel b)
      mono_f := by
        change Mono b
        infer_instance
      epi_g := by
        change Epi (cokernel.π b)
        infer_instance }
  let φ : S1 ⟶ S2 :=
    { τ₁ := 𝟙 A
      τ₂ := i
      τ₃ := q
      comm₁₂ := by
        change (𝟙 A) ≫ b = a ≫ i
        simpa only [Category.id_comp] using w.symm
      comm₂₃ := by
        change i ≫ cokernel.π b = cokernel.π a ≫ q
        exact hπq.symm }
  have hqIso : IsIso (HomologicalComplex.homologyMap q 3) := by
    change IsIso (HomologicalComplex.homologyMap φ.τ₃ 3)
    apply HomologicalComplex.HomologySequence.isIso_homologyMap_τ₃
      φ hS1 hS2 (3 : ℕ)
    · change Epi (HomologicalComplex.homologyMap (𝟙 A) 3)
      infer_instance
    · simpa only [φ] using h3
    · intro j _hij
      change IsIso (HomologicalComplex.homologyMap (𝟙 A) j)
      infer_instance
    · intro j hij
      have hj : j = 2 := by
        change Nat.succ j = Nat.succ 2 at hij
        exact Nat.succ.inj hij
      subst j
      simpa only [φ] using h2
  exact ⟨q, hπq, hqIso⟩

end M669LESInternal

namespace M669QuotientInternal
/-! AUTHOR helper fragment for M669; inlined by the source owner.
Uses the actual abelian category of rational ModuleCat chain complexes.
Required primary imports include HomologicalComplexAbelian,
ShortComplex.ShortExact, and Preadditive.Biproducts.
No native/import/printer/probe/test verification has been performed. -/

private theorem m669_double_cokernel_iso
    (A P Q S : ChainComplex (ModuleCat.{u} ℚ) ℕ)
    (aU : A ⟶ P) (aV : A ⟶ Q) (σ : P ⊞ Q ⟶ S)
    (hτσ : biprod.lift aU (-aV) ≫ σ = 0)
    (hSES :
      (ShortComplex.mk (biprod.lift aU (-aV)) σ hτσ).ShortExact) :
    ∃ e : cokernel aU ≅ cokernel (biprod.inr ≫ σ),
      cokernel.π aU ≫ e.hom =
        biprod.inl ≫ σ ≫ cokernel.π (biprod.inr ≫ σ) := by
  let v : Q ⟶ S := biprod.inr ≫ σ
  let CU := cokernel aU
  let CV := cokernel v
  letI : Epi σ := hSES.epi_g
  let δ : P ⊞ Q ⟶ CU :=
    biprod.desc (cokernel.π aU) (0 : Q ⟶ CU)
  have hτδ : biprod.lift aU (-aV) ≫ δ = 0 := by
    simp only [δ, biprod.lift_desc, cokernel.condition,
      comp_zero, add_zero, zero_add]
  obtain ⟨g, hσg⟩ :=
    CokernelCofork.IsColimit.desc' hSES.gIsCokernel δ hτδ
  change σ ≫ g = δ at hσg
  have hvg : v ≫ g = 0 := by
    calc
      v ≫ g = biprod.inr ≫ (σ ≫ g) := by
        simp only [v, Category.assoc]
      _ = biprod.inr ≫ δ := by rw [hσg]
      _ = 0 := by simp only [δ, biprod.inr_desc]
  have hrel : aU ≫ (biprod.inl ≫ σ) + (-aV) ≫ v = 0 := by
    simpa only [biprod.lift_eq, Preadditive.add_comp,
      Category.assoc, v] using hτσ
  have hkill : aU ≫ (biprod.inl ≫ σ ≫ cokernel.π v) = 0 := by
    have h := congrArg (fun k : A ⟶ S => k ≫ cokernel.π v) hrel
    simpa only [Preadditive.add_comp, Category.assoc,
      cokernel.condition, comp_zero, add_zero, zero_comp] using h
  let f : CU ⟶ CV :=
    cokernel.desc aU (biprod.inl ≫ σ ≫ cokernel.π v) hkill
  have hπf : cokernel.π aU ≫ f =
      biprod.inl ≫ σ ≫ cokernel.π v := by
    simpa only [f] using
      (cokernel.π_desc aU (biprod.inl ≫ σ ≫ cokernel.π v) hkill)
  let i : CV ⟶ CU := cokernel.desc v g hvg
  have hπi : cokernel.π v ≫ i = g := by
    simpa only [i] using (cokernel.π_desc v g hvg)
  have hfi : f ≫ i = 𝟙 CU := by
    apply (cancel_epi (cokernel.π aU)).1
    calc
      cokernel.π aU ≫ (f ≫ i) = (cokernel.π aU ≫ f) ≫ i := by
        simp only [Category.assoc]
      _ = (biprod.inl ≫ σ ≫ cokernel.π v) ≫ i := by rw [hπf]
      _ = biprod.inl ≫ σ ≫ (cokernel.π v ≫ i) := by
        simp only [Category.assoc]
      _ = biprod.inl ≫ σ ≫ g := by rw [hπi]
      _ = biprod.inl ≫ δ := by rw [hσg]
      _ = cokernel.π aU := by simp only [δ, biprod.inl_desc]
      _ = cokernel.π aU ≫ 𝟙 CU := by exact (Category.comp_id (cokernel.π aU)).symm
  have hgf : g ≫ f = cokernel.π v := by
    apply (cancel_epi σ).1
    calc
      σ ≫ (g ≫ f) = (σ ≫ g) ≫ f := by simp only [Category.assoc]
      _ = δ ≫ f := by rw [hσg]
      _ = σ ≫ cokernel.π v := by
        apply biprod.hom_ext'
        · calc
            biprod.inl ≫ (δ ≫ f) = (biprod.inl ≫ δ) ≫ f := by
              simp only [Category.assoc]
            _ = cokernel.π aU ≫ f := by simp only [δ, biprod.inl_desc]
            _ = biprod.inl ≫ σ ≫ cokernel.π v := hπf
            _ = biprod.inl ≫ (σ ≫ cokernel.π v) := by
              simp only [Category.assoc]
        · calc
            biprod.inr ≫ (δ ≫ f) = (biprod.inr ≫ δ) ≫ f := by
              simp only [Category.assoc]
            _ = 0 := by simp only [δ, biprod.inr_desc, zero_comp]
            _ = v ≫ cokernel.π v := (cokernel.condition v).symm
            _ = biprod.inr ≫ (σ ≫ cokernel.π v) := by
              simp only [v, Category.assoc]
  have hif : i ≫ f = 𝟙 CV := by
    apply (cancel_epi (cokernel.π v)).1
    calc
      cokernel.π v ≫ (i ≫ f) = (cokernel.π v ≫ i) ≫ f := by
        simp only [Category.assoc]
      _ = g ≫ f := by rw [hπi]
      _ = cokernel.π v := hgf
      _ = cokernel.π v ≫ 𝟙 CV := by exact (Category.comp_id (cokernel.π v)).symm
  let e : CU ≅ CV :=
    { hom := f
      inv := i
      hom_inv_id := hfi
      inv_hom_id := hif }
  refine ⟨e, ?_⟩
  exact hπf

end M669QuotientInternal

namespace M669Internal
open M669H3Internal M669MVInternal M669LESInternal M669QuotientInternal
open private actual_relative_cokernel_comparison actual_relative_cokernel_comparison_quotient
  actual_generator_pull
  from KnotHolonomy.ProofExecution20261021.Task0304ActualEuclideanRelativeH3

private theorem m669_subset_chain_mono
    (X : Type u) [TopologicalSpace X] (A : Set X) :
    Mono (qC.map (actualSubsetInclusion X A)) := by
  change Mono (SSet.chainComplexMap (actualSingularPair X A).hom qR)
  infer_instance

/-- Closed two-open relative comparison. All homology/SES facts are actually supplied. -/
private theorem m669_open_cover_pair_h3
    (X : Type u) [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ) :
    let AU : Set ↥U := Set.ofPred (fun a : ↥U => a.val ∈ V)
    let PU := actualSingularPair ↥U AU
    let PX := actualSingularPair X V
    ∃ F : PU.chainComplex qR ⟶ PX.chainComplex qR,
      PU.chainComplexπ qR ≫ F = qC.map (actualSubsetInclusion X U) ≫ PX.chainComplexπ qR ∧
        IsIso (HomologicalComplex.homologyMap F 3) := by
  classical
  dsimp only
  let AU : Set ↥U := Set.ofPred (fun a : ↥U => a.val ∈ V)
  let PU := actualSingularPair ↥U AU
  let PX := actualSingularPair X V
  let CU := qChains ↥U
  let CV := qChains ↥V
  let CX := qChains X
  let CA := qChains ↥AU
  let aU : CA ⟶ CU := qC.map (actualSubsetInclusion ↥U AU)
  let aV : CA ⟶ CV := qC.map (m669_doubleSubtypeRight X U V)
  let gU : CU ⟶ CX := qC.map (actualSubsetInclusion X U)
  let gV : CV ⟶ CX := qC.map (actualSubsetInclusion X V)
  let f : CU ⊞ CV ⟶ CX := biprod.desc gU gV
  let S := image f
  let σ : CU ⊞ CV ⟶ S := factorThruImage f
  let i : S ⟶ CX := image.ι f
  let v : CV ⟶ S := biprod.inr ≫ σ
  obtain ⟨hzero, hSES⟩ := m669_actual_nested_subset_small_shortExact X U V
  change (ShortComplex.mk (biprod.lift aU (-aV)) σ hzero).ShortExact at hSES
  haveI : Mono gV := m669_subset_chain_mono X V
  have hvfac : v ≫ i = gV := by
    simp only [v, Category.assoc, σ, i, image.fac, f, biprod.inr_desc]
  haveI : Mono (v ≫ i) := by rw [hvfac]; infer_instance
  letI : Mono v := mono_of_mono v i
  have h3 : IsIso (HomologicalComplex.homologyMap i 3) :=
    actual_small_full_h3_comparison.{u} X U V hU hV hcover
  have h2 : IsIso (HomologicalComplex.homologyMap i 2) :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualSmallFullH2Comparison.actual_small_full_h2_comparison.{u}
      X U V hU hV hcover
  letI : IsIso (HomologicalComplex.homologyMap i 2) := h2
  obtain ⟨q, hq, hqIso⟩ := m669_relative_h3_cokernel_comparison CV S CX
    v gV i hvfac h3 (inferInstance : Mono (HomologicalComplex.homologyMap i 2))
  obtain ⟨e, he⟩ := m669_double_cokernel_iso CA CU CV S aU aV σ hzero hSES
  let G : cokernel aU ⟶ cokernel gV := e.hom ≫ q
  have hGπ : cokernel.π aU ≫ G = gU ≫ cokernel.π gV := by
    calc
      cokernel.π aU ≫ G = (cokernel.π aU ≫ e.hom) ≫ q := by
        simp only [G, Category.assoc]
      _ = (biprod.inl ≫ σ ≫ cokernel.π v) ≫ q := by rw [he]
      _ = biprod.inl ≫ σ ≫ (cokernel.π v ≫ q) := by simp only [Category.assoc]
      _ = biprod.inl ≫ σ ≫ (i ≫ cokernel.π gV) := by rw [hq]
      _ = biprod.inl ≫ (σ ≫ i) ≫ cokernel.π gV := by simp only [Category.assoc]
      _ = biprod.inl ≫ f ≫ cokernel.π gV := by rw [show σ ≫ i = f from image.fac f]
      _ = gU ≫ cokernel.π gV := by
        exact (Category.assoc _ _ _).symm.trans
          (congrArg (fun k => k ≫ cokernel.π gV) (biprod.inl_desc gU gV))
  let eU : PU.chainComplex qR ≅ cokernel aU :=
    actual_relative_cokernel_comparison ↥U AU qR
  let eX : PX.chainComplex qR ≅ cokernel gV :=
    actual_relative_cokernel_comparison X V qR
  have hUπ : PU.chainComplexπ qR ≫ eU.hom = cokernel.π aU :=
    actual_relative_cokernel_comparison_quotient ↥U AU qR
  have hXπ : PX.chainComplexπ qR ≫ eX.hom = cokernel.π gV :=
    actual_relative_cokernel_comparison_quotient X V qR
  have hXπinv : cokernel.π gV ≫ eX.inv = PX.chainComplexπ qR := by
    rw [← hXπ, Category.assoc, eX.hom_inv_id, Category.comp_id]
  let F : PU.chainComplex qR ⟶ PX.chainComplex qR := eU.hom ≫ G ≫ eX.inv
  have hFπ : PU.chainComplexπ qR ≫ F = gU ≫ PX.chainComplexπ qR := by
    change PU.chainComplexπ qR ≫ (eU.hom ≫ (G ≫ eX.inv)) = _
    calc
      PU.chainComplexπ qR ≫ (eU.hom ≫ (G ≫ eX.inv)) =
          (PU.chainComplexπ qR ≫ eU.hom) ≫ (G ≫ eX.inv) :=
        (Category.assoc _ _ _).symm
      _ = cokernel.π aU ≫ (G ≫ eX.inv) :=
        congrArg (fun k => k ≫ (G ≫ eX.inv)) hUπ
      _ = (cokernel.π aU ≫ G) ≫ eX.inv := (Category.assoc _ _ _).symm
      _ = (gU ≫ cokernel.π gV) ≫ eX.inv :=
        congrArg (fun k => k ≫ eX.inv) hGπ
      _ = gU ≫ (cokernel.π gV ≫ eX.inv) := Category.assoc _ _ _
      _ = gU ≫ PX.chainComplexπ qR := congrArg (fun k => gU ≫ k) hXπinv
  letI : IsIso (HomologicalComplex.homologyMap q 3) := hqIso
  have hFIso : IsIso (HomologicalComplex.homologyMap F 3) := by
    dsimp only [F, G]
    simp only [HomologicalComplex.homologyMap_comp]
    infer_instance
  exact ⟨F, hFπ, hFIso⟩

end M669Internal

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualRelativeH3Excision
open M669Internal
open private actual_generator_pull
  from KnotHolonomy.ProofExecution20261021.Task0304ActualEuclideanRelativeH3

theorem actual_relative_h3_excision_at_point :
    let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
    let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
      (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
    ∀ (X : Type u) [TopologicalSpace X] [T1Space X] (x : X) (U : Set X),
      IsOpen U → x ∈ U →
      let A : Set X := Set.ofPred (fun y : X => y ≠ x)
      let AU : Set ↥U := Set.ofPred (fun y : ↥U => y.val ≠ x)
      let PU := KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair ↥U AU
      let PX := KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair X A
      let jU : TopCat.of ↥U ⟶ TopCat.of X :=
        TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
      ∃ F : PU.chainComplex R ⟶ PX.chainComplex R,
        PU.chainComplexπ R ≫ F = C.map jU ≫ PX.chainComplexπ R ∧
        IsIso ((HomologicalComplex.homologyFunctor (ModuleCat.{u} ℚ)
          (ComplexShape.down ℕ) 3).map F) := by
  dsimp only
  intro X instX instT1 x U hU hx
  let V : Set X := Set.ofPred (fun y : X => y ≠ x)
  have hV : IsOpen V := by
    change IsOpen ({x}ᶜ : Set X)
    exact isClosed_singleton.isOpen_compl
  have hcover : U ∪ V = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    by_cases hy : y = x
    · exact Or.inl (by simpa only [hy] using hx)
    · exact Or.inr hy
  exact m669_open_cover_pair_h3 X U V hU hV hcover

theorem actual_euclidean_neighborhood_relative_h3_generator :
    let E := EuclideanSpace ℝ (Fin 3)
    let X : Type u := ULift.{u} E
    let A : Set X := {x | x.down ≠ 0}
    let Y : Type u := ULift.{u} ↥(Metric.sphere (0 : E) 1)
    let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
    let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
      (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
    let iA : TopCat.of ↥A ⟶ TopCat.of X :=
      TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    let CA := C.obj (TopCat.of ↥A)
    let CX := C.obj (TopCat.of X)
    let CY := C.obj (TopCat.of Y)
    let j : CA ⟶ CX := C.map iA
    let Rel : ChainComplex (ModuleCat.{u} ℚ) ℕ := CategoryTheory.Limits.cokernel j
    let P := KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair X A
    ∃ hSE : (ShortComplex.mk j (cokernel.π j) (cokernel.condition j)).ShortExact,
      ∃ η : P.chainComplex R ≅ Rel,
        P.chainComplexπ R ≫ η.hom = cokernel.π j ∧
        HomologicalComplex.homologyMap η.hom 3 ≫ hSE.δ 3 2 (by decide) =
          P.homologyδ R 3 2 (by decide) ∧
        IsZero (CX.homology 3) ∧ IsZero (CX.homology 2) ∧
        IsIso (hSE.δ 3 2 (by decide)) ∧
        ∃ ρ : TopCat.of ↥A ⟶ TopCat.of Y,
          (∀ a : ↥A, (ρ a).down.val = ‖a.val.down‖⁻¹ • a.val.down) ∧
          let Hρ : CA.homology 2 ⟶ CY.homology 2 :=
            HomologicalComplex.homologyMap (C.map ρ) 2
          IsIso Hρ ∧
          ∃ gSphere : CY.homology 2,
            gSphere ≠ 0 ∧ (∀ z : CY.homology 2, ∃ q : ℚ, z = q • gSphere) ∧
            ∃ gPunctured : CA.homology 2,
              Hρ.hom gPunctured = gSphere ∧ gPunctured ≠ 0 ∧
              (∀ z : CA.homology 2, ∃ q : ℚ, z = q • gPunctured) ∧
              ∃ gRelative : Rel.homology 3,
                (hSE.δ 3 2 (by decide)).hom gRelative = gPunctured ∧
                gRelative ≠ 0 ∧ (∀ z : Rel.homology 3, ∃ q : ℚ, z = q • gRelative) ∧
                Hρ.hom ((hSE.δ 3 2 (by decide)).hom gRelative) = gSphere ∧
                ∀ U : Set X, IsOpen U → (ULift.up (0 : E) : X) ∈ U →
                  let AU : Set ↥U := Set.ofPred (fun y : ↥U => y.val.down ≠ 0)
                  let PU := KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair ↥U AU
                  let jU : TopCat.of ↥U ⟶ TopCat.of X :=
                    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
                  ∃ F : PU.chainComplex R ⟶ Rel,
                    PU.chainComplexπ R ≫ F = C.map jU ≫ cokernel.π j ∧
                    let HF : PU.homology R 3 ⟶ Rel.homology 3 :=
                      HomologicalComplex.homologyMap F 3
                    IsIso HF ∧ ∃ gU : PU.homology (C := ModuleCat.{u} ℚ) R 3,
                      HF.hom gU = gRelative ∧ gU ≠ 0 ∧
                        ∀ z : PU.homology (C := ModuleCat.{u} ℚ) R 3, ∃ q : ℚ, z = q • gU := by
  classical
  dsimp only
  let E := EuclideanSpace ℝ (Fin 3)
  let X : Type u := ULift.{u} E
  let A : Set X := {x | x.down ≠ 0}
  let Y : Type u := ULift.{u} ↥(Metric.sphere (0 : E) 1)
  let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
  let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
    (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
  let iA : TopCat.of ↥A ⟶ TopCat.of X := actualSubsetInclusion X A
  let CA := C.obj (TopCat.of ↥A)
  let CX := C.obj (TopCat.of X)
  let CY := C.obj (TopCat.of Y)
  let j : CA ⟶ CX := C.map iA
  let Rel := cokernel j
  let P := actualSingularPair X A
  obtain ⟨hSE, η, hηq, hηδ, hX3, hX2, hδ, ρ, hρ, hHρ,
      gSphere, hSphereNZ, hSphereSpan, gPunctured, hPuncturedImage,
      hPuncturedNZ, hPuncturedSpan, gRelative, hRelativeDelta,
      hRelativeNZ, hRelativeSpan, hForward⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualEuclideanRelativeH3.actual_euclidean_relative_h3_generator.{u}
  refine ⟨hSE, η, hηq, hηδ, hX3, hX2, hδ, ρ, hρ, hHρ,
    gSphere, hSphereNZ, hSphereSpan, gPunctured, hPuncturedImage,
    hPuncturedNZ, hPuncturedSpan, gRelative, hRelativeDelta,
    hRelativeNZ, hRelativeSpan, hForward, ?_⟩
  intro U hU hx0
  let AU : Set ↥U := Set.ofPred (fun y : ↥U => y.val.down ≠ 0)
  let PU := actualSingularPair ↥U AU
  let jU : TopCat.of ↥U ⟶ TopCat.of X := actualSubsetInclusion X U
  let x0 : X := ULift.up (0 : E)
  have hA : Set.ofPred (fun y : X => y ≠ x0) = A := by
    ext y
    change (y ≠ x0) ↔ y.down ≠ 0
    constructor
    · intro hy hz
      apply hy
      apply ULift.ext
      exact hz
    · intro hy hz
      exact hy (congrArg ULift.down hz)
  have hAU : Set.ofPred (fun y : ↥U => y.val ≠ x0) = AU := by
    ext y
    change (y.val ≠ x0) ↔ y.val.down ≠ 0
    constructor
    · intro hy hz
      apply hy
      apply ULift.ext
      exact hz
    · intro hy hz
      exact hy (congrArg ULift.down hz)
  have hExc : ∃ F0 : PU.chainComplex R ⟶ P.chainComplex R,
      PU.chainComplexπ R ≫ F0 = C.map jU ≫ P.chainComplexπ R ∧
        IsIso (HomologicalComplex.homologyMap F0 3) := by
    have h := actual_relative_h3_excision_at_point.{u} X x0 U hU hx0
    dsimp only at h
    rw [hAU, hA] at h
    exact h
  obtain ⟨F0, hF0, hF0Iso⟩ := hExc
  let F : PU.chainComplex R ⟶ Rel := F0 ≫ η.hom
  have hFπ : PU.chainComplexπ R ≫ F = C.map jU ≫ cokernel.π j := by
    calc
      PU.chainComplexπ R ≫ F = (PU.chainComplexπ R ≫ F0) ≫ η.hom := by
        simp only [F, Category.assoc]
      _ = (C.map jU ≫ P.chainComplexπ R) ≫ η.hom := by rw [hF0]
      _ = C.map jU ≫ cokernel.π j := by
        have hηqLocal : P.chainComplexπ R ≫ η.hom = cokernel.π j := hηq
        exact (Category.assoc _ _ _).trans (congrArg (fun k => C.map jU ≫ k) hηqLocal)
  let HF : PU.homology R 3 ⟶ Rel.homology 3 := HomologicalComplex.homologyMap F 3
  letI : IsIso (HomologicalComplex.homologyMap F0 3) := hF0Iso
  have hHF : IsIso HF := by
    dsimp only [HF, F]
    rw [HomologicalComplex.homologyMap_comp]
    infer_instance
  letI : IsIso HF := hHF
  let e : PU.homology (C := ModuleCat.{u} ℚ) R 3 ≃ₗ[ℚ] Rel.homology 3 :=
    (asIso HF).toLinearEquiv
  obtain ⟨hNZ, hSpan, hImage⟩ :=
    actual_generator_pull e gRelative hRelativeNZ hRelativeSpan
  refine ⟨F, hFπ, hHF, e.symm gRelative, ?_, hNZ, hSpan⟩
  change e (e.symm gRelative) = gRelative
  exact hImage

end KnotHolonomy.ProofExecution20261021.Task0304ActualRelativeH3Excision
