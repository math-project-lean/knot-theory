import KnotHolonomy.ProofExecution20261021.Task0304ActualBinaryRelativeH2FunctionalDescent
import KnotHolonomy.ProofExecution20261021.Task0304ActualOpenCoverRelativeH2Generation
import KnotHolonomy.ProofExecution20261021.Task0304ActualRelativeH2FiniteUnionRelationLocalization
import Mathlib.Algebra.DirectSum.Module
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.Tactic

/-!
SOURCE_ONLY_NOT_LEAN_CHECKED. This module is a draft of actual arbitrary-open-cover
relative H2 functional gluing. It is outside M166 and has not been registered,
elaborated, kernel checked or adopted. Its new relation-localization dependency
is also a source-only draft until Root binds an actual successful artifact.

The local inputs are honest Z-valued linear functionals on ORIGINAL relative
H2 objects, compatible on ORIGINAL pairwise intersections. Finite binary
Mayer--Vietoris gluing gives coherent functionals on finite unions. The actual
finite-union NULL-RELATION localization, in addition to class generation, kills
the kernel of the actual cover direct-sum map. Its genuine quotient then gives
a UNIQUE functional on the SAME actual target H2. Mere surjectivity of class
localization is never treated as injectivity or as eventual equality.

No existence of the input local meridian family, global Thom functional,
W/framing, fixed Gauss theorem or new 03.04 core completion is claimed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped DirectSum Topology
open KnotHolonomy.Unknotting
open KnotHolonomy.Geometry SurfaceLocalGeometry
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualOpenCoverRelativeH2FunctionalGluing

open Task0304BallSafeDependentPacket
open Task0304ActualSingularRelativePair Task0304ActualSmallPairBridge
open Task0304ActualRelativeMayerVietoris Task0304ActualLocalPathReplacement
open Task0304ActualGeometricPathAvoidance Task0304ActualPacketFiniteRelativeH2
open Task0304ActualOpenCoverRelativeH2Generation
open Task0304ActualBinaryRelativeH2FunctionalDescent
open Task0304ActualRelativeH2FiniteUnionRelationLocalization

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

variable {X}

private def nestedSubsetHomeomorph (W B : Set X) (hBW : B ⊆ W) :
    ↥((fun w : ↥W => (w : X)) ⁻¹' B) ≃ₜ ↥B where
  toFun y := ⟨y.val.val, y.property⟩
  invFun y := ⟨⟨y.val, hBW y.property⟩, y.property⟩
  left_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv y := by
    apply Subtype.ext
    rfl
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- A genuine basis passes to an actual open subtype by literal inverse images.
Nonemptiness and actual puncture paths are transported with the same point. -/
private theorem puncturedBasis_open_subtype {A : Set X}
    (hB : PuncturedContractibleBasis A) (W : Set X) (hW : IsOpen W) :
    PuncturedContractibleBasis ((fun w : ↥W => (w : X)) ⁻¹' A) := by
  intro x O hO hxO
  let OX : Set X := (fun w : ↥W => (w : X)) '' O
  have hOX : IsOpen OX := hW.isOpenMap_subtype_val O hO
  have hxOX : (x : X) ∈ OX := ⟨x, hxO, rfl⟩
  obtain ⟨B, hBopen, hxB, hBOX, hBC, hBPC⟩ := hB x.val OX hOX hxOX
  have hBW : B ⊆ W := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := hBOX hy
    exact w.property
  let U : Set ↥W := (fun w : ↥W => (w : X)) ⁻¹' B
  have hUO : U ⊆ O := by
    intro y hy
    obtain ⟨z, hz, hzy⟩ := hBOX hy
    have hzy' : z = y := Subtype.ext hzy
    simpa only [hzy'] using hz
  letI : ContractibleSpace ↥B := hBC
  letI : PathConnectedSpace ↥(A ∩ B) := hBPC
  refine ⟨U, hBopen.preimage continuous_subtype_val, hxB, hUO, ?_, ?_⟩
  · exact (nestedSubsetHomeomorph W B hBW).contractibleSpace
  · change PathConnectedSpace ↥((fun w : ↥W => (w : X)) ⁻¹' (A ∩ B))
    exact (nestedSubsetHomeomorph W (A ∩ B)
      (fun y hy => hBW hy.2)).symm.pathConnectedSpace

variable (X)

private theorem unique_linear_descent
    {B C : Type u} [AddCommGroup B] [AddCommGroup C]
    [Module ℤ B] [Module ℤ C]
    (g : B →ₗ[ℤ] C) (hg : Function.Surjective g)
    (phi : B →ₗ[ℤ] ℤ) (hker : LinearMap.ker g ≤ LinearMap.ker phi) :
    ∃! ell : C →ₗ[ℤ] ℤ, ell.comp g = phi := by
  classical
  letI : Module ℤ (B ⧸ LinearMap.ker g) := Submodule.Quotient.module _
  let ell : C →ₗ[ℤ] ℤ :=
    ((LinearMap.ker g).liftQ phi hker).comp
      (g.quotKerEquivOfSurjective hg).symm.toLinearMap
  have hfac : ell.comp g = phi := by
    ext b
    change ((LinearMap.ker g).liftQ phi hker)
      ((g.quotKerEquivOfSurjective hg).symm (g b)) = phi b
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
    rfl
  refine ⟨ell, hfac, ?_⟩
  intro k hk
  ext c
  obtain ⟨b, rfl⟩ := hg c
  have hkpoint := congrArg (fun h : B →ₗ[ℤ] ℤ => h b) hk
  have hepoint := congrArg (fun h : B →ₗ[ℤ] ℤ => h b) hfac
  simpa only [LinearMap.comp_apply] using hkpoint.trans hepoint.symm

private theorem actualRelativeHomology_isZero_of_forall_mem
    (Y : Type u) [TopologicalSpace Y] (U : Set Y)
    (hU : ∀ y : Y, y ∈ U) (n : ℕ) :
    IsZero ((actualSingularPair Y U).homology integerCoefficient.{u} n) := by
  let e : ↥U ≃ₜ Y :=
    { toFun := Subtype.val
      invFun := fun y => ⟨y, hU y⟩
      left_inv := fun y => rfl
      right_inv := fun y => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  letI : IsIso (actualSubsetInclusion Y U) := by
    change IsIso (TopCat.isoOfHomeo
      (X := TopCat.of ↥U) (Y := TopCat.of Y) e).hom
    infer_instance
  haveI : IsIso (actualSingularPair Y U).hom := by
    change IsIso (TopCat.toSSet.map (actualSubsetInclusion Y U))
    infer_instance
  exact (HomologicalComplex.homologyFunctor
    (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) n).map_isZero
      ((actualSingularPair Y U).isZero_chainComplex integerCoefficient.{u})


private theorem subset_map_comp (A B C D : Set X)
    (hBC : B ⊆ C) (hCD : C ⊆ D) :
    actualRelativeSubsetMap X B C A hBC ≫ actualRelativeSubsetMap X C D A hCD =
      actualRelativeSubsetMap X B D A (fun _ hx => hCD (hBC hx)) := by
  apply pair_hom_ext_right
  change TopCat.toSSet.map _ ≫ TopCat.toSSet.map _ = TopCat.toSSet.map _
  rw [← Functor.map_comp]
  congr 1

private theorem localMap_comp (A B C D : Set X)
    (hBC : B ⊆ C) (hCD : C ⊆ D) :
    localMap X A B C hBC ≫ localMap X A C D hCD =
      localMap X A B D (fun _ hx => hCD (hBC hx)) := by
  rw [localMap, localMap, localMap, ← SSetPair.homologyMap_comp, subset_map_comp]

private theorem localMap_self (A B : Set X) :
    localMap X A B B (fun _ hx => hx) = 𝟙 (RH X A B 2) := by
  change SSetPair.homologyMap _ integerCoefficient.{u} 2 = _
  have h : actualRelativeSubsetMap X B B A (fun _ hx => hx) =
      𝟙 (actualSubsetSourcePair X B A) := by
    apply pair_hom_ext_right
    change TopCat.toSSet.map _ = 𝟙 _
    change TopCat.toSSet.map (𝟙 _) = 𝟙 _
    exact CategoryTheory.Functor.map_id _ _
  rw [h, SSetPair.homologyMap_id]

private abbrev Functional (A B : Set X) := RH X A B 2 →ₗ[ℤ] ℤ

private def restriction (A B C : Set X) (hBC : B ⊆ C)
    (f : Functional X A C) : Functional X A B :=
  f.comp (localMap X A B C hBC).hom

private theorem restriction_trans (A B C D : Set X)
    (hBC : B ⊆ C) (hCD : C ⊆ D) (f : Functional X A D) :
    restriction X A B C hBC (restriction X A C D hCD f) =
      restriction X A B D (fun _ hx => hCD (hBC hx)) f := by
  apply LinearMap.ext
  intro z
  have hm := congrArg (fun g : RH X A B 2 ⟶ RH X A D 2 => g.hom z)
    (localMap_comp X A B C D hBC hCD)
  change f ((localMap X A C D hCD).hom ((localMap X A B C hBC).hom z)) = _
  exact congrArg f hm

private theorem restriction_self (A B : Set X) (f : Functional X A B) :
    restriction X A B B (fun _ hx => hx) f = f := by
  apply LinearMap.ext
  intro z
  simp only [restriction, localMap_self, ModuleCat.hom_id,
    LinearMap.comp_apply, LinearMap.id_apply]

private def Compatible (A B C : Set X)
    (f : Functional X A B) (g : Functional X A C) : Prop :=
  restriction X A (B ∩ C) B Set.inter_subset_left f =
    restriction X A (B ∩ C) C Set.inter_subset_right g

private def unionOf (L : List (Set X)) : Set X :=
  ⋃₀ (fun B : Set X => B ∈ L)

private theorem unionOf_nil : unionOf X [] = ∅ := by
  apply Set.sUnion_eq_empty.mpr
  intro B hB
  change B ∈ ([] : List (Set X)) at hB
  exact (List.not_mem_nil hB).elim

private theorem unionOf_cons (B : Set X) (L : List (Set X)) :
    unionOf X (B :: L) = B ∪ unionOf X L := by
  ext x
  simp only [unionOf, Set.mem_sUnion, List.mem_cons, Set.mem_union]
  constructor
  · rintro ⟨C, rfl | hC, hxC⟩
    · exact Or.inl hxC
    · exact Or.inr ⟨C,hC,hxC⟩
  · rintro (hx | ⟨C,hC,hxC⟩)
    · exact ⟨B,Or.inl rfl,hx⟩
    · exact ⟨C,Or.inr hC,hxC⟩

private theorem unionOf_append (L M : List (Set X)) :
    unionOf X (L ++ M) = unionOf X L ∪ unionOf X M := by
  ext x
  simp only [unionOf, Set.mem_sUnion, List.mem_append, Set.mem_union]
  constructor
  · rintro ⟨B,hB | hB,hx⟩
    · exact Or.inl ⟨B,hB,hx⟩
    · exact Or.inr ⟨B,hB,hx⟩
  · rintro (⟨B,hB,hx⟩ | ⟨B,hB,hx⟩)
    · exact ⟨B,Or.inl hB,hx⟩
    · exact ⟨B,Or.inr hB,hx⟩

private theorem subset_unionOf_of_mem {B : Set X} {L : List (Set X)} (hB : B ∈ L) :
    B ⊆ unionOf X L := by
  intro x hx
  exact Set.mem_sUnion.mpr ⟨B,hB,hx⟩

private theorem unionOf_mono {L M : List (Set X)}
    (hLM : ∀ B ∈ L, B ∈ M) : unionOf X L ⊆ unionOf X M := by
  intro x hx
  obtain ⟨B,hB,hxB⟩ := Set.mem_sUnion.mp hx
  exact Set.mem_sUnion.mpr ⟨B,hLM B hB,hxB⟩

private theorem unionOf_isOpen {L : List (Set X)} (hL : ∀ B ∈ L, IsOpen B) :
    IsOpen (unionOf X L) :=
  isOpen_sUnion hL

private def Calibrated (A : Set X) (F : Set (Set X))
    (lambda : ∀ B : F, Functional X A B.val)
    (W : Set X) (f : Functional X A W) : Prop :=
  ∀ B : F, Compatible X A W B.val f (lambda B)

private theorem empty_source_isZero (A B : Set X) (hB : B = ∅) :
    IsZero (RH X A B 2) := by
  change IsZero ((actualSingularPair ↥B
    (actualIntersectionInU X B A)).homology integerCoefficient.{u} 2)
  apply actualRelativeHomology_isZero_of_forall_mem
  intro y
  have hfalse : False := by simpa only [hB, Set.mem_empty_iff_false] using y.property
  exact hfalse.elim

private theorem calibrated_empty (A : Set X) (F : Set (Set X))
    (lambda : ∀ B : F, Functional X A B.val) :
    Calibrated X A F lambda (unionOf X []) 0 := by
  intro B
  have h0 : IsZero (RH X A (unionOf X [] ∩ B.val) 2) :=
    empty_source_isZero X A _ (by rw [unionOf_nil, Set.empty_inter])
  letI : Subsingleton (RH X A (unionOf X [] ∩ B.val) 2) :=
    ModuleCat.subsingleton_of_isZero h0
  apply LinearMap.ext
  intro z
  have hz : z = 0 := Subsingleton.elim _ _
  simp only [restriction, LinearMap.comp_apply, hz, map_zero]

private def nestedHomologyIso (W B A : Set X) (h : B ⊆ W) :
    (actualSubsetSourcePair ↥W ((fun w : ↥W => (w : X)) ⁻¹' B)
      ((fun w : ↥W => (w : X)) ⁻¹' A)).homology integerCoefficient.{u} 2 ≅
      RH X A B 2 :=
  (SSetPair.homologyFunctor integerCoefficient.{u} 2).mapIso
    (nestedPairIso X W B A h)

private theorem nestedPairIso_naturality (W B C A : Set X)
    (hBW : B ⊆ W) (hCW : C ⊆ W) (hBC : B ⊆ C) :
    (nestedPairIso X W B A hBW).hom ≫ actualRelativeSubsetMap X B C A hBC =
      actualRelativeSubsetMap ↥W
        ((fun w : ↥W => (w : X)) ⁻¹' B)
        ((fun w : ↥W => (w : X)) ⁻¹' C)
        ((fun w : ↥W => (w : X)) ⁻¹' A)
        (fun _ hx => hBC hx) ≫ (nestedPairIso X W C A hCW).hom := by
  apply pair_hom_ext_right
  change TopCat.toSSet.map _ ≫ TopCat.toSSet.map _ =
    TopCat.toSSet.map _ ≫ TopCat.toSSet.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1

private theorem nestedHomologyIso_naturality (W B C A : Set X)
    (hBW : B ⊆ W) (hCW : C ⊆ W) (hBC : B ⊆ C) :
    (nestedHomologyIso X W B A hBW).hom ≫ localMap X A B C hBC =
      localMap ↥W ((fun w : ↥W => (w : X)) ⁻¹' A)
        ((fun w : ↥W => (w : X)) ⁻¹' B)
        ((fun w : ↥W => (w : X)) ⁻¹' C)
        (fun _ hx => hBC hx) ≫ (nestedHomologyIso X W C A hCW).hom := by
  change SSetPair.homologyMap _ integerCoefficient.{u} 2 ≫
      SSetPair.homologyMap _ integerCoefficient.{u} 2 =
    SSetPair.homologyMap _ integerCoefficient.{u} 2 ≫
      SSetPair.homologyMap _ integerCoefficient.{u} 2
  rw [← SSetPair.homologyMap_comp, ← SSetPair.homologyMap_comp,
    nestedPairIso_naturality]

private theorem nested_global_apply (W B A : Set X) (hBW : B ⊆ W)
    (z : RH X A B 2) :
    (globalMap ↥W ((fun w : ↥W => (w : X)) ⁻¹' A)
      ((fun w : ↥W => (w : X)) ⁻¹' B)).hom
      ((nestedHomologyIso X W B A hBW).inv.hom z) =
        (localMap X A B W hBW).hom z := by
  let e := nestedHomologyIso X W B A hBW
  have ht : e.hom ≫ localMap X A B W hBW =
      globalMap ↥W ((fun w : ↥W => (w : X)) ⁻¹' A)
        ((fun w : ↥W => (w : X)) ⁻¹' B) := by
    change SSetPair.homologyMap _ integerCoefficient.{u} 2 ≫
        SSetPair.homologyMap _ integerCoefficient.{u} 2 =
      SSetPair.homologyMap _ integerCoefficient.{u} 2
    rw [← SSetPair.homologyMap_comp, nestedPairIso_triangle]
  have he : e.hom.hom (e.inv.hom z) = z := by
    change (e.inv ≫ e.hom).hom z = z
    rw [e.inv_hom_id]
    rfl
  have hz := congrArg (fun f => f.hom (e.inv.hom z)) ht
  change (localMap X A B W hBW).hom (e.hom.hom (e.inv.hom z)) =
    (globalMap ↥W ((fun w : ↥W => (w : X)) ⁻¹' A)
      ((fun w : ↥W => (w : X)) ⁻¹' B)).hom (e.inv.hom z) at hz
  rw [he] at hz
  exact hz.symm

private theorem nestedHomologyIso_triangle (W B A : Set X) (hBW : B ⊆ W) :
    (nestedHomologyIso X W B A hBW).hom ≫ localMap X A B W hBW =
      globalMap ↥W ((fun w : ↥W => (w : X)) ⁻¹' A)
        ((fun w : ↥W => (w : X)) ⁻¹' B) := by
  change SSetPair.homologyMap _ integerCoefficient.{u} 2 ≫
      SSetPair.homologyMap _ integerCoefficient.{u} 2 =
    SSetPair.homologyMap _ integerCoefficient.{u} 2
  rw [← SSetPair.homologyMap_comp, nestedPairIso_triangle]

private theorem factor_via_source_iso
    {B C D : ModuleCat.{u} ℤ} (e : B ≅ C) (j : C ⟶ D) (k : B ⟶ D)
    (htriangle : e.hom ≫ j = k) (f : D →ₗ[ℤ] ℤ) (g : C →ₗ[ℤ] ℤ) :
    f.comp k.hom = g.comp e.hom.hom ↔ f.comp j.hom = g := by
  constructor
  · intro h
    apply LinearMap.ext
    intro c
    have he : e.hom.hom (e.inv.hom c) = c := by
      change (e.inv ≫ e.hom).hom c = c
      simp only [e.inv_hom_id, ModuleCat.hom_id, LinearMap.id_apply]
    have ht := congrArg (fun p : B →ₗ[ℤ] ℤ => p (e.inv.hom c)) h
    have htri := congrArg (fun p : B ⟶ D => p.hom (e.inv.hom c)) htriangle
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, he] at htri ht
    exact (congrArg f htri).trans ht
  · intro h
    apply LinearMap.ext
    intro b
    have ht := congrArg (fun p : C →ₗ[ℤ] ℤ => p (e.hom.hom b)) h
    have htri := congrArg (fun p : B ⟶ D => p.hom b) htriangle
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at htri ht
    exact (congrArg f htri).symm.trans ht

/-- M268 on the genuine open subspace W, transported by the literal source
isomorphisms. No relative inclusion is declared injective or isomorphic. -/
private theorem binary_union_descent (A : Set X) (hA : IsOpen A)
    (hB : PuncturedContractibleBasis A) (U V W : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hW : IsOpen W)
    (hUW : U ⊆ W) (hVW : V ⊆ W) (hcover : U ∪ V = W)
    (f : Functional X A U) (g : Functional X A V)
    (hc : Compatible X A U V f g) :
    ∃! ell : Functional X A W,
      restriction X A U W hUW ell = f ∧
      restriction X A V W hVW ell = g := by
  classical
  let A' : Set ↥W := (fun w : ↥W => (w : X)) ⁻¹' A
  let U' : Set ↥W := (fun w : ↥W => (w : X)) ⁻¹' U
  let V' : Set ↥W := (fun w : ↥W => (w : X)) ⁻¹' V
  let eU := nestedHomologyIso X W U A hUW
  let eV := nestedHomologyIso X W V A hVW
  let eI := nestedHomologyIso X W (U ∩ V) A
    (fun _ hx => hUW hx.1)
  have hcov' : U' ∪ V' = Set.univ := by
    ext w
    constructor
    · intro _; exact Set.mem_univ w
    · intro _
      have hw : (w : X) ∈ U ∪ V := by rw [hcover]; exact w.property
      exact hw
  have hc' : Compatible ↥W A' U' V'
      (f.comp eU.hom.hom) (g.comp eV.hom.hom) := by
    apply LinearMap.ext
    intro t
    have hu := congrArg (fun p => p.hom t)
      (nestedHomologyIso_naturality X W (U ∩ V) U A
        (fun _ hx => hUW hx.1) hUW Set.inter_subset_left)
    have hv := congrArg (fun p => p.hom t)
      (nestedHomologyIso_naturality X W (U ∩ V) V A
        (fun _ hx => hUW hx.1) hVW Set.inter_subset_right)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hu hv
    have hh := congrArg (fun p : Functional X A (U ∩ V) => p (eI.hom.hom t)) hc
    change f _ = g _ at hh
    change f (eU.hom.hom _) = g (eV.hom.hom _)
    exact (congrArg f hu).symm.trans (hh.trans (congrArg g hv))
  obtain ⟨ell,he,heUnique⟩ :=
    actual_binary_open_relative_h2_functional_descent_of_basis
      ↥W A' (hA.preimage continuous_subtype_val)
      (puncturedBasis_open_subtype (X := X) hB W hW)
      U' V' (hU.preimage continuous_subtype_val)
      (hV.preimage continuous_subtype_val) hcov'
      (f.comp eU.hom.hom) (g.comp eV.hom.hom) hc'
  have hleft : restriction X A U W hUW ell = f :=
    (factor_via_source_iso eU (localMap X A U W hUW)
      (globalMap ↥W A' U') (nestedHomologyIso_triangle X W U A hUW) ell f).mp he.1
  have hright : restriction X A V W hVW ell = g :=
    (factor_via_source_iso eV (localMap X A V W hVW)
      (globalMap ↥W A' V') (nestedHomologyIso_triangle X W V A hVW) ell g).mp he.2
  refine ⟨ell,⟨hleft,hright⟩,?_⟩
  intro psi hp
  apply heUnique psi
  exact ⟨(factor_via_source_iso eU (localMap X A U W hUW)
      (globalMap ↥W A' U') (nestedHomologyIso_triangle X W U A hUW) psi f).mpr hp.1,
    (factor_via_source_iso eV (localMap X A V W hVW)
      (globalMap ↥W A' V') (nestedHomologyIso_triangle X W V A hVW) psi g).mpr hp.2⟩

/-- Binary uniqueness detects equality on W from its SAME two open pieces. -/
private theorem binary_union_ext (A : Set X) (hA : IsOpen A)
    (hB : PuncturedContractibleBasis A) (U V W : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hW : IsOpen W)
    (hUW : U ⊆ W) (hVW : V ⊆ W) (hcover : U ∪ V = W)
    (f g : Functional X A W)
    (hu : restriction X A U W hUW f = restriction X A U W hUW g)
    (hv : restriction X A V W hVW f = restriction X A V W hVW g) : f = g := by
  have hc : Compatible X A U V
      (restriction X A U W hUW f) (restriction X A V W hVW f) := by
    unfold Compatible
    rw [restriction_trans,restriction_trans]
  obtain ⟨ell,hell,hUnique⟩ := binary_union_descent X A hA hB U V W
    hU hV hW hUW hVW hcover
    (restriction X A U W hUW f) (restriction X A V W hVW f) hc
  exact (hUnique f ⟨rfl,rfl⟩).trans (hUnique g ⟨hu.symm,hv.symm⟩).symm

private theorem linearMap_list_image_eq {M : Type u} [AddCommGroup M] [Module ℤ M]
    {α : Type*} (f g : M →ₗ[ℤ] ℤ) (l : List α) (t : α → M)
    (h : ∀ a ∈ l, f (t a) = g (t a)) :
    f ((l.map t).sum) = g ((l.map t).sum) := by
  revert h
  induction l with
  | nil => intro h; simp
  | cons a l ih =>
    intro h
    simp only [List.map_cons,List.sum_cons,map_add]
    rw [h a (by simp),ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

/-- On any original open W, an actual cover of W by ambient subsets detects
linear equality. The nested-to-original source isomorphism has its correct
forward direction, and need not make the original inclusion injective. -/
private theorem cover_ext_in_subset (A : Set X) (hA : IsOpen A)
    (hB : PuncturedContractibleBasis A) (W : Set X) (hW : IsOpen W)
    (F : Set (Set X)) (hF : F.Nonempty)
    (hopen : ∀ B ∈ F, IsOpen B) (hBW : ∀ B ∈ F, B ⊆ W)
    (hcover : ⋃₀ F = W) (f g : Functional X A W)
    (hr : ∀ (B : Set X) (hBF : B ∈ F), restriction X A B W (hBW B hBF) f =
      restriction X A B W (hBW B hBF) g) : f = g := by
  classical
  let A' : Set ↥W := (fun w : ↥W => (w : X)) ⁻¹' A
  let P : Set X → Set ↥W := fun B => (fun w : ↥W => (w : X)) ⁻¹' B
  let F' : Set (Set ↥W) := P '' F
  have hF' : F'.Nonempty := by
    obtain ⟨B,hBF⟩ := hF
    exact ⟨P B,⟨B,hBF,rfl⟩⟩
  have hopen' : ∀ B ∈ F', IsOpen B := by
    rintro _ ⟨B,hBF,rfl⟩
    exact (hopen B hBF).preimage continuous_subtype_val
  have hcover' : ⋃₀ F' = Set.univ := by
    ext w
    constructor
    · intro _; exact Set.mem_univ w
    · intro _
      have hw : (w : X) ∈ ⋃₀ F := by rw [hcover]; exact w.property
      obtain ⟨B,hBF,hwB⟩ := Set.mem_sUnion.mp hw
      exact Set.mem_sUnion.mpr ⟨P B,⟨B,hBF,rfl⟩,hwB⟩
  apply LinearMap.ext
  intro z
  obtain ⟨l,hl,hs⟩ := actual_open_cover_relative_h2_generation_of_basis
    ↥W A' (hA.preimage continuous_subtype_val)
    (puncturedBasis_open_subtype (X := X) hB W hW)
    F' hF' hopen' hcover' z
  let t := fun p : Σ B : Set ↥W,
      ((actualSubsetSourcePair ↥W B A').homology integerCoefficient.{u} 2 : ModuleCat.{u} ℤ) =>
    (globalMap ↥W A' p.1).hom p.2
  have hp : ∀ p ∈ l, f (t p) = g (t p) := by
    rintro ⟨U,a⟩ ha
    obtain ⟨B,hBF,hEq⟩ := hl ⟨U,a⟩ ha
    change P B = U at hEq
    subst U
    let e := nestedHomologyIso X W B A (hBW B hBF)
    have hh := congrArg (fun k : Functional X A B => k (e.hom.hom a)) (hr B hBF)
    have ht := congrArg (fun k => k.hom a)
      (nestedHomologyIso_triangle X W B A (hBW B hBF))
    simp only [ModuleCat.hom_comp,LinearMap.comp_apply] at ht
    change f _ = g _ at hh
    exact (congrArg f ht).symm.trans (hh.trans (congrArg g ht))
  have hsum : f ((l.map t).sum) = g ((l.map t).sum) :=
    linearMap_list_image_eq f g l t hp
  exact (congrArg f hs.symm).trans (hsum.trans (congrArg g hs))

private theorem compatible_glued (A : Set X) (hA : IsOpen A)
    (hB : PuncturedContractibleBasis A) (U V W C : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hW : IsOpen W) (hC : IsOpen C)
    (hUW : U ⊆ W) (hVW : V ⊆ W) (hcover : U ∪ V = W)
    (ell : Functional X A W) (f : Functional X A U)
    (g : Functional X A V) (k : Functional X A C)
    (heU : restriction X A U W hUW ell = f)
    (heV : restriction X A V W hVW ell = g)
    (hcU : Compatible X A U C f k) (hcV : Compatible X A V C g k) :
    Compatible X A W C ell k := by
  let T := W ∩ C
  have hUCT : U ∩ C ⊆ T := fun _ hx => ⟨hUW hx.1,hx.2⟩
  have hVCT : V ∩ C ⊆ T := fun _ hx => ⟨hVW hx.1,hx.2⟩
  have hcovT : (U ∩ C) ∪ (V ∩ C) = T := by
    dsimp only [T]
    rw [← hcover,Set.union_inter_distrib_right]
  apply binary_union_ext X A hA hB (U ∩ C) (V ∩ C) T
    (hU.inter hC) (hV.inter hC) (hW.inter hC) hUCT hVCT hcovT
  · rw [restriction_trans,restriction_trans]
    calc
      restriction X A (U ∩ C) W _ ell =
          restriction X A (U ∩ C) U Set.inter_subset_left
            (restriction X A U W hUW ell) := (restriction_trans X A (U ∩ C) U W Set.inter_subset_left hUW ell).symm
      _ = restriction X A (U ∩ C) U Set.inter_subset_left f := by rw [heU]
      _ = restriction X A (U ∩ C) C Set.inter_subset_right k := hcU
  · rw [restriction_trans,restriction_trans]
    calc
      restriction X A (V ∩ C) W _ ell =
          restriction X A (V ∩ C) V Set.inter_subset_left
            (restriction X A V W hVW ell) := (restriction_trans X A (V ∩ C) V W Set.inter_subset_left hVW ell).symm
      _ = restriction X A (V ∩ C) V Set.inter_subset_left g := by rw [heV]
      _ = restriction X A (V ∩ C) C Set.inter_subset_right k := hcV

/-- The strong invariant calibrates every finite-union functional against
EVERY original cover member, not merely members already in its finite list. -/
private theorem finite_calibrated (A : Set X) (hA : IsOpen A)
    (hB : PuncturedContractibleBasis A) (F : Set (Set X))
    (hopen : ∀ B ∈ F, IsOpen B)
    (lambda : ∀ B : F, Functional X A B.val)
    (hcompat : ∀ B C : F, Compatible X A B.val C.val (lambda B) (lambda C)) :
    ∀ (L : List (Set X)), (∀ B ∈ L, B ∈ F) →
      ∃ ell : Functional X A (unionOf X L), Calibrated X A F lambda (unionOf X L) ell := by
  intro L
  induction L with
  | nil =>
    intro hL
    exact ⟨0,calibrated_empty X A F lambda⟩
  | cons U L ih =>
    intro hL
    have hUF : U ∈ F := hL U (by simp)
    have hLF : ∀ B ∈ L, B ∈ F := fun B hBL => hL B (List.mem_cons_of_mem U hBL)
    obtain ⟨f,hf⟩ := ih hLF
    let g := lambda ⟨U,hUF⟩
    have hUopen := hopen U hUF
    have hLopen : IsOpen (unionOf X L) := unionOf_isOpen X
      (fun B hBL => hopen B (hLF B hBL))
    have hWopen : IsOpen (unionOf X (U :: L)) := unionOf_isOpen X
      (fun B hBL => hopen B (hL B hBL))
    have hLW : unionOf X L ⊆ unionOf X (U :: L) := by
      intro x hx
      rw [unionOf_cons]
      exact Or.inr hx
    have hUW : U ⊆ unionOf X (U :: L) := subset_unionOf_of_mem X (by simp)
    have hcov : unionOf X L ∪ U = unionOf X (U :: L) :=
      (Set.union_comm _ _).trans (unionOf_cons X U L).symm
    obtain ⟨ell,hell,hUnique⟩ := binary_union_descent X A hA hB
      (unionOf X L) U (unionOf X (U :: L)) hLopen hUopen hWopen
      hLW hUW hcov f g (hf ⟨U,hUF⟩)
    refine ⟨ell,?_⟩
    intro C
    exact compatible_glued X A hA hB (unionOf X L) U (unionOf X (U :: L)) C.val
      hLopen hUopen hWopen (hopen C.val C.property) hLW hUW hcov
      ell f g (lambda C) hell.1 hell.2 (hf C) (hcompat ⟨U,hUF⟩ C)

private theorem calibrated_member_restriction (A : Set X) (F : Set (Set X))
    (lambda : ∀ B : F, Functional X A B.val)
    (W : Set X) (ell : Functional X A W) (hcal : Calibrated X A F lambda W ell)
    (B : F) (hBW : B.val ⊆ W) : restriction X A B.val W hBW ell = lambda B := by
  have hi : W ∩ B.val = B.val := Set.inter_eq_right.mpr hBW
  have hh : ∀ (I : Set X) (hIW : I ⊆ W) (hIB : I ⊆ B.val),
      I = W ∩ B.val → restriction X A I W hIW ell =
        restriction X A I B.val hIB (lambda B) := by
    intro I hIW hIB hI
    subst I
    exact hcal B
  have hr := hh B.val hBW (fun _ hx => hx) hi.symm
  simpa only [restriction_self] using hr

private theorem calibrated_restriction (A : Set X) (F : Set (Set X))
    (lambda : ∀ B : F, Functional X A B.val)
    (W T : Set X) (hTW : T ⊆ W) (ell : Functional X A W)
    (hcal : Calibrated X A F lambda W ell) :
    Calibrated X A F lambda T (restriction X A T W hTW ell) := by
  intro B
  have hIW : T ∩ B.val ⊆ W ∩ B.val := fun _ hx => ⟨hTW hx.1,hx.2⟩
  have hh := congrArg (restriction X A (T ∩ B.val) (W ∩ B.val) hIW) (hcal B)
  unfold Compatible at hh ⊢
  rw [restriction_trans,restriction_trans] at hh
  simpa only [restriction_trans] using hh

private theorem finite_calibrated_unique (A : Set X) (hA : IsOpen A)
    (hB : PuncturedContractibleBasis A) (F : Set (Set X))
    (hopen : ∀ B ∈ F, IsOpen B)
    (lambda : ∀ B : F, Functional X A B.val)
    (L : List (Set X)) (hne : L ≠ []) (hLF : ∀ B ∈ L, B ∈ F)
    (f g : Functional X A (unionOf X L))
    (hf : Calibrated X A F lambda (unionOf X L) f)
    (hg : Calibrated X A F lambda (unionOf X L) g) : f = g := by
  have hF' : Set.Nonempty (fun B : Set X => B ∈ L) := by
    cases L with
    | nil => exact False.elim (hne rfl)
    | cons B L =>
      refine ⟨B,?_⟩
      change B ∈ B :: L
      exact List.mem_cons.mpr (Or.inl rfl)
  apply cover_ext_in_subset X A hA hB (unionOf X L)
    (unionOf_isOpen X (fun B hBL => hopen B (hLF B hBL)))
    (fun B : Set X => B ∈ L) hF'
    (fun B hBL => hopen B (hLF B hBL))
    (fun B hBL => subset_unionOf_of_mem X hBL) rfl f g
  intro B hBL
  exact (calibrated_member_restriction X A F lambda _ f hf ⟨B,hLF B hBL⟩ (subset_unionOf_of_mem X hBL)).trans
    (calibrated_member_restriction X A F lambda _ g hg ⟨B,hLF B hBL⟩ (subset_unionOf_of_mem X hBL)).symm

private def finiteFunctional (A : Set X) (hA : IsOpen A)
    (hB : PuncturedContractibleBasis A) (F : Set (Set X))
    (hopen : ∀ B ∈ F, IsOpen B)
    (lambda : ∀ B : F, Functional X A B.val)
    (hcompat : ∀ B C : F, Compatible X A B.val C.val (lambda B) (lambda C))
    (L : List (Set X)) (hLF : ∀ B ∈ L, B ∈ F) : Functional X A (unionOf X L) :=
  Classical.choose (finite_calibrated X A hA hB F hopen lambda hcompat L hLF)

private theorem finiteFunctional_calibrated (A : Set X) (hA : IsOpen A)
    (hB : PuncturedContractibleBasis A) (F : Set (Set X))
    (hopen : ∀ B ∈ F, IsOpen B)
    (lambda : ∀ B : F, Functional X A B.val)
    (hcompat : ∀ B C : F, Compatible X A B.val C.val (lambda B) (lambda C))
    (L : List (Set X)) (hLF : ∀ B ∈ L, B ∈ F) :
    Calibrated X A F lambda (unionOf X L)
      (finiteFunctional X A hA hB F hopen lambda hcompat L hLF) :=
  Classical.choose_spec (finite_calibrated X A hA hB F hopen lambda hcompat L hLF)

private theorem finiteFunctional_coherence (A : Set X) (hA : IsOpen A)
    (hB : PuncturedContractibleBasis A) (F : Set (Set X))
    (hopen : ∀ B ∈ F, IsOpen B)
    (lambda : ∀ B : F, Functional X A B.val)
    (hcompat : ∀ B C : F, Compatible X A B.val C.val (lambda B) (lambda C))
    (L M : List (Set X)) (hne : L ≠ [])
    (hLF : ∀ B ∈ L, B ∈ F) (hMF : ∀ B ∈ M, B ∈ F)
    (hLM : ∀ B ∈ L, B ∈ M) :
    restriction X A (unionOf X L) (unionOf X M) (unionOf_mono X hLM)
      (finiteFunctional X A hA hB F hopen lambda hcompat M hMF) =
        finiteFunctional X A hA hB F hopen lambda hcompat L hLF := by
  apply finite_calibrated_unique X A hA hB F hopen lambda L hne hLF
  · exact calibrated_restriction X A F lambda (unionOf X M) (unionOf X L)
      (unionOf_mono X hLM) (finiteFunctional X A hA hB F hopen lambda hcompat M hMF)
      (finiteFunctional_calibrated X A hA hB F hopen lambda hcompat M hMF)
  · exact finiteFunctional_calibrated X A hA hB F hopen lambda hcompat L hLF

private def coverIndexDecidableEq (F : Set (Set X)) : DecidableEq F := Classical.decEq F
attribute [local instance] coverIndexDecidableEq

private abbrev Piece (A : Set X) := Σ B : Set X, RH X A B 2

private abbrev CoverSum (A : Set X) (F : Set (Set X)) :=
  ⨁ B : F, RH X A B.val 2

private def coverSumModule (A : Set X) (F : Set (Set X)) :
    Module ℤ (CoverSum X A F) :=
  DirectSum.instModule (M := fun B : F => (RH X A B.val 2 : Type u))
attribute [local instance] coverSumModule

private def coverMap (A : Set X) (F : Set (Set X)) :
    CoverSum X A F →ₗ[ℤ] GH X A :=
  DirectSum.toModule (M := fun B : F => (RH X A B.val 2 : Type u))
    ℤ F (GH X A) (fun B => (globalMap X A B.val).hom)

private def coverValue (A : Set X) (F : Set (Set X))
    (lambda : ∀ B : F, Functional X A B.val) : CoverSum X A F →ₗ[ℤ] ℤ :=
  DirectSum.toModule (M := fun B : F => (RH X A B.val 2 : Type u)) ℤ F ℤ lambda

private theorem coverMap_lof (A : Set X) (F : Set (Set X))
    (B : F) (a : RH X A B.val 2) :
    coverMap X A F
      (DirectSum.lof ℤ F (fun B : F => RH X A B.val 2) B a) =
      (globalMap X A B.val).hom a := by
  exact DirectSum.toModule_lof (M := fun B : F => (RH X A B.val 2 : Type u))
    (N := (GH X A : Type u)) (φ := fun B => (globalMap X A B.val).hom) ℤ B a

private theorem coverValue_lof (A : Set X) (F : Set (Set X))
    (lambda : ∀ B : F, Functional X A B.val) (B : F) (a : RH X A B.val 2) :
    coverValue X A F lambda
      (DirectSum.lof ℤ F (fun B : F => RH X A B.val 2) B a) = lambda B a := by
  exact DirectSum.toModule_lof (M := fun B : F => (RH X A B.val 2 : Type u))
    (N := ℤ) (φ := lambda) ℤ B a

private theorem coverMap_surjective (A : Set X) (hA : IsOpen A)
    (hB : PuncturedContractibleBasis A) (F : Set (Set X))
    (hF : F.Nonempty) (hopen : ∀ B ∈ F, IsOpen B) (hcover : ⋃₀ F = Set.univ) :
    Function.Surjective (coverMap X A F) := by
  classical
  intro z
  obtain ⟨l,hl,hs⟩ := actual_open_cover_relative_h2_generation_of_basis
    X A hA hB F hF hopen hcover z
  have hpre : ∀ l : List (Piece X A), (∀ p ∈ l, p.1 ∈ F) →
      ∃ d : CoverSum X A F,
        coverMap X A F d = (l.map (fun p => (globalMap X A p.1).hom p.2)).sum := by
    intro l
    induction l with
    | nil => intro h; exact ⟨0,by simp⟩
    | cons p l ih =>
      intro h
      obtain ⟨d,hd⟩ := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
      refine ⟨DirectSum.lof ℤ F (fun B : F => RH X A B.val 2)
        ⟨p.1,h p (by simp)⟩ p.2 + d,?_⟩
      simp only [map_add,hd,List.map_cons,List.sum_cons]
      exact congrArg (fun q : GH X A =>
        q + (l.map (fun p => (globalMap X A p.1).hom p.2)).sum)
        (coverMap_lof X A F ⟨p.1,h p (by simp)⟩ p.2)
  obtain ⟨d,hd⟩ := hpre l hl
  exact ⟨d,hd.trans hs⟩

/-- A finite-support element of the ACTUAL cover direct sum is represented
inside ONE finite union, preserving both its global image and its given value.
No equality of global images is used as injectivity of a local inclusion. -/
private theorem coverSum_finite_representation (A : Set X) (hA : IsOpen A)
    (hB : PuncturedContractibleBasis A) (F : Set (Set X)) (hF : F.Nonempty)
    (hopen : ∀ B ∈ F, IsOpen B)
    (lambda : ∀ B : F, Functional X A B.val)
    (hcompat : ∀ B C : F, Compatible X A B.val C.val (lambda B) (lambda C))
    (d : CoverSum X A F) :
    ∃ (L : List (Set X)) (hne : L ≠ []) (hLF : ∀ B ∈ L, B ∈ F),
      ∃ w : RH X A (unionOf X L) 2,
        (globalMap X A (unionOf X L)).hom w = coverMap X A F d ∧
        finiteFunctional X A hA hB F hopen lambda hcompat L hLF w =
          coverValue X A F lambda d := by
  classical
  induction d using DirectSum.induction_on with
  | zero =>
    obtain ⟨B,hBF⟩ := hF
    let hLF : ∀ C ∈ [B], C ∈ F := by
      intro C hC
      have hCB : C = B := List.mem_singleton.mp hC
      simpa only [hCB] using hBF
    exact ⟨[B],by simp,hLF,0,by simp,by simp⟩
  | of B a =>
    let hLF : ∀ C ∈ [B.val], C ∈ F := by
      intro C hC
      have hCB : C = B.val := List.mem_singleton.mp hC
      simpa only [hCB] using B.property
    have hBW : B.val ⊆ unionOf X [B.val] := subset_unionOf_of_mem X (by simp)
    let w := (localMap X A B.val (unionOf X [B.val]) hBW).hom a
    refine ⟨[B.val],by simp,hLF,w,?_,?_⟩
    · have hh := congrArg (fun f => f.hom a)
        (local_global_comp X A B.val (unionOf X [B.val]) hBW)
      change (globalMap X A (unionOf X [B.val])).hom w =
        coverMap X A F (DirectSum.lof ℤ F (fun B : F => RH X A B.val 2) B a)
      rw [coverMap_lof]
      simpa only [ModuleCat.hom_comp,LinearMap.comp_apply,w] using hh
    · have hr := calibrated_member_restriction X A F lambda
        (unionOf X [B.val])
        (finiteFunctional X A hA hB F hopen lambda hcompat [B.val] hLF)
        (finiteFunctional_calibrated X A hA hB F hopen lambda hcompat [B.val] hLF)
        B hBW
      have ha := congrArg (fun f : Functional X A B.val => f a) hr
      change finiteFunctional X A hA hB F hopen lambda hcompat [B.val] hLF w =
        coverValue X A F lambda (DirectSum.lof ℤ F (fun B : F => RH X A B.val 2) B a)
      rw [coverValue_lof]
      simpa only [restriction,LinearMap.comp_apply,w] using ha
  | add d e ihd ihe =>
    obtain ⟨L,hneL,hLF,wL,hwL,hvL⟩ := ihd
    obtain ⟨M,hneM,hMF,wM,hwM,hvM⟩ := ihe
    let N := L ++ M
    have hneN : N ≠ [] := by
      intro h
      have hnil : L = [] ∧ M = [] := List.append_eq_nil_iff.mp h
      exact hneL hnil.1
    have hNF : ∀ B ∈ N, B ∈ F := by
      intro B hBN
      rcases List.mem_append.mp hBN with hBL | hBM
      · exact hLF B hBL
      · exact hMF B hBM
    have hLN : ∀ B ∈ L, B ∈ N := fun B hBL => List.mem_append.mpr (Or.inl hBL)
    have hMN : ∀ B ∈ M, B ∈ N := fun B hBM => List.mem_append.mpr (Or.inr hBM)
    let iL := localMap X A (unionOf X L) (unionOf X N) (unionOf_mono X hLN)
    let iM := localMap X A (unionOf X M) (unionOf X N) (unionOf_mono X hMN)
    let w := iL.hom wL + iM.hom wM
    refine ⟨N,hneN,hNF,w,?_,?_⟩
    · have htL := congrArg (fun f => f.hom wL)
        (local_global_comp X A (unionOf X L) (unionOf X N) (unionOf_mono X hLN))
      have htM := congrArg (fun f => f.hom wM)
        (local_global_comp X A (unionOf X M) (unionOf X N) (unionOf_mono X hMN))
      simp only [ModuleCat.hom_comp,LinearMap.comp_apply] at htL htM
      change (globalMap X A (unionOf X N)).hom (iL.hom wL + iM.hom wM) = _
      rw [map_add,htL,htM,hwL,hwM,map_add]
    · have hcL := congrArg (fun f : Functional X A (unionOf X L) => f wL)
        (finiteFunctional_coherence X A hA hB F hopen lambda hcompat L N hneL hLF hNF hLN)
      have hcM := congrArg (fun f : Functional X A (unionOf X M) => f wM)
        (finiteFunctional_coherence X A hA hB F hopen lambda hcompat M N hneM hMF hNF hMN)
      change finiteFunctional X A hA hB F hopen lambda hcompat N hNF
          (iL.hom wL + iM.hom wM) = _
      rw [map_add]
      change finiteFunctional X A hA hB F hopen lambda hcompat N hNF (iL.hom wL) = _ at hcL
      change finiteFunctional X A hA hB F hopen lambda hcompat N hNF (iM.hom wM) = _ at hcM
      rw [hcL,hcM,hvL,hvM,map_add]

/-- Genuine NULL-RELATION localization kills the kernel of the original cover
map. This is the extra obligation not implied by class-surjectivity alone. -/
private theorem cover_kernel_killed (A : Set X) (hA : IsOpen A)
    (hB : PuncturedContractibleBasis A) (F : Set (Set X))
    (hF : F.Nonempty) (hopen : ∀ B ∈ F, IsOpen B) (hcover : ⋃₀ F = Set.univ)
    (lambda : ∀ B : F, Functional X A B.val)
    (hcompat : ∀ B C : F, Compatible X A B.val C.val (lambda B) (lambda C)) :
    LinearMap.ker (coverMap X A F) ≤ LinearMap.ker (coverValue X A F lambda) := by
  intro d hd
  change coverMap X A F d = 0 at hd
  change coverValue X A F lambda d = 0
  obtain ⟨L,hneL,hLF,w,hw,hv⟩ :=
    coverSum_finite_representation X A hA hB F hF hopen lambda hcompat d
  have hw0 : (globalMap X A (unionOf X L)).hom w = 0 := hw.trans hd
  obtain ⟨M,hneM,hMF,hLM,hIncl,hzero⟩ :=
    actual_relative_h2_finite_open_union_relation_localization
      X A F hF hopen hcover L hneL hLF w hw0
  have hc := congrArg (fun f : Functional X A (unionOf X L) => f w)
    (finiteFunctional_coherence X A hA hB F hopen lambda hcompat L M hneL hLF hMF hLM)
  change finiteFunctional X A hA hB F hopen lambda hcompat M hMF
      ((localMap X A (unionOf X L) (unionOf X M) hIncl).hom w) =
    finiteFunctional X A hA hB F hopen lambda hcompat L hLF w at hc
  change (localMap X A (unionOf X L) (unionOf X M) hIncl).hom w = 0 at hzero
  rw [hzero,map_zero] at hc
  exact hv.symm.trans hc.symm

/-- Compatible functionals on EVERY original cover member have a UNIQUE
functional on the ORIGINAL actual global relative H2. The null-relation
localization dependency is essential in addition to cover generation. -/
theorem actual_open_cover_relative_h2_functional_gluing_of_basis :
    ∀ (X : Type u) [TopologicalSpace X] (A : Set X)
      (hA : IsOpen A)
      (hB : ∀ (x : X) (O : Set X), IsOpen O → x ∈ O →
        ∃ B : Set X, IsOpen B ∧ x ∈ B ∧ B ⊆ O ∧
          ContractibleSpace ↥B ∧ PathConnectedSpace ↥(A ∩ B))
      (F : Set (Set X)) (hF : F.Nonempty)
      (hopen : ∀ B ∈ F, IsOpen B) (hcover : ⋃₀ F = Set.univ)
      (lambda : ∀ B : F,
        ((actualSubsetSourcePair X B.val A).homology integerCoefficient.{u} 2 : ModuleCat.{u} ℤ)
          →ₗ[ℤ] ℤ)
      (hcompat : ∀ B C : F,
        (lambda B).comp
            (SSetPair.homologyMap
              (actualRelativeSubsetMap X (B.val ∩ C.val) B.val A Set.inter_subset_left)
              integerCoefficient.{u} 2).hom =
          (lambda C).comp
            (SSetPair.homologyMap
              (actualRelativeSubsetMap X (B.val ∩ C.val) C.val A Set.inter_subset_right)
              integerCoefficient.{u} 2).hom),
      ∃! ell : ((actualSingularPair X A).homology integerCoefficient.{u} 2 : ModuleCat.{u} ℤ)
          →ₗ[ℤ] ℤ,
        ∀ B : F, ell.comp
          (SSetPair.homologyMap (actualSubsetPairMap X B.val A)
            integerCoefficient.{u} 2).hom = lambda B := by
  intro X _ A hA hB F hF hopen hcover lambda hcompat
  classical
  let G := coverMap X A F
  let Phi := coverValue X A F lambda
  have hG : Function.Surjective G := coverMap_surjective X A hA hB F hF hopen hcover
  have hker : LinearMap.ker G ≤ LinearMap.ker Phi :=
    cover_kernel_killed X A hA hB F hF hopen hcover lambda hcompat
  obtain ⟨ell,hfactor,hUnique⟩ := unique_linear_descent G hG Phi hker
  have hrestr : ∀ B : F, ell.comp
      (SSetPair.homologyMap (actualSubsetPairMap X B.val A)
        integerCoefficient.{u} 2).hom = lambda B := by
    intro B
    apply LinearMap.ext
    intro a
    have ha := congrArg (fun f : CoverSum X A F →ₗ[ℤ] ℤ => f
      (DirectSum.lof ℤ F (fun B : F => RH X A B.val 2) B a)) hfactor
    simpa only [LinearMap.comp_apply,G,Phi,coverMap_lof,coverValue_lof,globalMap] using ha
  refine ⟨ell,hrestr,?_⟩
  intro psi hp
  apply hUnique psi
  apply DirectSum.linearMap_ext (R := ℤ)
    (M := fun B : F => (RH X A B.val 2 : Type u))
  intro B
  apply LinearMap.ext
  intro a
  have ha := congrArg (fun f : RH X A B.val 2 →ₗ[ℤ] ℤ => f a) (hp B)
  simpa only [LinearMap.comp_apply,G,Phi,coverMap_lof,coverValue_lof,globalMap] using ha

/-- ALL original broad witnesses and every SAME original packet supply the
actual geometry. The compatible local functionals remain HONEST inputs;
this theorem does not construct the chart meridian family itself. -/
theorem ball_safe_packet_actual_open_cover_relative_h2_functional_gluing :
    ∀ (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
      (c : Plane ≃L[ℝ] ℂ)
      (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
      (w : ClassicalSliceWitness.{u} (targetKnot m))
      (P : BallSafeChosenPacket m hm h2 w)
      (W : Set SphereChart.E4) (hW : IsOpen W)
      (F : Set (Set (ULift.{u} ↥W))) (hF : F.Nonempty)
      (hopen : ∀ B ∈ F, IsOpen B) (hcover : ⋃₀ F = Set.univ)
      (lambda : ∀ B : F,
        ((actualSubsetSourcePair (ULift.{u} ↥W) B.val
          (fun x : ULift.{u} ↥W => x.down.val ∉ P.K)).homology
          integerCoefficient.{u} 2 : ModuleCat.{u} ℤ) →ₗ[ℤ] ℤ)
      (hcompat : ∀ B C : F,
        (lambda B).comp
            (SSetPair.homologyMap
              (actualRelativeSubsetMap (ULift.{u} ↥W) (B.val ∩ C.val) B.val
                (fun x : ULift.{u} ↥W => x.down.val ∉ P.K) Set.inter_subset_left)
              integerCoefficient.{u} 2).hom =
          (lambda C).comp
            (SSetPair.homologyMap
              (actualRelativeSubsetMap (ULift.{u} ↥W) (B.val ∩ C.val) C.val
                (fun x : ULift.{u} ↥W => x.down.val ∉ P.K) Set.inter_subset_right)
              integerCoefficient.{u} 2).hom),
      ∃! ell : ((actualSingularPair (ULift.{u} ↥W)
          (fun x : ULift.{u} ↥W => x.down.val ∉ P.K)).homology
          integerCoefficient.{u} 2 : ModuleCat.{u} ℤ) →ₗ[ℤ] ℤ,
        ∀ B : F, ell.comp
          (SSetPair.homologyMap
            (actualSubsetPairMap (ULift.{u} ↥W) B.val
              (fun x : ULift.{u} ↥W => x.down.val ∉ P.K))
            integerCoefficient.{u} 2).hom = lambda B := by
  intro e c m hm h2 w P W hW F hF hopen hcover lambda hcompat
  have hK : IsClosed P.K := ball_safe_packet_actual_closed_K m hm h2 w P
  have hCharts := ball_safe_packet_actual_wholeK_normalCharts e m hm h2 w P
  exact actual_open_cover_relative_h2_functional_gluing_of_basis
    (ULift.{u} ↥W) (fun x : ULift.{u} ↥W => x.down.val ∉ P.K)
    (actual_liftedComplement_isOpen P.K hK W)
    (actualPuncturedContractibleBasisA c P.K hK hCharts W hW)
    F hF hopen hcover lambda hcompat

end KnotHolonomy.ProofExecution20261021.Task0304ActualOpenCoverRelativeH2FunctionalGluing
