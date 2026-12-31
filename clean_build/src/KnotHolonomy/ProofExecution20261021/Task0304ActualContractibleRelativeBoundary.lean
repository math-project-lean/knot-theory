import KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair
import KnotHolonomy.Unknotting.SphereChart
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.Convex.Contractible
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
The relative connecting morphism is bijective for an actual contractible ambient
space, with the ORIGINAL universe-u integer singular homology objects.
Ambient H1 and H2 vanishing are proved from a genuine homotopy equivalence to a
point with the SAME integerCoefficient.u, rather than assumed.

For the actual lifted E4 complement, the resulting linear equivalence has exactly
the canonical relative connecting morphism followed by the actual H1 map of the
literal subtype-of-ULift to ULift-of-subtype homeomorphism as its forward map.
This supplies no Thom/intersection evaluation, normal-disk value1, primitive
meridian functional, relative fundamental class, W or fixed Gauss conclusion.
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u

/-- The actual continuous forward map, retained under the spelling in the fixed
contract. Its underlying function is definitionally the homeomorphism itself. -/
def _root_.Homeomorph.toContinuousMap {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y) : ContinuousMap X Y :=
  ⟨h, h.continuous_toFun⟩

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualContractibleRelativeBoundary

open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair
open KnotHolonomy.Unknotting

/-- The actual coefficient object is unchanged while the ambient space is
contracted to a point in the same universe. -/
private theorem actual_integer_higher_homology_isZero_of_contractible
    (X : Type u) [TopologicalSpace X] [ContractibleSpace X]
    (n : ℕ) (hn : n ≠ 0) : IsZero (HnObjectZ n X) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv X (ULift.{u} Unit)
  let f : TopCat.of X ⟶ TopCat.of (ULift.{u} Unit) := TopCat.ofHom e.toFun
  let g : TopCat.of (ULift.{u} Unit) ⟶ TopCat.of X := TopCat.ofHom e.invFun
  obtain ⟨H⟩ := e.left_inv
  have hH : (HnFunctorZ n).map (f ≫ g) =
      (HnFunctorZ n).map (𝟙 (TopCat.of X)) := by
    exact (show TopCat.Homotopy (f ≫ g) (𝟙 (TopCat.of X)) from H).congr_homologyMap_singularChainComplexFunctor integerCoefficient.{u} n
  have hpoint : IsZero (HnObjectZ n (ULift.{u} Unit)) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{u} ℤ) n integerCoefficient.{u} (TopCat.of (ULift.{u} Unit)) hn
  apply (IsZero.iff_id_eq_zero (HnObjectZ n X)).2
  calc
    𝟙 (HnObjectZ n X) =
        (HnFunctorZ n).map (𝟙 (TopCat.of X)) := ((HnFunctorZ n).map_id _).symm
    _ = (HnFunctorZ n).map (f ≫ g) := hH.symm
    _ = (HnFunctorZ n).map f ≫ (HnFunctorZ n).map g :=
      (HnFunctorZ n).map_comp f g
    _ = 0 := by rw [hpoint.eq_zero_of_tgt ((HnFunctorZ n).map f), zero_comp]

/-- Both ambient vanishing facts are discharged from actual contractibility;
the relative long exact sequence then proves bijectivity of the ORIGINAL delta. -/
theorem actual_relative_boundary_bijective_of_contractible :
    ∀ (X : Type u) [TopologicalSpace X] [ContractibleSpace X] (U : Set X),
      Function.Bijective (actualRelativeBoundaryZ X U).hom := by
  intro X _ _ U
  let : Subsingleton (HnZ 1 X) := ModuleCat.subsingleton_of_isZero
    (actual_integer_higher_homology_isZero_of_contractible X 1 (by decide))
  let : Subsingleton (HnZ 2 X) := ModuleCat.subsingleton_of_isZero
    (actual_integer_higher_homology_isZero_of_contractible X 2 (by decide))
  have hExact1 := (actualSingularPair X U).homology_exact₁ integerCoefficient.{u} 2 1
  have hExact3 := (actualSingularPair X U).homology_exact₃ integerCoefficient.{u} 2 1
  refine ⟨?_,?_⟩
  · intro a b hab
    have hδ : (actualRelativeBoundaryZ X U).hom (a-b) = 0 := by
      rw [map_sub,hab,sub_self]
    obtain ⟨z,hz⟩ := (ShortComplex.moduleCat_exact_iff _).mp hExact3 (a-b) hδ
    have hz0 : z = 0 := Subsingleton.elim (α := HnZ 2 X) z 0
    have hab0 : a-b = 0 := by
      rw [← hz,hz0,map_zero]
    exact sub_eq_zero.mp hab0
  · intro y
    exact (ShortComplex.moduleCat_exact_iff _).mp hExact1 y
      (Subsingleton.elim (α := HnZ 1 X) _ _)

/-- The actual lifted ambient complement as a subset of ULift E4. -/
def actualLiftedComplementSet (K : Set SphereChart.E4) : Set (ULift.{u} SphereChart.E4) :=
  {x | x.down ∉ K}

/-- The literal homeomorphism from subtype-of-ULift to ULift-of-subtype.
Both spaces carry their inherited actual topologies. -/
def actualLiftedComplementHomeomorph (K : Set SphereChart.E4) :
    ↥(actualLiftedComplementSet.{u} K) ≃ₜ
      ULift.{u} {x : SphereChart.E4 // x ∉ K} where
  toFun x := ULift.up ⟨x.val.down,x.property⟩
  invFun x := ⟨ULift.up x.down.val,x.down.property⟩
  left_inv x := by
    rcases x with ⟨⟨x⟩,hx⟩
    rfl
  right_inv x := by
    rcases x with ⟨⟨x,hx⟩⟩
    rfl
  continuous_toFun := continuous_uliftUp.comp
    ((continuous_uliftDown.comp continuous_subtype_val).subtype_mk fun x => x.property)
  continuous_invFun := (continuous_uliftUp.comp
    (continuous_subtype_val.comp continuous_uliftDown)).subtype_mk fun x => x.down.property

/-- This is an actual contractibility instance, obtained by the literal lift
homeomorphism from the actual real topological vector space E4. -/
private instance actual_ulift_e4_contractible :
    ContractibleSpace (ULift.{u} SphereChart.E4) :=
  (Homeomorph.ulift : ULift.{u} SphereChart.E4 ≃ₜ SphereChart.E4).contractibleSpace

/-- In actual lifted E4, the canonical relative delta followed by the actual H1
map of the literal lift homeomorphism is a linear equivalence onto the ORIGINAL
integral H1 of the physical complement. The forward map is fixed exactly. -/
theorem actual_e4_complement_relative_boundary_linearEquiv :
    ∀ (K : Set SphereChart.E4),
      ∃ e : actualRelativeH2Z (ULift.{u} SphereChart.E4)
          (actualLiftedComplementSet.{u} K) ≃ₗ[ℤ]
          H1Z (ULift.{u} {x : SphereChart.E4 // x ∉ K}),
        e.toLinearMap =
          (H1ZFunctor.map (TopCat.ofHom
            (actualLiftedComplementHomeomorph.{u} K).toContinuousMap)).hom.comp
            (actualRelativeBoundaryZ (ULift.{u} SphereChart.E4)
              (actualLiftedComplementSet.{u} K)).hom := by
  intro K
  let eδ := LinearEquiv.ofBijective
    (actualRelativeBoundaryZ (ULift.{u} SphereChart.E4)
      (actualLiftedComplementSet.{u} K)).hom
    (actual_relative_boundary_bijective_of_contractible
      (ULift.{u} SphereChart.E4) (actualLiftedComplementSet.{u} K))
  let eh := ((H1ZFunctor).mapIso
    (TopCat.isoOfHomeo
      (X := TopCat.of ↥(actualLiftedComplementSet.{u} K))
      (Y := TopCat.of (ULift.{u} {x : SphereChart.E4 // x ∉ K}))
      (actualLiftedComplementHomeomorph.{u} K))).toLinearEquiv
  exact ⟨eδ.trans eh,rfl⟩

end KnotHolonomy.ProofExecution20261021.Task0304ActualContractibleRelativeBoundary
