import KnotHolonomy.Geometry.SurfaceHomology
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic

/-!
Actual Mayer–Vietoris maps with the SAME original rational coefficient
object and H1 functor.  The first intersection map has signs (+iU,-iV).
The actual cap cover and its vanishing groups must still be supplied.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open CategoryTheory Limits AlgebraicTopology

universe u
namespace KnotHolonomy.ContractRevision20261109.SourceRationalMayerVietoris
open KnotHolonomy.Geometry.SurfaceHomology

abbrev rationalHomologyFunctor (n : ℕ) : TopCat.{u} ⥤ ModuleCat.{u} ℚ :=
  (singularHomologyFunctor (ModuleCat.{u} ℚ) n).obj rationalCoefficient.{u}

abbrev H2Object (X : Type u) [TopologicalSpace X] : ModuleCat.{u} ℚ :=
  (rationalHomologyFunctor 2).obj (TopCat.of X)

variable {X : TopCat.{u}} (U V : Set X)

def rationalIntersectionMap : H1Object ↥(U ∩ V) ⟶ H1Object U ⊞ H1Object V :=
  biprod.lift
    (H1Functor.map (TopCat.ofHom
      (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V)))))
    (-H1Functor.map (TopCat.ofHom
      (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V)))))

theorem rationalIntersectionMap_fst :
    rationalIntersectionMap U V ≫ biprod.fst =
      H1Functor.map (TopCat.ofHom
        (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V)))) := by
  exact biprod.lift_fst _ _

theorem rationalIntersectionMap_snd :
    rationalIntersectionMap U V ≫ biprod.snd =
      -H1Functor.map (TopCat.ofHom
        (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V)))) := by
  exact biprod.lift_snd _ _

variable {U V} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)

def rationalBoundary : H2Object X ⟶ H1Object ↥(U ∩ V) :=
  TopCat.mayerVietorisδ rationalCoefficient hU hV hUV 2 1 rfl

theorem rationalBoundary_intersection_zero :
    rationalBoundary hU hV hUV ≫ rationalIntersectionMap U V = 0 :=
  TopCat.mayerVietorisδ_toBiprod rationalCoefficient hU hV hUV 2 1 rfl

theorem rationalBoundary_exact_H1 :
    (ShortComplex.mk _ _ (rationalBoundary_intersection_zero hU hV hUV)).Exact :=
  TopCat.mayerVietoris_exact₁ rationalCoefficient hU hV hUV 2 1 rfl

theorem rationalBoundary_exact_H2 :
    (ShortComplex.mk _ _
      (TopCat.mayerVietorisFromBiprod_δ rationalCoefficient hU hV hUV 2 1 rfl)).Exact :=
  TopCat.mayerVietoris_exact₃ rationalCoefficient hU hV hUV 2 1 rfl

include hU hV hUV in
theorem rationalCover_exact_biprod_H1 :
    (ShortComplex.mk _ _
      (SSet.mayerVietorisToBiprod_fromBiprod rationalCoefficient
        ((TopCat.commSq_ofHom_inter U V).map TopCat.toSSet) 1)).Exact :=
  TopCat.mayerVietoris_exact₂ rationalCoefficient hU hV hUV 1

#print axioms rationalIntersectionMap_fst
#print axioms rationalIntersectionMap_snd
#print axioms rationalBoundary_exact_H1
#print axioms rationalBoundary_exact_H2
#print axioms rationalCover_exact_biprod_H1
end KnotHolonomy.ContractRevision20261109.SourceRationalMayerVietoris
