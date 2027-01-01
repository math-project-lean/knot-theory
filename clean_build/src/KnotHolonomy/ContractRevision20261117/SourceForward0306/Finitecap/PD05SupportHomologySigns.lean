import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05SupportMayerVietorisTransport
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Limits
attribute [local instance] preservesBinaryBiproduct_of_preservesBiproduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
open DG01
variable {X : Type} [TopologicalSpace X] (K L : Set X) (n : ℕ)
local notation "H" => HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) n

def supportMiddleHomologyEquiv :
    (H).obj (supportChains K ⊞ supportChains L) ≅ supportH n K ⊞ supportH n L :=
  (H).mapBiprod (supportChains K) (supportChains L)

theorem homologySignedT_coordinate :
    (H).map (nativeChainT K L) ≫ (supportMiddleHomologyEquiv K L n).hom = nativeHomologyT n K L := by
  unfold nativeChainT nativeHomologyT supportMiddleHomologyEquiv
  rw [biprod.map_lift_mapBiprod,Functor.map_neg]
  rfl

theorem homologySignedF_coordinate :
    (supportMiddleHomologyEquiv K L n).inv ≫ (H).map (nativeChainF K L) = nativeHomologyF n K L := by
  unfold nativeChainF nativeHomologyF supportMiddleHomologyEquiv
  rw [biprod.mapBiprod_inv_map_desc]
  rfl

#print axioms homologySignedT_coordinate
#print axioms homologySignedF_coordinate
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
