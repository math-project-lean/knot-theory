import KnotHolonomy.ContractRevision20261109.SourceRationalMayerVietoris
import TauCeti.Algebra.Homology.ModuleCat.Basic
import KnotHolonomy.Topology.SingularLoopClass

/-!
The actual open-cover Mayer--Vietoris boundary evaluated on an actual
small singular two-cycle and its chain lift.  The first short-complex map
has the SAME (+i_U,-i_V) convention, so the intersection one-cycle has its
literal sign.  Physical membrane callers must construct these actual
small chains and their lifts in the original geometric open cover.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicTopology
universe u
namespace KnotHolonomy.ContractRevision20261109.SourceRationalMayerVietorisCycle
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open SourceRationalMayerVietoris

variable {X : TopCat.{u}} (U V : Set X)

abbrev actualSmallSet := X.smallSingularSubcomplex ![U,V]

abbrev actualSmallComplex := SSet.chainComplex (actualSmallSet U V) rationalCoefficient.{u}

abbrev actualMVShortComplex :=
  ((TopCat.isPushout_toSSet_inter_smallSingularSubcomplex U V).map
    ((SSet.chainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient.{u})).shortComplex

theorem actualMVShortExact : (actualMVShortComplex U V).ShortExact :=
  SSet.shortExact_mayerVietorisShortComplex rationalCoefficient
    (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex U V)

variable {U V} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V=Set.univ)

theorem actualBoundary_on_small_cycle
    (z : (actualSmallComplex U V).cycles 2)
    (v : (actualMVShortComplex U V).X₂.X 2)
    (hv : (((actualMVShortComplex U V).g).f 2).hom v=
      ((actualSmallComplex U V).iCycles 2).hom z)
    (c : (chainComplexQ ↥(U ∩ V)).cycles 1)
    (hc : (((actualMVShortComplex U V).f).f 1).hom
      (((chainComplexQ ↥(U ∩ V)).iCycles 1).hom c)=
        ((actualMVShortComplex U V).X₂.d 2 1).hom v) :
    (rationalBoundary hU hV hUV).hom
      ((SSet.homologyMap (actualSmallSet U V).ι rationalCoefficient 2).hom
        (((actualSmallComplex U V).homologyπ 2).hom z))=
      ((chainComplexQ ↥(U ∩ V)).homologyπ 1).hom c := by
  rw [←ModuleCat.comp_apply]
  change (SSet.homologyMap (actualSmallSet U V).ι rationalCoefficient 2 ≫
    TopCat.mayerVietorisδ rationalCoefficient hU hV hUV 2 1 rfl).hom _=_
  rw [TopCat.homologyMap_ι_comp_mayerVietorisδ rationalCoefficient hU hV hUV 2 1 rfl]
  exact (actualMVShortExact U V).moduleCat_δ_homologyπ 2 1 rfl z v hv c hc

#print axioms actualMVShortExact
#print axioms actualBoundary_on_small_cycle
end KnotHolonomy.ContractRevision20261109.SourceRationalMayerVietorisCycle
