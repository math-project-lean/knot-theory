import KnotHolonomy.ContractRevision20261109.SourceRationalMayerVietorisSplit
import KnotHolonomy.ContractRevision20261109.SourceSingularMembraneSplit

/-! The actual small-cycle comparison maps into the SAME ambient singular
complex. This provides the exact chain-level comparison needed to apply
the real connecting map to the original physical membrane class. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicTopology
universe u
namespace KnotHolonomy.ContractRevision20261109.SourceRationalMayerVietorisAmbient
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality
open SourceRationalMayerVietoris SourceRationalMayerVietorisCycle SourceRationalMayerVietorisSplit
open SourceSingularMembraneSplit
variable {X : TopCat.{u}} (U V : Set X)

abbrev actualSmallInclusionChain :=
  SSet.chainComplexMap (actualSmallSet U V).ι rationalCoefficient.{u}

theorem actualMV_left_to_ambient :
    (biprod.inl : chainComplexQ U ⟶ chainComplexQ U ⊞ chainComplexQ V) ≫
      (actualMVShortComplex U V).g ≫ actualSmallInclusionChain U V=
      chainMap (ContinuousMap.subtypeVal U) := by
  change biprod.inl ≫ biprod.desc _ _ ≫ actualSmallInclusionChain U V=_
  rw [←Category.assoc,biprod.inl_desc]
  change ((SSet.chainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient).map _ ≫
    ((SSet.chainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient).map _=_
  rw [←Functor.map_comp,TopCat.toSmallSingularSubcomplex_ι]
  rfl

theorem actualMV_right_to_ambient :
    (biprod.inr : chainComplexQ V ⟶ chainComplexQ U ⊞ chainComplexQ V) ≫
      (actualMVShortComplex U V).g ≫ actualSmallInclusionChain U V=
      chainMap (ContinuousMap.subtypeVal V) := by
  change biprod.inr ≫ biprod.desc _ _ ≫ actualSmallInclusionChain U V=_
  rw [←Category.assoc,biprod.inr_desc]
  change ((SSet.chainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient).map _ ≫
    ((SSet.chainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient).map _=_
  rw [←Functor.map_comp,TopCat.toSmallSingularSubcomplex_ι]
  rfl

theorem actualMVPairChain_ambient
    (a : rationalCoefficient.{u} ⟶ (chainComplexQ U).X 2)
    (b : rationalCoefficient.{u} ⟶ (chainComplexQ V).X 2) :
    actualMVPairChain U V a b ≫ ((actualMVShortComplex U V).g).f 2 ≫
      (actualSmallInclusionChain U V).f 2=
      a ≫ (chainMap (ContinuousMap.subtypeVal U)).f 2+
      b ≫ (chainMap (ContinuousMap.subtypeVal V)).f 2 := by
  rw [actualMVPairChain,Preadditive.add_comp]
  simp only [Category.assoc,←HomologicalComplex.comp_f,
    actualMV_left_to_ambient,actualMV_right_to_ambient]

theorem actualMVSmallCycle_ambient
    (a : rationalCoefficient.{u} ⟶ (chainComplexQ U).X 2)
    (b : rationalCoefficient.{u} ⟶ (chainComplexQ V).X 2)
    (c : rationalCoefficient.{u} ⟶ (chainComplexQ ↥(U∩V)).cycles 1)
    (ha : a ≫ (chainComplexQ U).d 2 1=
      c ≫ (chainComplexQ ↥(U∩V)).iCycles 1 ≫ (intersectionLeft U V).f 1)
    (hb : b ≫ (chainComplexQ V).d 2 1=
      -(c ≫ (chainComplexQ ↥(U∩V)).iCycles 1 ≫ (intersectionRight U V).f 1)) :
    actualMVSmallCycle U V a b c ha hb ≫
      HomologicalComplex.cyclesMap (actualSmallInclusionChain U V) 2 ≫
      (chainComplexQ X).iCycles 2=
      a ≫ (chainMap (ContinuousMap.subtypeVal U)).f 2+
      b ≫ (chainMap (ContinuousMap.subtypeVal V)).f 2 := by
  rw [HomologicalComplex.cyclesMap_i,←Category.assoc]
  rw [actualMVSmallCycle,HomologicalComplex.liftCycles_i]
  exact actualMVPairChain_ambient U V a b

#print axioms actualMV_left_to_ambient
#print axioms actualMVSmallCycle_ambient
end KnotHolonomy.ContractRevision20261109.SourceRationalMayerVietorisAmbient
