import KnotHolonomy.ContractRevision20261109.SourceRationalMayerVietorisCycle
import KnotHolonomy.Topology.SingularLoopNaturality

/-! A literal decomposition into U and V chains computes the actual
open-cover connecting morphism. The convention is (+iU,-iV). The output
is the homology of the actual small cycle mapped into the same ambient X.
No open cover or geometric deformation retract is assumed to exist here. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicTopology
universe u
namespace KnotHolonomy.ContractRevision20261109.SourceRationalMayerVietorisSplit
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality
open SourceRationalMayerVietoris SourceRationalMayerVietorisCycle
variable {X : TopCat.{u}} (U V : Set X)

abbrev intersectionLeft := chainMap
  (ContinuousMap.inclusion (Set.inter_subset_left (s:=U) (t:=V)))
abbrev intersectionRight := chainMap
  (ContinuousMap.inclusion (Set.inter_subset_right (s:=U) (t:=V)))

theorem actualMV_f_component (j : ℕ) :
    ((actualMVShortComplex U V).f).f j=
      (intersectionLeft U V).f j ≫
        (biprod.inl : chainComplexQ U ⟶ chainComplexQ U ⊞ chainComplexQ V).f j-
      (intersectionRight U V).f j ≫
        (biprod.inr : chainComplexQ V ⟶ chainComplexQ U ⊞ chainComplexQ V).f j := by
  change (biprod.lift (intersectionLeft U V) (-intersectionRight U V)).f j=_
  have h : biprod.lift (intersectionLeft U V) (-intersectionRight U V)=
      (intersectionLeft U V) ≫ biprod.inl-(intersectionRight U V) ≫ biprod.inr := by
    apply biprod.hom_ext <;> simp
  rw [h]
  rfl

def actualMVPairChain
    (a : rationalCoefficient.{u} ⟶ (chainComplexQ U).X 2)
    (b : rationalCoefficient.{u} ⟶ (chainComplexQ V).X 2) :
    rationalCoefficient.{u} ⟶ (actualMVShortComplex U V).X₂.X 2 :=
  a ≫ (biprod.inl : chainComplexQ U ⟶ chainComplexQ U ⊞ chainComplexQ V).f 2+
  b ≫ (biprod.inr : chainComplexQ V ⟶ chainComplexQ U ⊞ chainComplexQ V).f 2

theorem actualMVPairChain_boundary
    (a : rationalCoefficient.{u} ⟶ (chainComplexQ U).X 2)
    (b : rationalCoefficient.{u} ⟶ (chainComplexQ V).X 2)
    (c : rationalCoefficient.{u} ⟶ (chainComplexQ ↥(U∩V)).cycles 1)
    (ha : a ≫ (chainComplexQ U).d 2 1=
      c ≫ (chainComplexQ ↥(U∩V)).iCycles 1 ≫ (intersectionLeft U V).f 1)
    (hb : b ≫ (chainComplexQ V).d 2 1=
      -(c ≫ (chainComplexQ ↥(U∩V)).iCycles 1 ≫ (intersectionRight U V).f 1)) :
    actualMVPairChain U V a b ≫ (actualMVShortComplex U V).X₂.d 2 1=
      c ≫ (chainComplexQ ↥(U∩V)).iCycles 1 ≫ ((actualMVShortComplex U V).f).f 1 := by
  change (a ≫ (biprod.inl : chainComplexQ U ⟶ chainComplexQ U ⊞ chainComplexQ V).f 2+
    b ≫ (biprod.inr : chainComplexQ V ⟶ chainComplexQ U ⊞ chainComplexQ V).f 2) ≫
      (chainComplexQ U ⊞ chainComplexQ V).d 2 1=_
  rw [Preadditive.add_comp,Category.assoc,Category.assoc,
    (biprod.inl : chainComplexQ U ⟶ chainComplexQ U ⊞ chainComplexQ V).comm 2 1,
    (biprod.inr : chainComplexQ V ⟶ chainComplexQ U ⊞ chainComplexQ V).comm 2 1,
    ←Category.assoc,←Category.assoc,ha,hb,actualMV_f_component]
  simp only [Preadditive.comp_add,Preadditive.comp_neg,Preadditive.neg_comp,Category.assoc,sub_eq_add_neg]

theorem actualMVPairChain_cycle
    (a : rationalCoefficient.{u} ⟶ (chainComplexQ U).X 2)
    (b : rationalCoefficient.{u} ⟶ (chainComplexQ V).X 2)
    (c : rationalCoefficient.{u} ⟶ (chainComplexQ ↥(U∩V)).cycles 1)
    (ha : a ≫ (chainComplexQ U).d 2 1=
      c ≫ (chainComplexQ ↥(U∩V)).iCycles 1 ≫ (intersectionLeft U V).f 1)
    (hb : b ≫ (chainComplexQ V).d 2 1=
      -(c ≫ (chainComplexQ ↥(U∩V)).iCycles 1 ≫ (intersectionRight U V).f 1)) :
    (actualMVPairChain U V a b ≫ ((actualMVShortComplex U V).g).f 2) ≫
      (actualSmallComplex U V).d 2 1=0 := by
  change (actualMVPairChain U V a b ≫ ((actualMVShortComplex U V).g).f 2) ≫
    (actualMVShortComplex U V).X₃.d 2 1=0
  rw [Category.assoc,((actualMVShortComplex U V).g).comm 2 1,←Category.assoc,
    actualMVPairChain_boundary U V a b c ha hb]
  have hfg : ((actualMVShortComplex U V).f).f 1 ≫
      ((actualMVShortComplex U V).g).f 1=0 := by
    rw [←HomologicalComplex.comp_f,(actualMVShortComplex U V).zero]
    rfl
  simp only [Category.assoc,hfg,comp_zero]

def actualMVSmallCycle
    (a : rationalCoefficient.{u} ⟶ (chainComplexQ U).X 2)
    (b : rationalCoefficient.{u} ⟶ (chainComplexQ V).X 2)
    (c : rationalCoefficient.{u} ⟶ (chainComplexQ ↥(U∩V)).cycles 1)
    (ha : a ≫ (chainComplexQ U).d 2 1=
      c ≫ (chainComplexQ ↥(U∩V)).iCycles 1 ≫ (intersectionLeft U V).f 1)
    (hb : b ≫ (chainComplexQ V).d 2 1=
      -(c ≫ (chainComplexQ ↥(U∩V)).iCycles 1 ≫ (intersectionRight U V).f 1)) :
    rationalCoefficient.{u} ⟶ (actualSmallComplex U V).cycles 2 :=
  (actualSmallComplex U V).liftCycles
    (actualMVPairChain U V a b ≫ ((actualMVShortComplex U V).g).f 2) 1 (by simp)
    (actualMVPairChain_cycle U V a b c ha hb)

theorem actualMVSmallCycle_boundary
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U∪V=Set.univ)
    (a : rationalCoefficient.{u} ⟶ (chainComplexQ U).X 2)
    (b : rationalCoefficient.{u} ⟶ (chainComplexQ V).X 2)
    (c : rationalCoefficient.{u} ⟶ (chainComplexQ ↥(U∩V)).cycles 1)
    (ha : a ≫ (chainComplexQ U).d 2 1=
      c ≫ (chainComplexQ ↥(U∩V)).iCycles 1 ≫ (intersectionLeft U V).f 1)
    (hb : b ≫ (chainComplexQ V).d 2 1=
      -(c ≫ (chainComplexQ ↥(U∩V)).iCycles 1 ≫ (intersectionRight U V).f 1)) :
    actualMVSmallCycle U V a b c ha hb ≫ (actualSmallComplex U V).homologyπ 2 ≫
      SSet.homologyMap (actualSmallSet U V).ι rationalCoefficient 2 ≫
      rationalBoundary hU hV hUV = c ≫ (chainComplexQ ↥(U∩V)).homologyπ 1 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply actualBoundary_on_small_cycle hU hV hUV
    ((actualMVSmallCycle U V a b c ha hb).hom z)
    ((actualMVPairChain U V a b).hom z) ?_ (c.hom z) ?_
  · have h := HomologicalComplex.liftCycles_i (actualSmallComplex U V)
      (actualMVPairChain U V a b ≫ ((actualMVShortComplex U V).g).f 2) 1 (by simp)
      (actualMVPairChain_cycle U V a b c ha hb)
    exact (congrArg (fun f => f.hom z) h).symm
  · exact (congrArg (fun f => f.hom z) (actualMVPairChain_boundary U V a b c ha hb)).symm

#print axioms actualMV_f_component
#print axioms actualMVSmallCycle_boundary
end KnotHolonomy.ContractRevision20261109.SourceRationalMayerVietorisSplit
