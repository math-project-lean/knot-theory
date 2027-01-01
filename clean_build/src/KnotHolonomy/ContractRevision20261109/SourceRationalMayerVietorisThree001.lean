import KnotHolonomy.ContractRevision20261109.SourceRationalMayerVietorisAmbient

/-! Exact actual Mayer boundary in the degrees needed by the original
four-cube: H3 of the puncture to H2 of the original overlap. The first
short-complex arrow retains (+iU,-iV). Actual geometric chains and their
support are supplied separately; this is not a final Input assumption. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicTopology
universe u
namespace KnotHolonomy.ContractRevision20261109.SourceRationalMayerVietorisThree001
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality
open SourceRationalMayerVietorisCycle SourceRationalMayerVietorisSplit SourceRationalMayerVietorisAmbient
variable {X:TopCat.{u}} (U V:Set X)

def boundaryThree {U V:Set X} (hU:IsOpen U) (hV:IsOpen V) (hUV:U∪V=Set.univ) :=
  TopCat.mayerVietorisδ rationalCoefficient hU hV hUV 3 2 rfl

section Boundary
variable {U V} (hU:IsOpen U) (hV:IsOpen V) (hUV:U∪V=Set.univ)

theorem boundaryThree_on_small_cycle
    (z : (actualSmallComplex U V).cycles 3)
    (v : (actualMVShortComplex U V).X₂.X 3)
    (hv : (((actualMVShortComplex U V).g).f 3).hom v=
      ((actualSmallComplex U V).iCycles 3).hom z)
    (c : (chainComplexQ ↥(U ∩ V)).cycles 2)
    (hc : (((actualMVShortComplex U V).f).f 2).hom
      (((chainComplexQ ↥(U ∩ V)).iCycles 2).hom c)=
        ((actualMVShortComplex U V).X₂.d 3 2).hom v) :
    (boundaryThree hU hV hUV).hom
      ((SSet.homologyMap (actualSmallSet U V).ι rationalCoefficient 3).hom
        (((actualSmallComplex U V).homologyπ 3).hom z))=
      ((chainComplexQ ↥(U ∩ V)).homologyπ 2).hom c := by
  rw [←ModuleCat.comp_apply]
  change (SSet.homologyMap (actualSmallSet U V).ι rationalCoefficient 3 ≫
    TopCat.mayerVietorisδ rationalCoefficient hU hV hUV 3 2 rfl).hom _=_
  rw [TopCat.homologyMap_ι_comp_mayerVietorisδ rationalCoefficient hU hV hUV 3 2 rfl]
  exact (actualMVShortExact U V).moduleCat_δ_homologyπ 3 2 rfl z v hv c hc

end Boundary

def mvThreePairChain
    (a : rationalCoefficient.{u} ⟶ (chainComplexQ U).X 3)
    (b : rationalCoefficient.{u} ⟶ (chainComplexQ V).X 3) :
    rationalCoefficient.{u} ⟶ (actualMVShortComplex U V).X₂.X 3 :=
  a ≫ (biprod.inl : chainComplexQ U ⟶ chainComplexQ U ⊞ chainComplexQ V).f 3+
  b ≫ (biprod.inr : chainComplexQ V ⟶ chainComplexQ U ⊞ chainComplexQ V).f 3

theorem mvThreePairChain_boundary
    (a : rationalCoefficient.{u} ⟶ (chainComplexQ U).X 3)
    (b : rationalCoefficient.{u} ⟶ (chainComplexQ V).X 3)
    (c : rationalCoefficient.{u} ⟶ (chainComplexQ ↥(U∩V)).cycles 2)
    (ha : a ≫ (chainComplexQ U).d 3 2=
      c ≫ (chainComplexQ ↥(U∩V)).iCycles 2 ≫ (intersectionLeft U V).f 2)
    (hb : b ≫ (chainComplexQ V).d 3 2=
      -(c ≫ (chainComplexQ ↥(U∩V)).iCycles 2 ≫ (intersectionRight U V).f 2)) :
    mvThreePairChain U V a b ≫ (actualMVShortComplex U V).X₂.d 3 2=
      c ≫ (chainComplexQ ↥(U∩V)).iCycles 2 ≫ ((actualMVShortComplex U V).f).f 2 := by
  change (a ≫ (biprod.inl : chainComplexQ U ⟶ chainComplexQ U ⊞ chainComplexQ V).f 3+
    b ≫ (biprod.inr : chainComplexQ V ⟶ chainComplexQ U ⊞ chainComplexQ V).f 3) ≫
      (chainComplexQ U ⊞ chainComplexQ V).d 3 2=_
  rw [Preadditive.add_comp,Category.assoc,Category.assoc,
    (biprod.inl : chainComplexQ U ⟶ chainComplexQ U ⊞ chainComplexQ V).comm 3 2,
    (biprod.inr : chainComplexQ V ⟶ chainComplexQ U ⊞ chainComplexQ V).comm 3 2,
    ←Category.assoc,←Category.assoc,ha,hb,actualMV_f_component]
  simp only [Preadditive.comp_add,Preadditive.comp_neg,Preadditive.neg_comp,Category.assoc,sub_eq_add_neg]

theorem mvThreePairChain_cycle
    (a : rationalCoefficient.{u} ⟶ (chainComplexQ U).X 3)
    (b : rationalCoefficient.{u} ⟶ (chainComplexQ V).X 3)
    (c : rationalCoefficient.{u} ⟶ (chainComplexQ ↥(U∩V)).cycles 2)
    (ha : a ≫ (chainComplexQ U).d 3 2=
      c ≫ (chainComplexQ ↥(U∩V)).iCycles 2 ≫ (intersectionLeft U V).f 2)
    (hb : b ≫ (chainComplexQ V).d 3 2=
      -(c ≫ (chainComplexQ ↥(U∩V)).iCycles 2 ≫ (intersectionRight U V).f 2)) :
    (mvThreePairChain U V a b ≫ ((actualMVShortComplex U V).g).f 3) ≫
      (actualSmallComplex U V).d 3 2=0 := by
  change (mvThreePairChain U V a b ≫ ((actualMVShortComplex U V).g).f 3) ≫
    (actualMVShortComplex U V).X₃.d 3 2=0
  rw [Category.assoc,((actualMVShortComplex U V).g).comm 3 2,←Category.assoc,
    mvThreePairChain_boundary U V a b c ha hb]
  have hfg : ((actualMVShortComplex U V).f).f 2 ≫
      ((actualMVShortComplex U V).g).f 2=0 := by
    rw [←HomologicalComplex.comp_f,(actualMVShortComplex U V).zero]
    rfl
  simp only [Category.assoc,hfg,comp_zero]

def mvThreeSmallCycle
    (a : rationalCoefficient.{u} ⟶ (chainComplexQ U).X 3)
    (b : rationalCoefficient.{u} ⟶ (chainComplexQ V).X 3)
    (c : rationalCoefficient.{u} ⟶ (chainComplexQ ↥(U∩V)).cycles 2)
    (ha : a ≫ (chainComplexQ U).d 3 2=
      c ≫ (chainComplexQ ↥(U∩V)).iCycles 2 ≫ (intersectionLeft U V).f 2)
    (hb : b ≫ (chainComplexQ V).d 3 2=
      -(c ≫ (chainComplexQ ↥(U∩V)).iCycles 2 ≫ (intersectionRight U V).f 2)) :
    rationalCoefficient.{u} ⟶ (actualSmallComplex U V).cycles 3 :=
  (actualSmallComplex U V).liftCycles
    (mvThreePairChain U V a b ≫ ((actualMVShortComplex U V).g).f 3) 2 (by simp)
    (mvThreePairChain_cycle U V a b c ha hb)

theorem mvThreeSmallCycle_boundary
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U∪V=Set.univ)
    (a : rationalCoefficient.{u} ⟶ (chainComplexQ U).X 3)
    (b : rationalCoefficient.{u} ⟶ (chainComplexQ V).X 3)
    (c : rationalCoefficient.{u} ⟶ (chainComplexQ ↥(U∩V)).cycles 2)
    (ha : a ≫ (chainComplexQ U).d 3 2=
      c ≫ (chainComplexQ ↥(U∩V)).iCycles 2 ≫ (intersectionLeft U V).f 2)
    (hb : b ≫ (chainComplexQ V).d 3 2=
      -(c ≫ (chainComplexQ ↥(U∩V)).iCycles 2 ≫ (intersectionRight U V).f 2)) :
    mvThreeSmallCycle U V a b c ha hb ≫ (actualSmallComplex U V).homologyπ 3 ≫
      SSet.homologyMap (actualSmallSet U V).ι rationalCoefficient 3 ≫
      boundaryThree hU hV hUV = c ≫ (chainComplexQ ↥(U∩V)).homologyπ 2 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply boundaryThree_on_small_cycle hU hV hUV
    ((mvThreeSmallCycle U V a b c ha hb).hom z)
    ((mvThreePairChain U V a b).hom z) ?_ (c.hom z) ?_
  · have h := HomologicalComplex.liftCycles_i (actualSmallComplex U V)
      (mvThreePairChain U V a b ≫ ((actualMVShortComplex U V).g).f 3) 2 (by simp)
      (mvThreePairChain_cycle U V a b c ha hb)
    exact (congrArg (fun f => f.hom z) h).symm
  · exact (congrArg (fun f => f.hom z) (mvThreePairChain_boundary U V a b c ha hb)).symm


theorem mvThreePairChain_ambient
    (a : rationalCoefficient.{u} ⟶ (chainComplexQ U).X 3)
    (b : rationalCoefficient.{u} ⟶ (chainComplexQ V).X 3) :
    mvThreePairChain U V a b ≫ ((actualMVShortComplex U V).g).f 3 ≫
      (actualSmallInclusionChain U V).f 3=
      a ≫ (chainMap (ContinuousMap.subtypeVal U)).f 3+
      b ≫ (chainMap (ContinuousMap.subtypeVal V)).f 3 := by
  rw [mvThreePairChain,Preadditive.add_comp]
  simp only [Category.assoc,←HomologicalComplex.comp_f,
    actualMV_left_to_ambient,actualMV_right_to_ambient]

theorem mvThreeSmallCycle_ambient
    (a : rationalCoefficient.{u} ⟶ (chainComplexQ U).X 3)
    (b : rationalCoefficient.{u} ⟶ (chainComplexQ V).X 3)
    (c : rationalCoefficient.{u} ⟶ (chainComplexQ ↥(U∩V)).cycles 2)
    (ha : a ≫ (chainComplexQ U).d 3 2=
      c ≫ (chainComplexQ ↥(U∩V)).iCycles 2 ≫ (intersectionLeft U V).f 2)
    (hb : b ≫ (chainComplexQ V).d 3 2=
      -(c ≫ (chainComplexQ ↥(U∩V)).iCycles 2 ≫ (intersectionRight U V).f 2)) :
    mvThreeSmallCycle U V a b c ha hb ≫
      HomologicalComplex.cyclesMap (actualSmallInclusionChain U V) 3 ≫
      (chainComplexQ X).iCycles 3=
      a ≫ (chainMap (ContinuousMap.subtypeVal U)).f 3+
      b ≫ (chainMap (ContinuousMap.subtypeVal V)).f 3 := by
  rw [HomologicalComplex.cyclesMap_i,←Category.assoc]
  rw [mvThreeSmallCycle,HomologicalComplex.liftCycles_i]
  exact mvThreePairChain_ambient U V a b


#print axioms boundaryThree_on_small_cycle
#print axioms mvThreeSmallCycle_boundary
#print axioms mvThreeSmallCycle_ambient
end KnotHolonomy.ContractRevision20261109.SourceRationalMayerVietorisThree001
