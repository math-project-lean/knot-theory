import SC30NamedMembraneMiddle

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
namespace KnotHolonomy.ContractRevision20261109.SC30NativeSignedSmallCycle
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality
open KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.CurrentMVShortExact
variable {X : TopCat.{0}} (U V : Set X)

abbrev actualSmallSet := X.smallSingularSubcomplex ![U,V]
abbrev actualSmallComplex := SSet.chainComplex (actualSmallSet U V) rationalCoefficient.{0}
abbrev actualMVShortComplex := signedPushoutComplex (currentSmallCoverChainPushout U V).toCommSq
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
    (a : rationalCoefficient.{0} ⟶ (chainComplexQ U).X 2)
    (b : rationalCoefficient.{0} ⟶ (chainComplexQ V).X 2) :
    rationalCoefficient.{0} ⟶ (actualMVShortComplex U V).X₂.X 2 :=
  a ≫ (biprod.inl : chainComplexQ U ⟶ chainComplexQ U ⊞ chainComplexQ V).f 2+
  b ≫ (biprod.inr : chainComplexQ V ⟶ chainComplexQ U ⊞ chainComplexQ V).f 2

theorem actualMVPairChain_boundary
    (a : rationalCoefficient.{0} ⟶ (chainComplexQ U).X 2)
    (b : rationalCoefficient.{0} ⟶ (chainComplexQ V).X 2)
    (c : rationalCoefficient.{0} ⟶ (chainComplexQ ↥(U∩V)).cycles 1)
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
    (a : rationalCoefficient.{0} ⟶ (chainComplexQ U).X 2)
    (b : rationalCoefficient.{0} ⟶ (chainComplexQ V).X 2)
    (c : rationalCoefficient.{0} ⟶ (chainComplexQ ↥(U∩V)).cycles 1)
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
    (a : rationalCoefficient.{0} ⟶ (chainComplexQ U).X 2)
    (b : rationalCoefficient.{0} ⟶ (chainComplexQ V).X 2)
    (c : rationalCoefficient.{0} ⟶ (chainComplexQ ↥(U∩V)).cycles 1)
    (ha : a ≫ (chainComplexQ U).d 2 1=
      c ≫ (chainComplexQ ↥(U∩V)).iCycles 1 ≫ (intersectionLeft U V).f 1)
    (hb : b ≫ (chainComplexQ V).d 2 1=
      -(c ≫ (chainComplexQ ↥(U∩V)).iCycles 1 ≫ (intersectionRight U V).f 1)) :
    rationalCoefficient.{0} ⟶ (actualSmallComplex U V).cycles 2 :=
  (actualSmallComplex U V).liftCycles
    (actualMVPairChain U V a b ≫ ((actualMVShortComplex U V).g).f 2) 1 (by simp)
    (actualMVPairChain_cycle U V a b c ha hb)

theorem actualMVSmallCycle_boundary
    (a : rationalCoefficient.{0} ⟶ (chainComplexQ U).X 2)
    (b : rationalCoefficient.{0} ⟶ (chainComplexQ V).X 2)
    (c : rationalCoefficient.{0} ⟶ (chainComplexQ ↥(U∩V)).cycles 1)
    (ha : a ≫ (chainComplexQ U).d 2 1=
      c ≫ (chainComplexQ ↥(U∩V)).iCycles 1 ≫ (intersectionLeft U V).f 1)
    (hb : b ≫ (chainComplexQ V).d 2 1=
      -(c ≫ (chainComplexQ ↥(U∩V)).iCycles 1 ≫ (intersectionRight U V).f 1)) :
    actualMVSmallCycle U V a b c ha hb ≫ (actualSmallComplex U V).homologyπ 2 ≫
      (currentSmallCoverChainShortExact U V).δ 2 1 rfl = c ≫ (chainComplexQ ↥(U∩V)).homologyπ 1 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply (currentSmallCoverChainShortExact U V).moduleCat_δ_homologyπ 2 1 rfl
    ((actualMVSmallCycle U V a b c ha hb).hom z)
    ((actualMVPairChain U V a b).hom z) ?_ (c.hom z) ?_
  · have h := HomologicalComplex.liftCycles_i (actualSmallComplex U V)
      (actualMVPairChain U V a b ≫ ((actualMVShortComplex U V).g).f 2) 1 (by simp)
      (actualMVPairChain_cycle U V a b c ha hb)
    exact (congrArg (fun f => f.hom z) h).symm
  · exact (congrArg (fun f => f.hom z) (actualMVPairChain_boundary U V a b c ha hb)).symm

abbrev actualSmallInclusionChain :=
  SSet.chainComplexMap (actualSmallSet U V).ι rationalCoefficient.{0}

theorem actualMV_left_to_ambient :
    (biprod.inl : chainComplexQ U ⟶ chainComplexQ U ⊞ chainComplexQ V) ≫
      (actualMVShortComplex U V).g ≫ actualSmallInclusionChain U V=
      chainMap (ContinuousMap.subtypeVal U) := by
  change biprod.inl ≫ biprod.desc _ _ ≫ actualSmallInclusionChain U V=_
  rw [←Category.assoc,biprod.inl_desc]
  change ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj rationalCoefficient).map _ ≫
    ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj rationalCoefficient).map _=_
  rw [←Functor.map_comp,TopCat.toSmallSingularSubcomplex_ι]
  rfl

theorem actualMV_right_to_ambient :
    (biprod.inr : chainComplexQ V ⟶ chainComplexQ U ⊞ chainComplexQ V) ≫
      (actualMVShortComplex U V).g ≫ actualSmallInclusionChain U V=
      chainMap (ContinuousMap.subtypeVal V) := by
  change biprod.inr ≫ biprod.desc _ _ ≫ actualSmallInclusionChain U V=_
  rw [←Category.assoc,biprod.inr_desc]
  change ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj rationalCoefficient).map _ ≫
    ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj rationalCoefficient).map _=_
  rw [←Functor.map_comp,TopCat.toSmallSingularSubcomplex_ι]
  rfl

theorem actualMVPairChain_ambient
    (a : rationalCoefficient.{0} ⟶ (chainComplexQ U).X 2)
    (b : rationalCoefficient.{0} ⟶ (chainComplexQ V).X 2) :
    actualMVPairChain U V a b ≫ ((actualMVShortComplex U V).g).f 2 ≫
      (actualSmallInclusionChain U V).f 2=
      a ≫ (chainMap (ContinuousMap.subtypeVal U)).f 2+
      b ≫ (chainMap (ContinuousMap.subtypeVal V)).f 2 := by
  rw [actualMVPairChain,Preadditive.add_comp]
  simp only [Category.assoc,←HomologicalComplex.comp_f,
    actualMV_left_to_ambient,actualMV_right_to_ambient]

theorem actualMVSmallCycle_ambient
    (a : rationalCoefficient.{0} ⟶ (chainComplexQ U).X 2)
    (b : rationalCoefficient.{0} ⟶ (chainComplexQ V).X 2)
    (c : rationalCoefficient.{0} ⟶ (chainComplexQ ↥(U∩V)).cycles 1)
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

#print axioms actualMVSmallCycle_boundary
#print axioms actualMVSmallCycle_ambient
end KnotHolonomy.ContractRevision20261109.SC30NativeSignedSmallCycle
