import P040OriginalProductCycle

/-! Exact maps from the original relative pair into the two-member small
quotient and then its public full-union relative homology. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 16000
open Set CategoryTheory TopCat
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06Glue
open DG01 DG01.RationalCap PD03Reentry1024
variable (Y : TopCat.{0}) (A B : Set Y)

def relativeToSmallPair : qSubsetPair A ⟶ unionSmallPair Y A B :=
  SSetPair.homMk (leftDenominator Y A B) (𝟙 _) (by
    change leftDenominator Y A B ≫ (unionSmallDenominator Y A B).ι = (qSubsetPair A).hom ≫ 𝟙 _
    rw [Category.comp_id]
    exact toSmallSingularSubcomplex_ι (X:=Y) _ _)

def relativeToSmallChain := SSetPair.chainComplexMap (relativeToSmallPair Y A B) coeff

theorem relativeToSmall_readback :
    (qSubsetPair A).chainComplexπ coeff ≫ relativeToSmallChain Y A B =
      (unionSmallPair Y A B).chainComplexπ coeff := by
  have h := SSetPair.chainComplexπ_naturality coeff (relativeToSmallPair Y A B)
  change SSet.chainComplexMap (𝟙 (TopCat.toSSet.obj Y)) coeff ≫
    (unionSmallPair Y A B).chainComplexπ coeff =
    (qSubsetPair A).chainComplexπ coeff ≫ relativeToSmallChain Y A B at h
  rw [show SSet.chainComplexMap (𝟙 (TopCat.toSSet.obj Y)) coeff = 𝟙 _ from
    ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj coeff).map_id _,Category.id_comp] at h
  exact h.symm

def relativeToFullPair : qSubsetPair A ⟶ fullUnionPair Y A B :=
  TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 Y) (show A ⊆ A ∪ B from subset_union_left))

theorem relativeToSmall_full :
    relativeToSmallPair Y A B ≫ publicUnionComparison Y A B = relativeToFullPair Y A B := by
  have hr : (relativeToSmallPair Y A B ≫ publicUnionComparison Y A B).right =
      (relativeToFullPair Y A B).right := by
    change (𝟙 _) ≫ (publicUnionComparison Y A B).right = TopCat.toSSet.map (𝟙 Y)
    rw [publicUnionComparison_right,Category.id_comp]
    change (𝟙 (TopCat.toSSet.obj Y)) = TopCat.toSSet.map (𝟙 Y)
    exact (TopCat.toSSet.map_id Y).symm
  have hl : (relativeToSmallPair Y A B ≫ publicUnionComparison Y A B).left =
      (relativeToFullPair Y A B).left := by
    apply (cancel_mono (fullUnionPair Y A B).hom).mp
    exact (relativeToSmallPair Y A B ≫ publicUnionComparison Y A B).w.trans
      ((congrArg (fun f => (qSubsetPair A).hom ≫ f) hr).trans (relativeToFullPair Y A B).w.symm)
  ext j s <;> first
    | exact ConcreteCategory.congr_hom (NatTrans.congr_app hl j) s
    | exact ConcreteCategory.congr_hom (NatTrans.congr_app hr j) s

theorem relativeToSmall_full_homology (k : ℕ) :
    HomologicalComplex.homologyMap (relativeToSmallChain Y A B) k ≫
      HomologicalComplex.homologyMap (SSetPair.chainComplexMap (publicUnionComparison Y A B) coeff) k =
      HomologicalComplex.homologyMap (SSetPair.chainComplexMap (relativeToFullPair Y A B) coeff) k := by
  let F := (SSetPair.chainComplexFunctor (ModuleCat.{0} ℚ)).obj coeff ⋙
    HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) k
  exact (F.map_comp _ _).symm.trans (congrArg F.map (relativeToSmall_full Y A B))

theorem relativeToSmallCap_public
    (a : (relQ (TopPair.ofSubset (X:=Y) A)).X 4 ⟶ coeff)
    (ha : (relQ (TopPair.ofSubset (X:=Y) A)).d 5 4 ≫ a = 0)
    (oA : IsOpen A) (oB : IsOpen B) :
    HomologicalComplex.homologyMap (SSetPair.chainComplexMap (relativeToFullPair Y A B) coeff) 8 ≫
      publicHomologyCap Y A B SC20.actual PD01Data.actual PD02Data.actual 4 a ha oA oB 4 =
    HomologicalComplex.homologyMap (relativeToSmallChain Y A B) 8 ≫
      smallHomologyCap Y A B SC20.actual PD01Data.actual PD02Data.actual 4 a ha 4 := by
  rw [←relativeToSmall_full_homology Y A B 8,Category.assoc]
  exact congrArg (fun f => HomologicalComplex.homologyMap (relativeToSmallChain Y A B) 8 ≫ f)
    (publicHomologyCap_comparison Y A B SC20.actual PD01Data.actual PD02Data.actual 4 a ha oA oB 4)

theorem smallRelativeRepresentative_closed
    (z : ((qSubsetPair A).chainComplex coeff).cycles 8)
    (c : (awQChains Y).X 8)
    (read : (pairπ (TopPair.ofSubset (X:=Y) A) 8).hom c =
      (((qSubsetPair A).chainComplex coeff).iCycles 8).hom z) :
    (((unionSmallPair Y A B).chainComplex coeff).d 8 7).hom
      ((degreeπ (unionSmallPair Y A B) 8).hom c) = 0 := by
  have h := ConcreteCategory.congr_hom
    (congrArg (fun f => f.f 8) (relativeToSmall_readback Y A B)) c
  change ((relativeToSmallChain Y A B).f 8).hom
    ((pairπ (TopPair.ofSubset (X:=Y) A) 8).hom c) =
    (degreeπ (unionSmallPair Y A B) 8).hom c at h
  rw [←h,read]
  have hc := ConcreteCategory.congr_hom ((relativeToSmallChain Y A B).comm 8 7)
    ((((qSubsetPair A).chainComplex coeff).iCycles 8).hom z)
  apply hc.trans
  change ((relativeToSmallChain Y A B).f 7).hom
    ((((qSubsetPair A).chainComplex coeff).d 8 7).hom
      ((((qSubsetPair A).chainComplex coeff).iCycles 8).hom z)) = 0
  have hz : (((qSubsetPair A).chainComplex coeff).d 8 7).hom
      ((((qSubsetPair A).chainComplex coeff).iCycles 8).hom z) = 0 :=
    ConcreteCategory.congr_hom (((qSubsetPair A).chainComplex coeff).iCycles_d 8 7) z
  rw [hz,map_zero]

#print axioms relativeToSmallCap_public
#print axioms smallRelativeRepresentative_closed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06Glue
