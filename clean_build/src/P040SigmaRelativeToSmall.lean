import P040RelativeToSmallSupport
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 8000
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaGlue
open DG01 DG01.RationalCap PD03Reentry1024 P040DG06Glue
variable (Y : TopCat.{0}) (A B : Set Y)
theorem relativeToSmallCap_public
    (a : (relQ (TopPair.ofSubset (X:=Y) A)).X 2 ⟶ coeff)
    (ha : (relQ (TopPair.ofSubset (X:=Y) A)).d 3 2 ≫ a = 0)
    (oA : IsOpen A) (oB : IsOpen B) :
    HomologicalComplex.homologyMap (SSetPair.chainComplexMap (relativeToFullPair Y A B) coeff) 4 ≫
      publicHomologyCap Y A B SC20.actual PD01Data.actual PD02Data.actual 2 a ha oA oB 2 =
    HomologicalComplex.homologyMap (relativeToSmallChain Y A B) 4 ≫
      smallHomologyCap Y A B SC20.actual PD01Data.actual PD02Data.actual 2 a ha 2 := by
  rw [←relativeToSmall_full_homology Y A B 4,Category.assoc]
  exact congrArg (fun f => HomologicalComplex.homologyMap (relativeToSmallChain Y A B) 4 ≫ f)
    (publicHomologyCap_comparison Y A B SC20.actual PD01Data.actual PD02Data.actual 2 a ha oA oB 2)

theorem smallRelativeRepresentative_closed
    (z : ((qSubsetPair A).chainComplex coeff).cycles 4)
    (c : (awQChains Y).X 4)
    (read : (pairπ (TopPair.ofSubset (X:=Y) A) 4).hom c =
      (((qSubsetPair A).chainComplex coeff).iCycles 4).hom z) :
    (((unionSmallPair Y A B).chainComplex coeff).d 4 3).hom
      ((degreeπ (unionSmallPair Y A B) 4).hom c) = 0 := by
  have h := ConcreteCategory.congr_hom
    (congrArg (fun f => f.f 4) (relativeToSmall_readback Y A B)) c
  change ((relativeToSmallChain Y A B).f 4).hom
    ((pairπ (TopPair.ofSubset (X:=Y) A) 4).hom c) =
    (degreeπ (unionSmallPair Y A B) 4).hom c at h
  rw [←h,read]
  have hc := ConcreteCategory.congr_hom ((relativeToSmallChain Y A B).comm 4 3)
    ((((qSubsetPair A).chainComplex coeff).iCycles 4).hom z)
  apply hc.trans
  change ((relativeToSmallChain Y A B).f 3).hom
    ((((qSubsetPair A).chainComplex coeff).d 4 3).hom
      ((((qSubsetPair A).chainComplex coeff).iCycles 4).hom z)) = 0
  have hz : (((qSubsetPair A).chainComplex coeff).d 4 3).hom
      ((((qSubsetPair A).chainComplex coeff).iCycles 4).hom z) = 0 :=
    ConcreteCategory.congr_hom (((qSubsetPair A).chainComplex coeff).iCycles_d 4 3) z
  rw [hz,map_zero]

#print axioms relativeToSmallCap_public
#print axioms smallRelativeRepresentative_closed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaGlue
