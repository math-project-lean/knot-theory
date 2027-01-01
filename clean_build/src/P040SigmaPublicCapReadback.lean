import P040SigmaRelativeToSmall
import P040SigmaHomologyCapReadback
import P040SigmaCapClosed
import P040PublicCapReadback

/-! The public support cap on the point restriction of the original
relative cycle equals the literal AW cap, in the actual output quotient. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 16000
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaGlue
open DG01 DG01.RationalCap PD03Reentry1024 P040DG06Glue

variable (Y : TopCat.{0}) (A B : Set Y)
variable (a : (relQ (TopPair.ofSubset (X:=Y) A)).X 2 ⟶ coeff)
variable (ha : (relQ (TopPair.ofSubset (X:=Y) A)).d 3 2 ≫ a = 0)
variable (oA : IsOpen A) (oB : IsOpen B)
variable (z : ((qSubsetPair A).chainComplex coeff).cycles 4)
variable (c : (awQChains Y).X 4)
variable (read : (pairπ (TopPair.ofSubset (X:=Y) A) 4).hom c =
  (((qSubsetPair A).chainComplex coeff).iCycles 4).hom z)

abbrev relativeCapChain :=
  (rationalAWChains Y 2 2 (pairπ (TopPair.ofSubset (X:=Y) A) 2 ≫ a)).hom c

include ha z read in
theorem relativeCapChain_closed :
    ((awQChains Y).d 2 1).hom (relativeCapChain Y A a c) = 0 :=
  P040SigmaModel.relativeThomCap_closed (TopPair.ofSubset (X:=Y) A) a ha z c read

def smallRepresentativeCycle : ((unionSmallPair Y A B).chainComplex coeff).cycles 4 :=
  ((unionSmallPair Y A B).chainComplex coeff).moduleCatCyclesMk
    ((degreeπ (unionSmallPair Y A B) 4).hom c) 3 (by simp)
    (smallRelativeRepresentative_closed Y A B z c read)

theorem smallRepresentative_class :
    (HomologicalComplex.homologyMap (relativeToSmallChain Y A B) 4).hom
      ((((qSubsetPair A).chainComplex coeff).homologyπ 4).hom z) =
    (((unionSmallPair Y A B).chainComplex coeff).homologyπ 4).hom
      (smallRepresentativeCycle Y A B z c read) := by
  apply homologyMap_cycle_readback
  rw [smallRepresentativeCycle,HomologicalComplex.iCycles_moduleCatCyclesMk,←read]
  exact ConcreteCategory.congr_hom
    (congrArg (fun f => f.f 4) (relativeToSmall_readback Y A B)) c

def relativeCapCycle : (awQChains Y).cycles 2 :=
  (awQChains Y).moduleCatCyclesMk (relativeCapChain Y A a c) 1 (by simp)
    (relativeCapChain_closed Y A a ha z c read)

theorem originalRelativeCap_public_readback :
    (publicHomologyCap Y A B SC20.actual PD01Data.actual PD02Data.actual 2 a ha oA oB 2).hom
      ((HomologicalComplex.homologyMap
        (SSetPair.chainComplexMap (relativeToFullPair Y A B) coeff) 4).hom
        ((((qSubsetPair A).chainComplex coeff).homologyπ 4).hom z)) =
    (HomologicalComplex.homologyMap (forgetChain (TopPair.ofSubset (X:=Y) B)) 2).hom
      (((awQChains Y).homologyπ 2).hom (relativeCapCycle Y A a ha z c read)) := by
  have h := ConcreteCategory.congr_hom (relativeToSmallCap_public Y A B a ha oA oB)
    ((((qSubsetPair A).chainComplex coeff).homologyπ 4).hom z)
  change _ = (smallHomologyCap Y A B SC20.actual PD01Data.actual PD02Data.actual 2 a ha 2).hom
    ((HomologicalComplex.homologyMap (relativeToSmallChain Y A B) 4).hom
      ((((qSubsetPair A).chainComplex coeff).homologyπ 4).hom z)) at h
  apply h.trans
  rw [smallRepresentative_class Y A B z c read,P040SigmaModel.smallHomologyCap22_readback]
  symm
  apply homologyMap_cycle_readback (C := awQChains Y) (D := relQ (TopPair.ofSubset (X:=Y) B))
  rw [relativeCapCycle,HomologicalComplex.iCycles_moduleCatCyclesMk,
    HomologicalComplex.iCycles_moduleCatCyclesMk,smallRepresentativeCycle,
    HomologicalComplex.iCycles_moduleCatCyclesMk]
  have hc := ConcreteCategory.congr_hom
    (unionCap_readback Y A B SC20.actual PD01Data.actual PD02Data.actual 2 2 a) c
  change (unionCap Y A B SC20.actual PD01Data.actual PD02Data.actual 2 2 a).hom
    ((degreeπ (unionSmallPair Y A B) 4).hom c) = (outputCap Y A B SC20.actual PD01Data.actual 2 2 a).hom c at hc
  rw [hc]
  rfl

#print axioms originalRelativeCap_public_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaGlue
