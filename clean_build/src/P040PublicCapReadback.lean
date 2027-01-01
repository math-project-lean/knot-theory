import P040RelativeToSmallSupport
import P040DG06HomologyCapReadback

/-! The public support cap on the point restriction of the original
relative cycle equals the literal AW cap, in the actual output quotient. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 16000
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06Glue
open DG01 DG01.RationalCap PD03Reentry1024

theorem homologyMap_cycle_readback
    {C D : ChainComplex (ModuleCat.{0} ℚ) ℕ} (f : C ⟶ D) (k : ℕ)
    (z : C.cycles k) (w : D.cycles k)
    (h : (f.f k).hom ((C.iCycles k).hom z) = (D.iCycles k).hom w) :
    (HomologicalComplex.homologyMap f k).hom ((C.homologyπ k).hom z) =
      (D.homologyπ k).hom w := by
  have he : (HomologicalComplex.cyclesMap f k).hom z = w := by
    apply D.moduleCat_iCycles_injective k
    exact (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i f k) z).trans h
  have hn := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality f k) z
  change (HomologicalComplex.homologyMap f k).hom ((C.homologyπ k).hom z) =
    (D.homologyπ k).hom ((HomologicalComplex.cyclesMap f k).hom z) at hn
  rw [he] at hn
  exact hn

variable (Y : TopCat.{0}) (A B : Set Y)
variable (a : (relQ (TopPair.ofSubset (X:=Y) A)).X 4 ⟶ coeff)
variable (ha : (relQ (TopPair.ofSubset (X:=Y) A)).d 5 4 ≫ a = 0)
variable (oA : IsOpen A) (oB : IsOpen B)
variable (z : ((qSubsetPair A).chainComplex coeff).cycles 8)
variable (c : (awQChains Y).X 8)
variable (read : (pairπ (TopPair.ofSubset (X:=Y) A) 8).hom c =
  (((qSubsetPair A).chainComplex coeff).iCycles 8).hom z)

abbrev relativeCapChain :=
  (rationalAWChains Y 4 4 (pairπ (TopPair.ofSubset (X:=Y) A) 4 ≫ a)).hom c

include ha z read in
theorem relativeCapChain_closed :
    ((awQChains Y).d 4 3).hom (relativeCapChain Y A a c) = 0 :=
  P040DG06.relativeThomCap_closed (TopPair.ofSubset (X:=Y) A) a ha z c read

def smallRepresentativeCycle : ((unionSmallPair Y A B).chainComplex coeff).cycles 8 :=
  ((unionSmallPair Y A B).chainComplex coeff).moduleCatCyclesMk
    ((degreeπ (unionSmallPair Y A B) 8).hom c) 7 (by simp)
    (smallRelativeRepresentative_closed Y A B z c read)

theorem smallRepresentative_class :
    (HomologicalComplex.homologyMap (relativeToSmallChain Y A B) 8).hom
      ((((qSubsetPair A).chainComplex coeff).homologyπ 8).hom z) =
    (((unionSmallPair Y A B).chainComplex coeff).homologyπ 8).hom
      (smallRepresentativeCycle Y A B z c read) := by
  apply homologyMap_cycle_readback
  rw [smallRepresentativeCycle,HomologicalComplex.iCycles_moduleCatCyclesMk,←read]
  exact ConcreteCategory.congr_hom
    (congrArg (fun f => f.f 8) (relativeToSmall_readback Y A B)) c

def relativeCapCycle : (awQChains Y).cycles 4 :=
  (awQChains Y).moduleCatCyclesMk (relativeCapChain Y A a c) 3 (by simp)
    (relativeCapChain_closed Y A a ha z c read)

theorem originalRelativeCap_public_readback :
    (publicHomologyCap Y A B SC20.actual PD01Data.actual PD02Data.actual 4 a ha oA oB 4).hom
      ((HomologicalComplex.homologyMap
        (SSetPair.chainComplexMap (relativeToFullPair Y A B) coeff) 8).hom
        ((((qSubsetPair A).chainComplex coeff).homologyπ 8).hom z)) =
    (HomologicalComplex.homologyMap (forgetChain (TopPair.ofSubset (X:=Y) B)) 4).hom
      (((awQChains Y).homologyπ 4).hom (relativeCapCycle Y A a ha z c read)) := by
  have h := ConcreteCategory.congr_hom (relativeToSmallCap_public Y A B a ha oA oB)
    ((((qSubsetPair A).chainComplex coeff).homologyπ 8).hom z)
  change _ = (smallHomologyCap Y A B SC20.actual PD01Data.actual PD02Data.actual 4 a ha 4).hom
    ((HomologicalComplex.homologyMap (relativeToSmallChain Y A B) 8).hom
      ((((qSubsetPair A).chainComplex coeff).homologyπ 8).hom z)) at h
  apply h.trans
  rw [smallRepresentative_class Y A B z c read,P040DG06.smallHomologyCap44_readback]
  symm
  apply homologyMap_cycle_readback (C := awQChains Y) (D := relQ (TopPair.ofSubset (X:=Y) B))
  rw [relativeCapCycle,HomologicalComplex.iCycles_moduleCatCyclesMk,
    HomologicalComplex.iCycles_moduleCatCyclesMk,smallRepresentativeCycle,
    HomologicalComplex.iCycles_moduleCatCyclesMk]
  have hc := ConcreteCategory.congr_hom
    (unionCap_readback Y A B SC20.actual PD01Data.actual PD02Data.actual 4 4 a) c
  change (unionCap Y A B SC20.actual PD01Data.actual PD02Data.actual 4 4 a).hom
    ((degreeπ (unionSmallPair Y A B) 8).hom c) = (outputCap Y A B SC20.actual PD01Data.actual 4 4 a).hom c at hc
  rw [hc]
  rfl

#print axioms originalRelativeCap_public_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06Glue
