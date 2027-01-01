import DG041025Representatives
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG04Reentry1025
open DG01 DG01.RationalCap PD03Reentry1024

/-- Actual degree-r normal cap, with its literal original closed-support
source and target. The source is the FULL union pair, not the small quotient. -/
def normalCap (D : SC20Data) (C : PD01Data D) (S : PD02Data D C)
    (Y : TopCat.{0}) (K L : Set Y) (hK : IsClosed K) (hL : IsClosed L) (r : ℕ)
    (a : ((qSubsetPair Kᶜ).chainComplex coeff).X r ⟶ coeff)
    (ha : ((qSubsetPair Kᶜ).chainComplex coeff).d (r+1) r ≫ a=0) :
    ((fullUnionPair Y Kᶜ Lᶜ).chainComplex coeff).homology (r+r) ⟶
      ((qSubsetPair Lᶜ).chainComplex coeff).homology r :=
  publicHomologyCap Y Kᶜ Lᶜ D C S r a ha hK.isOpen_compl hL.isOpen_compl r

structure NormalPacket (D : SC20Data) (C : PD01Data D) (S : PD02Data D C)
    (Y : TopCat.{0}) (K L : Set Y) (hK : IsClosed K) (hL : IsClosed L) (r : ℕ) : Prop where
  support : fullUnionPair Y Kᶜ Lᶜ = qSubsetPair (K∩L)ᶜ
  representatives : BothRepresentatives D C S Y K L hK hL r r
  original_cap : ∀ (a : ((qSubsetPair Kᶜ).chainComplex coeff).X r ⟶ coeff)
    (ha : ((qSubsetPair Kᶜ).chainComplex coeff).d (r+1) r ≫ a=0),
    HomologicalComplex.homologyMap (SSetPair.chainComplexMap (publicUnionComparison Y Kᶜ Lᶜ) coeff) (r+r) ≫
      normalCap D C S Y K L hK hL r a ha = smallHomologyCap Y Kᶜ Lᶜ D C S r a ha r

theorem normal_packet (D : SC20Data) (C : PD01Data D) (S : PD02Data D C)
    (Q : PD03Data D C S) (Y : TopCat.{0}) (K L : Set Y)
    (hK : IsClosed K) (hL : IsClosed L) (r : ℕ) : NormalPacket D C S Y K L hK hL r where
  support := source_pair Y K L
  representatives := both_representatives D C S Q Y K L hK hL r r
  original_cap := (Q.pair Y Kᶜ Lᶜ hK.isOpen_compl hL.isOpen_compl).comparison r r

/-- Degree3 is an ACTUAL primitive for a degree4 cochain change. -/
theorem degree_three_change (Y : TopCat.{0}) (K : Set Y)
    (a : ((qSubsetPair Kᶜ).chainComplex coeff).X 4 ⟶ coeff)
    (ell : ((qSubsetPair Kᶜ).chainComplex coeff).X 3 ⟶ coeff) :
    CochainEquivalent ((qSubsetPair Kᶜ).chainComplex coeff) 4 a
      (a+((qSubsetPair Kᶜ).chainComplex coeff).d 4 3 ≫ ell) := ⟨ell,rfl⟩

/-- Degree1 is an ACTUAL primitive for a degree2 cochain change. -/
theorem degree_one_change (Y : TopCat.{0}) (K : Set Y)
    (a : ((qSubsetPair Kᶜ).chainComplex coeff).X 2 ⟶ coeff)
    (ell : ((qSubsetPair Kᶜ).chainComplex coeff).X 1 ⟶ coeff) :
    CochainEquivalent ((qSubsetPair Kᶜ).chainComplex coeff) 2 a
      (a+((qSubsetPair Kᶜ).chainComplex coeff).d 2 1 ≫ ell) := ⟨ell,rfl⟩
#print axioms normal_packet
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG04Reentry1025
