import PD081057OriginalCapChainBridge
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

theorem original_union_empty_pair (Y : TopCat.{0}) (A : Set Y) :
    fullUnionPair Y A ∅ = TopPair.toSSetPair.obj (subsetPair Y A) := by
  simp only [fullUnionPair,union_empty]

def originalUnionEmptyIso (Y : TopCat.{0}) (A : Set Y) (k : ℕ) :
    ((fullUnionPair Y A ∅).chainComplex coeff).homology k ≅ (relativeChains Y A).homology k :=
  eqToIso (congrArg (fun P : SSetPair.{0} => (P.chainComplex coeff).homology k) (original_union_empty_pair Y A))

/-- Actual PD06 empty-denominator quotient isomorphism, with its original Q-chain projection. -/
def originalAbsoluteOutputIso (Y : TopCat.{0}) (q : ℕ) :
    (relativeChains Y ∅).homology q ≅ (awQChains Y).homology q := by
  have I := (PD06.absoluteToUnivSupport Y q).symm
  change ((TopPair.toSSetPair.obj (TopPair.ofSubset (X:=Y) (Set.univ : Set Y)ᶜ)).chainComplex coeff).homology q ≅
    (awQChains Y).homology q at I
  simpa only [compl_univ] using I

/-- Same class-level cap, now using the genuine original empty-pair identifications
on input/output. It is not yet asserted equal to the older specialized capH24. -/
def actualAbsoluteClassCap (Y : TopCat.{0}) (A : Set Y) (hA : IsOpen A)
    (p q : ℕ) (z : (relativeCochains Y A).homology p) :
    (relativeChains Y A).homology (p+q) ⟶ (awQChains Y).homology q :=
  (originalUnionEmptyIso Y A (p+q)).inv ≫
    actualClassCap Y A ∅ hA isOpen_empty p q z ≫ (originalAbsoluteOutputIso Y q).hom
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
