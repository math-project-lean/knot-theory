import TE06OriginalShuffleFlipLinear

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW
open KnotHolonomy.Topology.SingularLoopClass

theorem originalShuffle_grade_cast (X Y : TopCat.{0}) (p q n : ℕ) (h : p+q=n)
    (z : awTarget X Y p q) :
    originalChainDegreeCast (actualProduct X Y) h
      ((actualShuffleChainMap X Y).f (p+q)
        (awTotalInclusion X Y (p+q) ⟨(p,q),rfl⟩ z)) =
    (actualShuffleChainMap X Y).f n (awTotalInclusion X Y n ⟨(p,q),h⟩ z) := by
  subst n
  rfl

def originalReversedTag {n : ℕ} (c : Bidegree n) : Bidegree n :=
  ⟨(c.1.2,c.1.1),(Nat.add_comm c.1.2 c.1.1).trans c.property⟩

theorem originalReversedTag_twice {n : ℕ} (c : Bidegree n) :
    originalReversedTag (originalReversedTag c) = c := by
  apply Subtype.ext
  cases c
  rfl

theorem originalReversedTag_injective {n : ℕ} :
    Function.Injective (@originalReversedTag n) := by
  intro a b h
  exact (originalReversedTag_twice a).symm.trans
    ((congrArg originalReversedTag h).trans (originalReversedTag_twice b))

theorem actualShuffle_flip_fixed_grade (X Y : TopCat.{0}) (n : ℕ)
    (c : Bidegree n) (z : awSummand X Y c) :
    (originalChainPush (originalFactorFlip X Y)).f n
      ((actualShuffleChainMap X Y).f n (awTotalInclusion X Y n c z)) =
    ((-1 : ℤ)^(c.1.1*c.1.2)) • (actualShuffleChainMap Y X).f n
      (awTotalInclusion Y X n (originalReversedTag c)
        (originalTensorFlip X Y c.1.1 c.1.2 z)) := by
  rcases c with ⟨⟨p,q⟩,h⟩
  change p+q=n at h
  subst n
  change (originalChainPush (originalFactorFlip X Y)).f (p+q)
    ((actualShuffleChainMap X Y).f (p+q) (awTotalInclusion X Y (p+q) ⟨(p,q),rfl⟩ z)) =
    ((-1 : ℤ)^(p*q)) • (actualShuffleChainMap Y X).f (p+q)
      (awTotalInclusion Y X (p+q) ⟨(q,p),Nat.add_comm q p⟩
        (originalTensorFlip X Y p q z))
  have hs := originalShuffle_grade_cast Y X q p (p+q) (Nat.add_comm q p)
    (originalTensorFlip X Y p q z)
  rw [← hs]
  exact actualShuffle_bidegree_flip_linear X Y p q z

#print axioms originalShuffle_grade_cast
#print axioms originalReversedTag_injective
#print axioms actualShuffle_flip_fixed_grade

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
