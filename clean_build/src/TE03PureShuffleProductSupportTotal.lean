import TE03PureShuffleProductSupportBidegree
import TE03PureAWProductSupportTotalPush
import TE03PureShuffleTotalChain

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped DirectSum

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
open KnotHolonomy.Topology.SingularLoopClass

theorem shuffleBidegreeAtGrade_chainPush {X X' Y Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y')
    (n : ℕ) (b : Bidegree n) (z : awSummand X Y b) :
    (originalChainPush (actualProductMap f g)).f n (shuffleBidegreeAtGrade X Y n b z) =
      shuffleBidegreeAtGrade X' Y' n b (originalTensorPush f g b.1.1 b.1.2 z) := by
  rcases b with ⟨⟨p,q⟩,h⟩
  change p+q=n at h
  subst n
  change (originalChainPush (actualProductMap f g)).f (p+q)
      (shuffleBidegreeAtGrade X Y (p+q) ⟨(p,q),rfl⟩ z) =
    shuffleBidegreeAtGrade X' Y' (p+q) ⟨(p,q),rfl⟩ (originalTensorPush f g p q z)
  rw [shuffleBidegreeAtGrade_canonical, shuffleBidegreeAtGrade_canonical]
  exact congrArg (fun k : awTarget X Y p q ⟶ (chainComplexQ (actualProduct X' Y')).X (p+q) => k z)
    (actualShuffleBidegree_chainPush f g p q)

theorem shuffleTotalMap_chainPush_on_inclusion {X X' Y Y' : TopCat.{0}}
    (f : X ⟶ X') (g : Y ⟶ Y') (n : ℕ) (b : Bidegree n) (z : awSummand X Y b) :
    (originalChainPush (actualProductMap f g)).f n
      (shuffleTotalMap X Y n (awTotalInclusion X Y n b z)) =
    shuffleTotalMap X' Y' n (originalTotalTensorPush f g n (awTotalInclusion X Y n b z)) := by
  rw [shuffleTotalMap_lof X Y n b z, originalTotalTensorPush_inclusion f g n b z,
    shuffleTotalMap_lof]
  exact shuffleBidegreeAtGrade_chainPush f g n b z

/-- The genuine original signed shuffle is natural on all of the
actual same-graded tensor direct sum. -/
theorem shuffleTotalMap_chainPush {X X' Y Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y') (n : ℕ) :
    shuffleTotalMap X Y n ≫ (originalChainPush (actualProductMap f g)).f n =
      originalTotalTensorPush f g n ≫ shuffleTotalMap X' Y' n := by
  apply ModuleCat.hom_ext
  apply DirectSum.linearMap_ext ℚ
  intro b
  apply LinearMap.ext
  intro z
  exact shuffleTotalMap_chainPush_on_inclusion f g n b z

/-- Naturality of the checked bundled shuffle, literally its degree n
component on the unchanged ChainComplex objects. -/
theorem actualShuffleChainMap_chainPush {X X' Y Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y') (n : ℕ) :
    (actualShuffleChainMap X Y).f n ≫ (originalChainPush (actualProductMap f g)).f n =
      originalTotalTensorPush f g n ≫ (actualShuffleChainMap X' Y').f n := by
  rw [actualShuffleChainMap_f, actualShuffleChainMap_f]
  exact shuffleTotalMap_chainPush f g n

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
