import SC22DeckGeometry
import SC22DeckConjugation
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22Deck
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

theorem positiveRelativePullback_d (k : ℕ) (a : Erel x d n hn k) :
    dRel x d n hn k (positiveRelativePullback x d n hn k a) =
      positiveRelativePullback x d n hn (k+1) (dRel x d n hn k a) := by
  apply Subtype.ext
  change dFilled x d n hn k (positiveFilledPullback x d n hn k a.val) =
    positiveFilledPullback x d n hn (k+1) (dFilled x d n hn k a.val)
  exact congrArg (fun L : OmegaF x d n hn k →ₗ[ℂ] OmegaF x d n hn (k+1) => L a.val)
    (positiveFilledPullback_d x d n hn k)

theorem positiveFilledPullback_conjugate (k : ℕ) (a : OmegaF x d n hn k) :
    positiveFilledPullback x d n hn k (conjugateFilled x d n hn k a) =
      conjugateFilled x d n hn k (positiveFilledPullback x d n hn k a) := by
  apply Subtype.ext
  rfl

theorem positiveRelativePullback_conjugate (k : ℕ) (a : Erel x d n hn k) :
    positiveRelativePullback x d n hn k (conjugateRelative x d n hn k a) =
      conjugateRelative x d n hn k (positiveRelativePullback x d n hn k a) := by
  apply Subtype.ext
  exact positiveFilledPullback_conjugate x d n hn k a.val

#print axioms positiveRelativePullback_d
#print axioms positiveFilledPullback_conjugate
#print axioms positiveRelativePullback_conjugate
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22Deck
