import TE03PureShuffleChosenLabelReadback
import TE03PureShuffleChosenFaceRoundtripFI
import TE03PureShuffleChosenFaceRoundtripIF

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW

/-- Exact bijection: erase the chosen step and record its literal
factor face, with the verified insertion and both roundtrip identities. -/
def shuffleChosenFaceEquiv (n r : ℕ) :
    ShuffleChosenFaceSource n r ≃ ShuffleChosenFaceTarget n r where
  toFun := shuffleChosenFaceForward
  invFun := shuffleChosenFaceInverse
  left_inv := shuffleChosenFaceInverse_forward
  right_inv := shuffleChosenFaceForward_inverse

/-- The raw X boundary labels correspond to shorter original words
paired with the literal X factor's omitted-vertex index. -/
def shuffleXBoundaryFaceEquiv (p q : ℕ) :
    ShuffleXBoundaryLabel (shuffleXBoundaryGrade p q) ≃ ShuffleWord p q × Fin (p+2) :=
  (shuffleXRawChosenEquiv p q).trans
    ((shuffleChosenFaceEquiv (p+q) p).trans (shuffleChosenXTargetEquiv p q))

/-- Same literal correspondence for Y labels, reading the chosen Y
support as the actual complement before and after erasure. -/
def shuffleYBoundaryFaceEquiv (p q : ℕ) :
    ShuffleYBoundaryLabel (shuffleYBoundaryGrade p q) ≃ ShuffleWord p q × Fin (q+2) :=
  (shuffleYRawChosenEquiv p q).trans
    ((shuffleChosenFaceEquiv (p+q) q).trans (shuffleChosenYTargetEquiv p q))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
