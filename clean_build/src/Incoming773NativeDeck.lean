import Incoming773NativePoint
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceUnknotNormalCoordinates
open SourceActualCapNativeCoverTransition SourceFiniteFourier
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001 SourceNativeComplexCover
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam

theorem incoming773_positive_root : (deckCircle n 1 : ℂ)=deckRoot n := by
  unfold deckCircle deckRoot
  simp only [Int.cast_one,mul_one]
  change Complex.exp (((2*Real.pi/(n:ℝ)):ℝ)*Complex.I)=_
  congr 1
  push_cast
  ring

theorem incoming773LiftPoint_positive_deck (z w : IncomingNativeFilledSeam x d n)
    (parameter : w.val.1=z.val.1)
    (rotation : w.val.2=nativeNormalRotation (deckRoot n) z.val.2) :
    incoming773LiftPoint x d n w=incomingMetricDeck n 1 (incoming773LiftPoint x d n z) := by
  apply Subtype.ext
  change incoming773LiftVector x d n w=
    incomingNormalRotation (deckCircle n 1) (incoming773LiftVector x d n z)
  rw [incomingNormalRotation,incoming773LiftVector_plane,incoming773LiftVector_normal]
  unfold incoming773LiftVector
  rw [parameter,rotation]
  congr 1
  have eq : normalComplexCLM (nativeNormalRotation (deckRoot n) z.val.2)=
      (deckRoot n)*normalComplexCLM z.val.2 := by
    simp [nativeNormalRotation,normalComplexCLM]
  rw [eq,incoming773_positive_root]
#print axioms incoming773LiftPoint_positive_deck
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
