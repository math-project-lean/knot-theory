import Incoming773NativeFibre
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001 SourceNativeComplexCover
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam



open SourceActualTwoCapComplement SourceActualIncomingNativeCapGauge001

def incoming773RegularLift (z : IncomingNativeFilledSeam x d n) (hz : z.val.2≠0) : incomingComplementOpen :=
  ⟨incoming773LiftPoint x d n z,by
    intro bad
    have zero : incomingNormalCoordinate (incoming773LiftPoint x d n z).val=0 :=
      (incomingNormalCoordinate_zero_iff _).mpr bad
    rw [incoming773LiftPoint_normal] at zero
    change Complex.orthonormalBasisOneI.repr.symm z.val.2=0 at zero
    apply hz
    apply Complex.orthonormalBasisOneI.repr.symm.injective
    simpa only [map_zero] using zero⟩

theorem incoming773RegularLift_projection (z : IncomingNativeFilledSeam x d n) (hz : z.val.2≠0) :
    (actualIncomingNativeCapProjection n (incoming773RegularLift x d n z hz)).val=
      incomingAttachmentCapPoint x d z.val.1 := incoming773LiftPoint_projection x d n z
#print axioms incoming773RegularLift_projection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
