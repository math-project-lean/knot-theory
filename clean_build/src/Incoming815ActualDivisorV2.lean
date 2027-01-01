import Incoming808GivenOriginalSupplier
import Common813NativeWindow
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Topology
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

open SourceActualIncomingAttachmentSmooth001
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology

open GG25Canonical
set_option allowUnsafeReducibility true in
attribute [local reducible] axisPlane punctBox


open GG02
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
set_option maxHeartbeats 500000


open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open ASDGeometry ASDAdjoint
open SourceNativeDiskRadial SourceNativeProductAngleCover


open SourceActualCapNativeCoverTransition SourceFiniteFourier


theorem incoming815_lift_divisor_iff (z : IncomingNativeFilledSeam x d n) :
    incoming773LiftPoint x d n z∈incomingCapDivisor ↔ z.val.2=0 := by
  change ((incoming773LiftPoint x d n z).val 2=0 ∧ (incoming773LiftPoint x d n z).val 3=0) ↔ _
  rw [←incomingNormalCoordinate_zero_iff,incoming773LiftPoint_normal]
  change Complex.orthonormalBasisOneI.repr.symm z.val.2=0 ↔ _
  constructor
  · intro h
    exact Complex.orthonormalBasisOneI.repr.symm.injective (h.trans (map_zero _).symm)
  · intro h
    rw [h,map_zero]
#print axioms incoming815_lift_divisor_iff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
