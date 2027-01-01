import K036ExplicitApplication
import OutgoingWindow
import CapCoefficients
import IncomingCentre
import K036IncomingRetainedTensor
import OutgoingCentre
import IncomingReadPair
import OutgoingReadPair
import K036IncomingHom
import K036OutgoingHom
import K036CylinderIncoming
import K036CylinderOutgoing
import AddedFlat
import TargetBackBound
import IncomingCapGap
import OutgoingCapGap
import CapClosedOutside
import IncomingEndGap
import OutgoingEndGap
import PhysicalMixed
import RetainedClosedGap
import IncomingClosedGap
import OutgoingClosedGap
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 12288
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 420000
set_option linter.unusedSectionVars false
namespace Knot036.Neck
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.P043OriginalWeight
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeData
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure
open ActualReferencePairClosure ActualReferencePairFredholm
open P036OriginalTargetDensity P043OriginalProductCores
attribute [local instance] originalA07Add originalA07Module

open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open P037SameWitness P043NativeChannelCores P053N12OriginalCoreDefect
open Excision Excision.Piece
attribute [local instance] originalSourceAdd originalSourceModule originalTargetAdd originalTargetModule
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (D26 : GG26Data x d S hS hAb anchor)
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True))
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
  (hD : actualGraphRealizes S 0 D0)

local notation "rate" => effectiveRate (reducible:=fun _ => True) (delta:=S.delta)
local notation "μ₀" => (fun side : Bool => -rate side)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "Cap" => P043N01ActualChannels.caps (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (reducible:=fun _ => True) (mu:=μ₀)
local notation "C" => P043N01ActualChannels.compact (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w)
  (hphi:=hphi) (mu:=μ₀) (pos:=pos) (hReduction:=hR)
local notation "D" => P043N01ActualChannels.cylinders (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (hphi:=hphi) (mu:=μ₀)
local notation "capBL" => P053N12OriginalActualDifferentials.capLaws
  x d n S hS hAb anchor hn w D26 (reducible := fun _ => True) μ₀
local notation "closedBL" => P053N12OriginalActualDifferentials.closedLaws
  x d n S hS hAb pos anchor hn w hR hphi μ₀
local notation "cylBL" => P053N12OriginalActualDifferentials.cylinderLaws
  x d n S hS hAb anchor hn w D26 hphi μ₀

open P043OriginalProductOrders
attribute [local instance] zeroGroup minusGroup
local notation "T" => surgery x d n S hS hAb pos anchor hn w hR tau D26 hphi μ₀ R1 R0 Ra R2 D0 hD


theorem single_estimate : (T).SingleEstimate := by
  have eF := k036_call (retained_closed_gap x d n S hS hAb pos anchor hn w hR hphi) [R1, R0, Ra, R2, D0, hD]
  have eHi := k036_call (incoming_end_gap x d n S hS hAb pos anchor hn w hR tau D26 hphi) [R1, R0, Ra, R2, D0, hD]
  have eHo := k036_call (outgoing_end_gap x d n S hS hAb pos anchor hn w D26 hphi) [R1, R0, Ra, R2, D0, hD]
  have eGi := k036_call (incoming_closed_gap x d n hn S hS hAb) [pos, anchor, w, hR, D26, hphi]
  have eGo := k036_call (outgoing_closed_gap x d n hn S hS hAb) [pos, anchor, w, hR, D26, hphi]
  have eKi := k036_call (incoming_cap_gap x d n hn S hS hAb) [anchor, w, D26, hphi]
  have eKo := k036_call (outgoing_cap_gap x d n hn S hS hAb) [anchor, w, D26, hphi]
  k036_bind (physical_seven_gaps x d n S hS hAb pos anchor hn w hR tau D26 hphi) from_slots
    [R1, R0, Ra, R2, D0, hD,
      eF, eHi, eHo, eGi, eGo, eKi, eKo]

#print axioms single_estimate
end Knot036.Neck
end
