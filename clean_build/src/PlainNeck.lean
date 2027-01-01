import K036ExplicitApplication
import PostedInputs
import ReferenceCount
import OutgoingWindow
import CapCoefficients
import IncomingCentre
import Unweight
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
import PhysicalReverse
import SingleEstimate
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
local notation "Caps" => (fun s : Bool => NativeGraph.piece (Cap s) (capBL s))
local notation "Cyl" => (fun s : Bool => NativeGraph.piece (D s) (cylBL s))

open P043OriginalProductOrders
attribute [local instance] zeroGroup minusGroup


open Function

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapCompact001
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion
local notation "closed" => NativeGraph.graphPiece (C) (NativeGraph.plain (C) (closedBL))
local notation "ic" => (((Caps) false).D.index + ((Caps) true).D.index)
local notation "bulk" => Numbers.localNumber x d n hn S hS hAb pos anchor w hR

include tau R1 R0 Ra R2 hD in
/-- Actual cut and paste at order zero. Only the compact, unweighted
operator needs a new analytic Fredholm and compact inclusion proof. -/
theorem plain_neck
    (ha : (actualReferencePairOutput S D0).IsFredholm)
    (hb : (closed).D.IsFredholm) (hk : IsCompactOperator (closed).J) :
    (∀ i, Bijective ((Cyl) i).D ∧ ((Cyl) i).D.index = 0) ∧
    (∀ i, ((Caps) i).D.IsFredholm) ∧
    (closed).D.index = (actualReferencePairOutput S D0).index + (ic) := by
  let hc := actualTwoCapAttachment_compactSpace x d S.completion
  have hb' := k036_call (NativeGraph.unweight (C)) [closedBL, hc, hb, hk]
  have h := k036_call (single_estimate x d n S hS hAb pos anchor hn w hR tau D26 hphi)
    [R1, R0, Ra, R2, D0, hD]
  have he := k036_call (actual_three_columns x d n S hS hAb pos anchor hn w hR tau D26 hphi)
    [R1, R0, Ra, R2, D0, hD, ha, hb'.1, hb'.2.1, h]
  exact ⟨he.1,he.2.1,hb'.2.2.symm.trans he.2.2⟩

#print axioms plain_neck
end Knot036.Neck
end
