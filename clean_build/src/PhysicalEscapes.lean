import K036ExplicitApplication
import PhysicalSlots
import CapVanishing
import NeckBinding
/-! Actual six pieces in the low graph presentation. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 12288
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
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
local notation "cylBL" => k036_call (P053N12OriginalActualDifferentials.cylinderLaws
  x d n S hS hAb anchor hn w D26 hphi) [μ₀]
local notation "B" => NativeGraph.piece C closedBL

open P043OriginalProductOrders
attribute [local instance] zeroGroup minusGroup
local notation "T" => k036_call (surgery x d n S hS hAb pos anchor hn w hR tau D26 hphi) [μ₀, R1, R0, Ra, R2, D0, hD]

local notation "RI" => k036_call (P043RotationWholeSource.Rinv x d n S hS hAb pos anchor hn w hR tau D26 hphi) [μ₀, R1]


open Atlas
local notation "iW" => k036_call (Atlas.Incoming.travels x d n hn S)
  [hS, hAb, anchor, w.B, D26, (rate false), (cylBL false)]
local notation "oW" => k036_call (Atlas.Outgoing.travels x d n hn S)
  [hS, hAb, anchor, w.B, D26, (rate true), (cylBL true)]


local notation "PS" => k036_call (sourceSlot x d n S hS hAb anchor hn w D26 hphi) [μ₀]
local notation "PT" => k036_call (targetSlot x d n S hS hAb anchor hn w D26 hphi) [μ₀]

theorem physical_escapes : ∀ i, (T).Escapes i := by
  have hp := k036_call (inverse_slots x d n S hS hAb pos anchor hn w hR tau D26 hphi) [μ₀, R1]
  have hq := k036_call (forward_slots x d n S hS hAb pos anchor hn w hR tau D26 hphi) [μ₀, R0, Ra, R2]
  have hr := k036_call (P043RotationWholeSource.R_Rinv x d n S hS hAb pos anchor hn w hR tau D26 hphi) [μ₀, R1]
  refine Bool.rec (motive := fun i => (T).Escapes i) ?_ ?_
  ·
    k036_bind (Surgery.escapes_of_tail_slots (T)) from_slots
      [(RI),hr,(PS),(PT),hp,hq,false,Real.exp (2*|rate false|),(iW),
       k036_call (Atlas.Incoming.source_vanish x d n hn S) [hS, hAb, anchor, w.B, D26, (rate false), (cylBL false)],
       k036_call (Atlas.Incoming.target_vanish x d n hn S) [hS, hAb, anchor, w.B, D26, (rate false), (cylBL false)]]
  ·
    k036_bind (Surgery.escapes_of_tail_slots (T)) from_slots
      [(RI),hr,(PS),(PT),hp,hq,true,Real.exp (2*|rate true|),(oW),
       k036_call (Atlas.Outgoing.source_vanish x d n hn S) [hS, hAb, anchor, w.B, D26, (rate true), (cylBL true)],
       k036_call (Atlas.Outgoing.target_vanish x d n hn S) [hS, hAb, anchor, w.B, D26, (rate true), (cylBL true)]]

#print axioms physical_escapes
end Knot036.Neck
end