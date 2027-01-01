import K036ExplicitApplication
import TailEntry
import SevenErrors
import CapSupport
import RetainedMassProduct
import CapMassProduct
import NeckBinding
/-! Actual six pieces in the low graph presentation. -/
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
local notation "A" => Retained.piece x d n S hS hphi R0 R1 Ra R2 D0 hD
local notation "B" => NativeGraph.piece C closedBL
local notation "Caps" => (fun s : Bool => NativeGraph.piece (Cap s) (capBL s))
local notation "Cyl" => (fun s : Bool => NativeGraph.piece (D s) (cylBL s))

open P043OriginalProductOrders
attribute [local instance] zeroGroup minusGroup
local notation "T" => surgery x d n S hS hAb pos anchor hn w hR tau D26 hphi μ₀ R1 R0 Ra R2 D0 hD



open Function

local notation "H₀" => P043OriginalIncomingPhysicalForward.targetLinear x d n S hS hAb pos anchor hR tau hn w D26 Ra R2 R0 (rate false) (-rate false)
local notation "H₁" => P043OriginalOutgoingPhysicalForward.targetLinear x d n S hS hAb pos anchor hn w D26 Ra R2 R0 (rate true) (-rate true)
local notation "K₀" => P043CoreCapCylinderPhysicalTarget.Incoming.toCylinder x d n hn S hS hAb anchor w.B D26 (rate false) (-rate false) (rate false) (-rate false)
local notation "K₁" => P043CoreCapCylinderPhysicalTarget.Outgoing.toCylinder x d n hn S hS hAb anchor w.B D26 (rate true) (-rate true) (rate true) (-rate true)
local notation "F₀" => P043RotationCompactOriginalTarget.linear x d n S hS hAb anchor hn w pos hR R0 Ra R2
local notation "G₀" => P043RotationCompactCapsTarget.linear x d n S hS hAb anchor hn w pos hR D26 (rate false) (-rate false) (rate true) (-rate true)

open Knot036.Atlas
local notation "F" => P043RotationCompactOriginal.linear x d n S hn anchor w hS hAb pos hR R1
local notation "G" => P043RotationCompactCaps.linear x d n S hS hAb anchor hn w pos hR D26
local notation "Hi" => P043OriginalIncomingPhysicalForward.sourceLinear x d n S hS hAb pos anchor hR tau hn w D26 R1 (rate false) (-rate false)
local notation "Ho" => P043OriginalOutgoingPhysicalForward.sourceLinear x d n S hS hAb pos anchor hn w D26 R1 (rate true) (-rate true)
local notation "Ki" => P043CoreCapCylinderPhysicalSource.Incoming.toCylinder x d n hn S hS hAb anchor w.B D26 (rate false) (-rate false) (rate false) (-rate false)
local notation "Ko" => P043CoreCapCylinderPhysicalSource.Outgoing.toCylinder x d n hn S hS hAb anchor w.B D26 (rate true) (-rate true) (rate true) (-rate true)
local notation "mA" => retainedMass x d n S hS anchor hn w R1
local notation "mi" => incomingMass x d n hn S hS hAb anchor w D26
local notation "mo" => outgoingMass x d n hn S hS hAb anchor w D26

private theorem retarget_left {q a b y : ℝ} (h : a = b) (g : q ≤ b * y) : q ≤ a*y := by
  cases h
  exact g


theorem physical_seven_gaps
    (eF : GapBound (A) (B) (runLinear (F)) (runLinear (F₀)) (mA))
    (eHi : GapBound (A) ((Cyl) false) (runLinear (Hi)) (runLinear (H₀)) (mA))
    (eHo : GapBound (A) ((Cyl) true) (runLinear (Ho)) (runLinear (H₁)) (mA))
    (eGi : GapBound ((Caps) false) (B)
      (fun a => runLinear (G) (a,0)) (fun a => runLinear (G₀) (a,0)) (mi))
    (eGo : GapBound ((Caps) true) (B)
      (fun a => runLinear (G) (0,a)) (fun a => runLinear (G₀) (0,a)) (mo))
    (eKi : GapBound ((Caps) false) ((Cyl) false) (runLinear (Ki)) (runLinear (K₀)) (mi))
    (eKo : GapBound ((Caps) true) ((Cyl) true) (runLinear (Ko)) (runLinear (K₁)) (mo)) :
    (T).SingleEstimate := by
  let u₁ := k036_call (P043RotationWholeSource.R_compact x d n S hS hAb pos anchor hn w hR tau D26 hphi) [μ₀, R1]
  let u₂ := k036_call (P043RotationWholeSource.R_incoming x d n S hS hAb pos anchor hn w hR tau D26 hphi) [μ₀, R1]
  let u₃ := k036_call (P043RotationWholeSource.R_outgoing x d n S hS hAb pos anchor hn w hR tau D26 hphi) [μ₀, R1]
  let v₁ := k036_call (P043RotationWholeTarget.R_F_compact x d n S hS hAb pos anchor hn w hR tau D26 hphi) [μ₀, R0, Ra, R2]
  let v₂ := k036_call (P043RotationWholeTarget.R_F_incoming x d n S hS hAb pos anchor hn w hR tau D26 hphi) [μ₀, R0, Ra, R2]
  let v₃ := k036_call (P043RotationWholeTarget.R_F_outgoing x d n S hS hAb pos anchor hn w hR tau D26 hphi) [μ₀, R0, Ra, R2]
  have hm := fun a : OriginalCore S 1 R1 =>
    retarget_left (k036_call (zero_source x d n S) [hS, R1, D0, a])
      (k036_call (retained_mass_product x d n S hS hAb pos anchor hn w hR hphi) [μ₀, R1, a])
  have hl := k036_call (incoming_mass_product x d n hn S) [hS, hAb, pos, anchor, w, hR, D26, hphi]
  have hr := k036_call (outgoing_mass_product x d n hn S) [hS, hAb, pos, anchor, w, hR, D26, hphi]
  k036_bind (Surgery.seven_gaps (T)) from_slots
    [(F),(G),(Hi),(Ho),(Ki),(Ko),(F₀),(G₀),(H₀),(H₁),(K₀),(K₁),
      u₁,u₂,u₃,v₁,v₂,v₃,(mA),(mi),(mo),hm,hl,hr,eF,eHi,eHo,eGi,eGo,eKi,eKo]

#print axioms physical_seven_gaps
end Knot036.Neck
end
