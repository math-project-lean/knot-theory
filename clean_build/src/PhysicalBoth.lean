import K036ExplicitApplication
import PhysicalUpper
import FrameTransfer
import K036BackLift
import P043GlobalOriginalEnergySupport
import K036IncomingColumn
import K036IncomingSupport
import K036IncomingOriginalBound
import K036OutgoingOriginalEnergy
import K036OutgoingOriginalBound
import K036SourceInverse
/-! Actual six pieces in the low graph presentation. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 12288
set_option maxHeartbeats 3900000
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
  (mu : Bool → ℝ)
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

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "Cap" => P043N01ActualChannels.caps (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (reducible:=fun _ => True) (mu:=mu)
local notation "C" => P043N01ActualChannels.compact (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w)
  (hphi:=hphi) (mu:=mu) (pos:=pos) (hReduction:=hR)
local notation "D" => P043N01ActualChannels.cylinders (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (hphi:=hphi) (mu:=mu)
local notation "R" => k036_call (P043RotationWholeSource.R x d n S hS hAb pos anchor hn w hR tau D26 hphi) [mu, R1]
local notation "RF" => P043RotationWholeTarget.R_F x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R0 Ra R2
local notation "capBL" => P053N12OriginalActualDifferentials.capLaws
  x d n S hS hAb anchor hn w D26 (reducible := fun _ => True) mu
local notation "closedBL" => P053N12OriginalActualDifferentials.closedLaws
  x d n S hS hAb pos anchor hn w hR hphi mu
local notation "cylBL" => P053N12OriginalActualDifferentials.cylinderLaws
  x d n S hS hAb anchor hn w D26 hphi mu
local notation "A" => k036_call (Retained.piece x d n S hS hphi) [R0, R1, Ra, R2, D0, hD]
local notation "B" => k036_call (NativeGraph.piece C) [closedBL]
local notation "Caps" => (fun s : Bool => k036_call (NativeGraph.piece (Cap s)) [(capBL s)])
local notation "Cyl" => (fun s : Bool => k036_call (NativeGraph.piece (D s)) [(cylBL s)])
local notation "P" => assemble (A) (Caps)
local notation "Q" => assemble (B) (Cyl)
local notation "Err" => Ecore x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R1 R0 Ra R2

open P043OriginalProductOrders
attribute [local instance] zeroGroup minusGroup
local notation "T" => k036_call (surgery x d n S) [hS, hAb, pos, anchor, hn, w, hR, tau, D26, hphi, mu, R1, R0, Ra, R2, D0, hD]

local notation "RI" => k036_call (P043RotationWholeSource.Rinv x d n S hS hAb pos anchor hn w hR tau D26 hphi) [mu, R1]


theorem source_lower :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ a : MinusSourceCore S R1 Cap,
      ‖(P).J ((P).src a)‖ ≤ c * ‖(Q).J ((Q).src ((T).U a))‖ := by
  let h₁ := k036_call (minus_source x d n S hS hphi R1 R0 Ra R2 D0 hD Cap) [capBL]
  let h₂ := k036_call (plus_source C D) [closedBL, cylBL]
  have h := k036_call (P043GlobalActualSourceBounds.Rinv_bound_at x d n S hS hAb pos anchor hn w hR tau D26 hphi) [mu, R1, (0 : ℕ)]
  have hi := k036_call (P043RotationWholeSource.Rinv_R x d n S hS hAb pos anchor hn w hR tau D26 hphi) [mu, R1]
  k036_bind (@inverse_transfer (MinusSourceCore S R1 Cap) (PlusSourceCore C D)) from_slots
    [(fun a : MinusSourceCore S R1 Cap => (R) a),
     (fun b : PlusSourceCore C D => (RI) b),
     (fun a : MinusSourceCore S R1 Cap => ‖(P).J ((P).src a)‖),
     (fun b : PlusSourceCore C D => ‖(Q).J ((Q).src b)‖),
     (fun a : MinusSourceCore S R1 Cap => ‖sourceInsertionAt S hS R1 Cap 0 a‖),
     (fun b : PlusSourceCore C D => ‖plusSourceInsertion 0 C D b‖),h₁,h₂,h,hi]


theorem source_both :
    comparable (fun a => (P).J ((P).src a)) (fun a => (Q).J ((Q).src ((T).U a))) := by
  have h₁ := k036_call (source_upper x d n S) [hS, hAb, pos, anchor, hn, w, hR, tau, D26, hphi, mu, R1, R0, Ra, R2, D0, hD]
  have h₂ := k036_call (source_lower x d n S) [hS, hAb, pos, anchor, hn, w, hR, tau, D26, hphi, mu, R1, R0, Ra, R2, D0, hD]
  k036_bind (comparable_two (fun a : MinusSourceCore S R1 Cap => (P).J ((P).src a))
    (fun a : MinusSourceCore S R1 Cap => (Q).J ((Q).src ((T).U a)))) from_slots [h₁,h₂]

#print axioms source_lower
#print axioms source_both
end Knot036.Neck
end
