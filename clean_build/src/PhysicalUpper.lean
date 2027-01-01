import K036ExplicitApplication
import P043OriginalProductOrders
import NeckBinding
import RetainedPairNorm
import NativePairNorm
import K036RetainedInverseIntegrals
import P043GlobalChannelEnergyFinalAssembly
import P043GlobalPhysicalReadbacksAssembly
import P043GlobalCapCylinderNativeBound
import P043GlobalIncomingEnergy
import P043GlobalOutgoingEnergy
import P043GlobalTargetReadbacksAssembly
import P043GlobalTargetReadbacksPrefix
import P043GlobalTargetReadbacksTail
import P043GlobalRetainedIndependentEnergyTail
import K036RetainedTargetBound
import P043GlobalRetainedEnergyAssembly
import P043GlobalDominatedEnergyIntegration
import P043OutgoingPhysicalMeasurePieces
import P043IncomingPhysicalMeasurePieces
import P043OutgoingPhysicalCapRestriction
import P043IncomingPhysicalCapRestriction
import P043GlobalCompactCapIndependentEnergyTail
import K036OutgoingInverseBound
import K036CapSourceBound
import K036CapTargetBound
import P043GlobalCompactCapEnergyAssembly
import P043GlobalOriginalForwardEnergyAssembly
import P043GlobalCapCylinderSourceBound
import P043GlobalProductBound
import K036SourceAllOrders
import FastScale
import K036TargetReadbacks
import K036TargetAllOrders
/-! Actual six pieces in the low graph presentation. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 12288
set_option maxHeartbeats 4800000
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
local notation "R" => P043RotationWholeSource.R x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R1
local notation "RF" => P043RotationWholeTarget.R_F x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R0 Ra R2
local notation "capBL" => P053N12OriginalActualDifferentials.capLaws
  x d n S hS hAb anchor hn w D26 (reducible := fun _ => True) mu
local notation "closedBL" => P053N12OriginalActualDifferentials.closedLaws
  x d n S hS hAb pos anchor hn w hR hphi mu
local notation "cylBL" => P053N12OriginalActualDifferentials.cylinderLaws
  x d n S hS hAb anchor hn w D26 hphi mu
local notation "A" => Retained.piece x d n S hS hphi R0 R1 Ra R2 D0 hD
local notation "B" => NativeGraph.piece C closedBL
local notation "Caps" => (fun s : Bool => NativeGraph.piece (Cap s) (capBL s))
local notation "Cyl" => (fun s : Bool => NativeGraph.piece (D s) (cylBL s))
local notation "P" => assemble (A) (Caps)
local notation "Q" => assemble (B) (Cyl)
local notation "Err" => Ecore x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R1 R0 Ra R2

open P043OriginalProductOrders
attribute [local instance] zeroGroup minusGroup
local notation "T" => surgery x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R1 R0 Ra R2 D0 hD

private theorem bound_transfer {ι : Type*} (f g u v : ι → ℝ)
    (h1 : ∀ z, f z = u z) (h2 : ∀ z, g z = v z)
    (h : ∃ c : ℝ, 0 ≤ c ∧ ∀ z, v z ≤ c * u z) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z, g z ≤ c * f z := by
  refine ⟨h.choose, h.choose_spec.1, fun z => ?_⟩
  exact (h2 z).trans_le ((h.choose_spec.2 z).trans_eq
    (congrArg (fun r => h.choose * r) (h1 z).symm))


theorem source_upper :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ a : MinusSourceCore S R1 Cap,
      ‖(Q).J ((Q).src ((T).U a))‖ ≤ c * ‖(P).J ((P).src a)‖ := by
  let h₁ := k036_call (minus_source x d n S hS hphi R1 R0 Ra R2 D0 hD Cap) [capBL]
  let h₂ := fun a : MinusSourceCore S R1 Cap =>
    k036_call (plus_source C D) [closedBL, cylBL, ((R) a)]
  have h := P043GlobalActualSourceBounds.R_bound_at
    x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R1 0
  k036_bind (@bound_transfer (MinusSourceCore S R1 Cap)) from_slots
    [(fun a : MinusSourceCore S R1 Cap => ‖(P).J ((P).src a)‖),
     (fun a : MinusSourceCore S R1 Cap => ‖(Q).J ((Q).src ((R) a))‖),
     (fun a : MinusSourceCore S R1 Cap => ‖sourceInsertionAt S hS R1 Cap 0 a‖),
     (fun a : MinusSourceCore S R1 Cap => ‖plusSourceInsertion 0 C D ((R) a)‖),
      h₁,h₂,h]


theorem target_upper :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ a : MinusTargetCore S hS R0 Ra Cap,
      ‖(Q).tgt ((T).V a)‖ ≤ c * ‖(P).tgt a‖ := by
  let h₁ := k036_call (minus_target x d n S hS hphi R1 R0 Ra R2 D0 hD Cap) [capBL]
  let h₂ := fun a : MinusTargetCore S hS R0 Ra Cap =>
    k036_call (plus_target C D) [closedBL, cylBL, ((RF) a)]
  have h := P043GlobalActualTargetBounds.R_F_bound_at
    x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R0 Ra R2 0
  k036_bind (@bound_transfer (MinusTargetCore S hS R0 Ra Cap)) from_slots
    [(fun a : MinusTargetCore S hS R0 Ra Cap => ‖(P).tgt a‖),
     (fun a : MinusTargetCore S hS R0 Ra Cap => ‖(Q).tgt ((RF) a)‖),
     (fun a : MinusTargetCore S hS R0 Ra Cap => ‖targetInsertionAt S hS Cap 0 R0 Ra R2 a‖),
     (fun a : MinusTargetCore S hS R0 Ra Cap => ‖plusTargetInsertion 0 C D ((RF) a)‖),
      h₁,h₂,h]

#print axioms source_upper
#print axioms target_upper
end Knot036.Neck
end
