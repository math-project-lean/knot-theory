import ReverseCore
import K036IncomingDeep
import K036OutgoingDeep
import K036OriginalDiagonal
import K036OutgoingMixed
import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import PhysicalSlots
import LeftCapTarget
import CapVanishing
import RetainTargetInverse
import CylinderTargetInverse
import RightCapTarget
/-! Actual six pieces in the low graph presentation. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 12288
set_option maxHeartbeats 4000000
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

local notation "fm" => MinusTargetCore S hS R0 Ra Cap
local notation "fp" => PlusTargetCore C D
local notation "a₀" => Analytic.A07.targetCore S hS R0 Ra
local notation "bₛ" => SelectedOutput.fromClosed x d n S hS hAb anchor hn w pos hR
local notation "zᵢ" => Atlas.Incoming.fromCylinder x d n hn S hS hAb anchor D26 pos w R0 Ra R2 (rate false) hR tau
local notation "zₒ" => Atlas.Outgoing.fromCylinder x d n hn S hS hAb anchor D26 pos w R0 Ra R2 (rate true)
local notation "bᵢ" => SelectedOutput.leftTarget x d n S hS hAb anchor hn w pos hR
local notation "bₒ" => SelectedOutput.rightTarget x d n S hS hAb anchor hn w pos hR
local notation "cᵢ" => Back.Incoming.fromCylinder x d n hn S hS hAb anchor w.B D26 (rate false)
local notation "cₒ" => Back.Outgoing.fromCylinder x d n hn S hS hAb anchor w.B D26 (rate true)

def targetBackMain (a : fp) : a₀ :=
  (bₛ) a.1 R0 Ra R2 - (zᵢ) (a.2 false) - (zₒ) (a.2 true)

def targetBackLeft (a : fp) : (Cap false).TargetCore :=
  (bᵢ) a.1 D26 (rate false) + (cᵢ) (a.2 false)

def targetBackRight (a : fp) : (Cap true).TargetCore :=
  (bₒ) a.1 D26 (rate true) + (cₒ) (a.2 true)

def targetBack (a : fp) : fm :=
  ⟨targetBackMain x d n S hS hAb pos anchor hn w hR tau D26 hphi R0 Ra R2 a,
    fun side => Bool.rec (motive := fun i => (Cap i).TargetCore)
      (targetBackLeft x d n S hS hAb pos anchor hn w hR D26 hphi a)
      (targetBackRight x d n S hS hAb pos anchor hn w hR D26 hphi a) side⟩
local notation "W" => targetBack x d n S hS hAb pos anchor hn w hR tau D26 hphi R0 Ra R2

theorem targetBack_main (a : fp) :
    ((W) a).1 = (bₛ) a.1 R0 Ra R2 - (zᵢ) (a.2 false) - (zₒ) (a.2 true) := rfl
theorem targetBack_left (a : fp) :
    ((W) a).2 false = (bᵢ) a.1 D26 (rate false) + (cᵢ) (a.2 false) := rfl
theorem targetBack_right (a : fp) :
    ((W) a).2 true = (bₒ) a.1 D26 (rate true) + (cₒ) (a.2 true) := rfl

#print axioms targetBackMain
#print axioms targetBackLeft
#print axioms targetBackRight
#print axioms targetBack
#print axioms targetBack_main
#print axioms targetBack_left
#print axioms targetBack_right
end Knot036.Neck
end