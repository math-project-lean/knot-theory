import ReverseCore
import PhysicalSlots
import CapVanishing
import CylinderReturnSD
import OriginalSamples
import ClosedCapSquare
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
local notation "bₛ" => SelectedOutput.fromClosed x d n S hS hAb anchor hn w pos hR
local notation "bᵢ" => SelectedOutput.leftTarget x d n S hS hAb anchor hn w pos hR
local notation "bₒ" => SelectedOutput.rightTarget x d n S hS hAb anchor hn w pos hR


local notation "V" => P043RotationWholeTarget.R_F x d n S hS hAb pos anchor hn w hR tau D26 hphi μ₀ R0 Ra R2
local notation "X" => (C).TargetCore
local notation "Y" => (fun i => (Cap i).TargetCore)
local notation "U" => P043RotationCompactOriginalTarget.core x d n S hS hAb anchor hn w pos hR R0 Ra R2
local notation "G" => P043RotationCompactCapsTarget.core x d n S hS hAb anchor hn w pos hR D26
    (rate false) (-rate false) (rate true) (-rate true)
open P043RotationPhysicalCutoff

def firstBack (b : X) : fm :=
  ⟨(bₛ) b R0 Ra R2,fun i => Bool.rec (motive := Y)
    ((bᵢ) b D26 (rate false)) ((bₒ) b D26 (rate true)) i⟩
local notation "U₀" => firstBack x d n S hS hAb pos anchor hn w hR D26 hphi R0 Ra R2

theorem closed_core_diagonal (b : X) :
    ((V) ((U₀) b)).1 = b := by
  let p := (bₛ) b R0 Ra R2
  let l := (bᵢ) b D26 (rate false)
  let r := (bₒ) b D26 (rate true)
  have h₁ := SelectedOutput.original_square x d n S hS hAb anchor hn w pos hR R0 Ra R2 b
  have h₂ := SelectedOutput.caps_square x d n S hS hAb anchor hn w pos hR D26 (rate false) (rate true) b
  refine SelectedOutput.sum_of_squares x d n S hS hAb anchor hn w pos hR b ((V) ((U₀) b)).1
    ((U) p.1 p.2) ((G) l r) _ _ (compact_circle x d n S hn anchor w.B) ?_ ?_ ?_
  · intro i z hz v
    exact ⟨rfl,rfl⟩
  · k036_done h₁
  · k036_done h₂

#print axioms firstBack
#print axioms closed_core_diagonal
end Knot036.Neck
end
