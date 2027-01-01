import PhysicalBoth
import SelectedOutput
import SelectedFull
import SelectedDetection
import OutputRoundtrip
import CanonicalOutput
import SelectedKeys
import Observation
import ClosedWeights
import AllRanks
import PartialZero
import LocalDifferential
import RawCylinderMotion
import AlignedCharts
import CapSupport
import CylinderRanks
import RegularDetection
import CalibratedInverse
import CylinderHodgeInverse
import RecoverAlternating
import OrdinaryStar
import OrdinaryReverse
import RetainRead
import RetainTargetInverse
import OriginalSamples
import ReverseMatched
import NativeTargetBack
import CylinderToNativeCap
import NativePack
import LeftCapRead
import LeftCapTarget
import DualOnCover
import GlobalOrderedBack
import GlobalTargetBack
import RightCapRead
import LocalTargetBack
import CapsFromCylinder
import RightCapDual
import RightCapTarget
import CapSamples
import ClosedCapSquare
import TailEntry
import OldCylinderDual
import PostedReturn
import PostedDualRead
import CylinderReturnSD
import CylinderTargetInverse
import PhysicalMixed
import PhysicalTargetBack
import ClosedCoreDiagonal
import TwoEndTests
import K036IncomingHom
import K036OutgoingHom
import AtlasRead
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Data.Sum.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Function.Basic
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Lean.Elab.BuiltinCommand
import Lean.Elab.Term
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Defs
import Mathlib.MeasureTheory.Measure.Map
import AtlasSquare
import TwinSquare
import OriginalPhysicalSquare
import OriginalDiagonal
import CapClosedSquare
import CapRound
import CapTangentSquare
import CapDiagonal
import AtlasDetect
import RankTurn
import K036CylinderIncoming
import K036CylinderOutgoing
import RetainedCross
/-! Actual six pieces in the low graph presentation. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 12288
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 410000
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


local notation "V" => P043RotationWholeTarget.R_F x d n S hS hAb pos anchor hn w hR tau D26 hphi μ₀ R0 Ra R2
local notation "X" => (C).TargetCore
local notation "Y" => (fun i => (Cap i).TargetCore)
local notation "U" => P043RotationCompactOriginalTarget.core x d n S hS hAb anchor hn w pos hR R0 Ra R2
local notation "G" => P043RotationCompactCapsTarget.core x d n S hS hAb anchor hn w pos hR D26
    (rate false) (-rate false) (rate true) (-rate true)
open P043RotationPhysicalCutoff


local notation "W" => targetBack x d n S hS hAb pos anchor hn w hR tau D26 hphi R0 Ra R2
local notation "H₀" => P043OriginalIncomingPhysicalForward.targetLinear x d n S hS hAb pos anchor hR tau hn w D26 Ra R2 R0 (rate false) (-rate false)
local notation "H₁" => P043OriginalOutgoingPhysicalForward.targetLinear x d n S hS hAb pos anchor hn w D26 Ra R2 R0 (rate true) (-rate true)
local notation "K₀" => P043CoreCapCylinderPhysicalTarget.Incoming.toCylinder x d n hn S hS hAb anchor w.B D26 (rate false) (-rate false) (rate false) (-rate false)
local notation "K₁" => P043CoreCapCylinderPhysicalTarget.Outgoing.toCylinder x d n hn S hS hAb anchor w.B D26 (rate true) (-rate true) (rate true) (-rate true)
local notation "F₀" => P043RotationCompactOriginalTarget.linear x d n S hS hAb anchor hn w pos hR R0 Ra R2
local notation "G₀" => P043RotationCompactCapsTarget.linear x d n S hS hAb anchor hn w pos hR D26 (rate false) (-rate false) (rate true) (-rate true)
local notation "Zc" => (fun i => (D i).TargetCore)

theorem physical_tests : k036_call
    (ReadTests («X» := a₀) («Y» := ∀ j : Bool, (Cap j).TargetCore)
      («C» := X) (Z := ∀ j : Bool, (D j).TargetCore)) [(V), (W)] := by
  k036_bind (tests_at_ends (A:=a₀) («C»:=X) (N:=Y) (Z:=Zc)) from_slots
    [(V),(W),(F₀),(G₀),(H₀),(H₁),(K₀),(K₁),
     (fun c : X => k036_call (bₛ) [c, R0, Ra, R2]),
     (fun c : X => (bᵢ) c D26 (rate false)),
     (fun c : X => (bₒ) c D26 (rate true)),
     (zᵢ),(zₒ),(cᵢ),(cₒ),
     P043RotationWholeTarget.R_F_compact x d n S hS hAb pos anchor hn w hR tau D26 hphi μ₀ R0 Ra R2,
     P043RotationWholeTarget.R_F_incoming x d n S hS hAb pos anchor hn w hR tau D26 hphi μ₀ R0 Ra R2,
     P043RotationWholeTarget.R_F_outgoing x d n S hS hAb pos anchor hn w hR tau D26 hphi μ₀ R0 Ra R2,
     targetBack_main x d n S hS hAb pos anchor hn w hR tau D26 hphi R0 Ra R2,
     targetBack_left x d n S hS hAb pos anchor hn w hR tau D26 hphi R0 Ra R2,
     targetBack_right x d n S hS hAb pos anchor hn w hR tau D26 hphi R0 Ra R2,
     Atlas.Incoming.fromCylinder_zero x d n hn S hS hAb anchor D26 pos w R0 Ra R2 (rate false) hR tau,
     Atlas.Outgoing.fromCylinder_zero x d n hn S hS hAb anchor D26 pos w R0 Ra R2 (rate true),
     Atlas.Incoming.fromCylinder_neg x d n hn S hS hAb anchor D26 pos w R0 Ra R2 (rate false) hR tau,
     Atlas.Outgoing.fromCylinder_neg x d n hn S hS hAb anchor D26 pos w R0 Ra R2 (rate true),
     Back.Incoming.fromCylinder_zero x d n hn S hS hAb anchor w.B D26 (rate false),
     Back.Outgoing.fromCylinder_zero x d n hn S hS hAb anchor w.B D26 (rate true),
     Atlas.original_diagonal x d n hn S hS hAb anchor D26 pos w R0 Ra R2 hR tau (rate false) (rate true),
     SelectedOutput.left_cap_diagonal x d n S hS hAb anchor hn w pos hR D26 (rate false) (rate true),
     SelectedOutput.right_cap_diagonal x d n S hS hAb anchor hn w pos hR D26 (rate false) (rate true),
     closed_core_diagonal x d n S hS hAb pos anchor hn w hR tau D26 hphi R0 Ra R2,
     Atlas.Incoming.cylinder_diagonal x d n hn S hS hAb anchor D26 pos w R0 Ra R2 (rate false) hR tau,
     Atlas.Outgoing.cylinder_diagonal x d n hn S hS hAb anchor D26 pos w R0 Ra R2 (rate true),
     Atlas.Incoming.cylinder_other x d n hn S hS hAb anchor D26 pos w R0 Ra R2 (rate false) hR tau (rate true),
     Atlas.Outgoing.cylinder_other x d n hn S hS hAb anchor D26 pos w R0 Ra R2 (rate true) (rate false) hR tau,
     Atlas.Incoming.retained_cross x d n hn S hS hAb anchor D26 pos w R0 Ra R2 (rate false) hR tau,
     Atlas.Outgoing.retained_cross x d n hn S hS hAb anchor D26 pos w R0 Ra R2 (rate true) hR]

#print axioms physical_tests
end Knot036.Neck
end
