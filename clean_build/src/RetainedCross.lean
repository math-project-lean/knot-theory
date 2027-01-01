import K036ExplicitApplication
import PhysicalBoth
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
import OldCylinderDual
import PostedReturn
import PostedDualRead
import CylinderReturnSD
import CylinderTargetInverse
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
import ReverseMatched
import NativeTargetBack
import CylinderToNativeCap
import LocalTargetBack
import AtlasDetect
import SelectedOutput
import SelectedFull
import CanonicalOutput
import AllRanks
import OrdinaryStar
import RetainRead
import RetainedLift
import NativePack
import LeftCapRead
import LeftCapTarget
import AtlasSquare
import IncomingRetainedCross
import DualOnCover
import GlobalOrderedBack
import GlobalTargetBack
import RightCapRead
import OutgoingRetainedBand
import OutgoingRetainedCross
import CapsFromCylinder
import CapRound
import OrdinaryReverse
import RetainTargetInverse
import TailEntry
import RightCapDual
import RightCapTarget
import PhysicalMixed
import PhysicalTargetBack
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 9800
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace Knot036.Atlas
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P037OriginalFlat P037ActualNative P037NativeAtlas P037ProductCalibration
open Geometry.GG41Original Geometry.GG41Product NativeCompactCore
open KnotHolonomy.ContractRevision20261109 SourceActualCapSphereRegularity
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry

open Geometry.GG41ProductMeasure
open KnotHolonomy.Dots.Development.ImmersedCobordism
universe u

open P053E29Cap
open SourceEndpointContracts
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open scoped P053E29Cap
set_option synthInstance.maxHeartbeats 300000
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n] (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (G : GG41OriginalSelection x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)


open P036OriginalTargetDensity P043NativeChannelCores
open P037OrientedCharts
open P043RotationRestrictedCore SourceCapFilledHausdorff
local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space

open P053N12OriginalChannelDifferential
open scoped RealInnerProductSpace InnerProductSpace

open P037IncomingAuxiliary P037IncomingGeometry P039FlatSignedSource P043RotationNativeCoordinates
open SourceCapBranchedCarrier SourceCapFilledChartedSpace

open P037Hodge P037BandFields ASDAdjoint

open ASDGeometry ASDCharacteristicNumbers ASDNormalConventions
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P043RotationPhysicalCutoff
open Knot036.Return
variable (pos : PositiveNormalConvention S)


open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P037SameWitness KnotHolonomy.P036OriginalNativeHodgeData
variable (w : Paired x d n S hn anchor)
variable (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
    (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 2)
    (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 2)

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

private theorem retained_read_chain {α : Sort _} {a b c d₁ e f : α}
    (hab : a = b) (hbc : b = c) (hcd : c = d₁) (hed : e = d₁) (hfe : f = e) :
    a = f :=
  hab.trans (hbc.trans (hcd.trans (hed.symm.trans hfe.symm)))

namespace Incoming

local notation "Raw[" j "]" => P053E29Cap.Core x d S hS hAb anchor D26 hn w.B .incomingCylinder j
variable (γ δ : ℝ)

local notation "C" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 δ (-δ)

open P043OriginalIncomingInverseGeometry
variable (hR : ReductionEndCondition S.bundle S.normalReduction) (tau : capAttachmentTimeOpen x d)
local notation "TZ" => P043NativeEnergyIntegration.targetTwo (C)


local notation "coreA" => P043OriginalIncomingCylinderCore.core x d n S hS hAb anchor hR tau hn w
local notation "Hf" => P043OriginalIncomingPhysicalForward.targetLinear x d n S hS hAb pos anchor hR tau hn w D26 Ra R2 R0 δ (-δ)


local notation "zf" => P043CoreCapCylinderPhysicalTarget.Incoming.toCylinder x d n hn S hS hAb anchor w.B D26 δ (-δ) δ (-δ)
local notation "L₁" => SelectedOutput.leftTarget x d n S hS hAb anchor hn w pos hR
local notation "B₀" => SelectedOutput.fromClosed x d n S hS hAb anchor hn w pos hR
local notation "closed" => P043RotationSelectedTarget.TargetCore x d n S hS hAb anchor hn w pos hR
local notation "scatter" => P043CoreCapCylinderIncoming.toCylinder x d n S hn hS hAb anchor w.B
local notation "oldCap" => P043RotationIncomingEnergy.oldCore x d n hn S hS hAb anchor w.B D26

theorem retained_cross (s : closed) :
    runLinear (Hf) ((B₀) s R0 Ra R2) = runLinear (zf) ((L₁) s D26 δ) := by
  
  let nativeValue := k036_call (B₀) [s, R0, Ra, R2]
  let capValue := (L₁) s D26 δ
  let q₀ := k036_call (SelectedOutput.scalarData x d n S hS hAb anchor hn w pos hR) [s]
  let q₂ := k036_call (SelectedOutput.twoData x d n S hS hAb anchor hn w pos hR) [s]
  have ha := k036_call (forward_old x d n hn S hS hAb anchor D26 pos w R0 Ra R2 δ hR tau) [nativeValue]
  have hb := k036_call (Back.Incoming.toCylinder_read x d n hn S hS hAb anchor w.B D26 δ) [capValue]
  have hf₀ := k036_call (SelectedOutput.scalar_fromClosed x d n S hS hAb anchor hn w pos hR) [s, R0, Ra, R2]
  have hf₂ := k036_call (SelectedOutput.two_fromClosed x d n S hS hAb anchor hn w pos hR) [s, R0, Ra, R2]
  have hg := k036_call (SelectedOutput.leftTarget_read x d n S hS hAb anchor hn w pos hR s D26) [δ]
  have hc₀ := k036_call (SelectedOutput.incoming_retained_cross x d n S hS hAb anchor hn w pos hR tau D26 (r := 0)) [q₀, R0]
  have hc₂ := k036_call (SelectedOutput.incoming_retained_cross x d n S hS hAb anchor hn w pos hR tau D26 (r := 2)) [q₂, R2]
  let zNative := k036_call (runLinear (Hf)) [nativeValue]
  let zCap := k036_call (runLinear (zf)) [capValue]
  have hCore₀ := congrArg (fun y => (coreA) R0 y) hf₀
  have hCap₀ := congrArg (fun t => runLinear ((scatter) 0) ((oldCap) t)) hg.1
  have hRead₀ := retained_read_chain ha.1 hCore₀ hc₀ hCap₀ hb.1
  have hEq₀ := k036_call (old_injective x d n hn S hS hAb anchor D26 w 0)
    [zNative.1, zCap.1, hRead₀]
  have hCore₂ := congrArg (fun y => (coreA) R2 y) hf₂
  have hCap₂ := congrArg (fun t => runLinear ((scatter) 2) ((oldCap) t)) hg.2
  have hRead₂ := retained_read_chain ha.2 hCore₂ hc₂ hCap₂ hb.2
  have hEq₂ := k036_call (old_injective x d n hn S hS hAb anchor D26 w 2)
    [(TZ) zNative.2, (TZ) zCap.2, hRead₂]
  p053_kernel_application (Back.ext_target (C)) [zNative, zCap, hEq₀, hEq₂]

#print axioms retained_cross

end Incoming

namespace Outgoing

local notation "Raw[" j "]" => P053E29Cap.Core x d S hS hAb anchor D26 hn w.B .outgoingCylinder j
variable (γ δ : ℝ)

local notation "C" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 δ (-δ)

open P043OriginalOutgoingInverseGeometry
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ (OutgoingBoundary x d n) := outgoingBoundary_smoothAtlas x d n (NeZero.pos n)
local notation "TZ" => P043NativeEnergyIntegration.targetTwo (C)


local notation "coreA" => P043OriginalOutgoingCylinderCore.core x d n S hS hAb pos anchor hn w
local notation "Hf" => P043OriginalOutgoingPhysicalForward.targetLinear x d n S hS hAb pos anchor hn w D26 Ra R2 R0 δ (-δ)


variable (hR : ReductionEndCondition S.bundle S.normalReduction)
local notation "zf" => P043CoreCapCylinderPhysicalTarget.Outgoing.toCylinder x d n hn S hS hAb anchor w.B D26 δ (-δ) δ (-δ)
local notation "L₁" => SelectedOutput.rightTarget x d n S hS hAb anchor hn w pos hR
local notation "B₀" => SelectedOutput.fromClosed x d n S hS hAb anchor hn w pos hR
local notation "closed" => P043RotationSelectedTarget.TargetCore x d n S hS hAb anchor hn w pos hR
local notation "scatter" => P043CoreCapCylinderOutgoing.toCylinder x d n S hn hS hAb anchor w.B


theorem retained_cross (s : closed) :
    runLinear (Hf) ((B₀) s R0 Ra R2) = runLinear (zf) ((L₁) s D26 δ) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
  let nativeValue := k036_call (B₀) [s, R0, Ra, R2]
  let capValue := (L₁) s D26 δ
  let q₀ := k036_call (SelectedOutput.scalarData x d n S hS hAb anchor hn w pos hR) [s]
  let q₂ := k036_call (SelectedOutput.twoData x d n S hS hAb anchor hn w pos hR) [s]
  have ha := k036_call (forward_old x d n hn S hS hAb anchor D26 pos w R0 Ra R2 δ) [nativeValue]
  have hb := k036_call (Back.Outgoing.toCylinder_read x d n hn S hS hAb anchor w.B D26 δ) [capValue]
  have hf₀ := k036_call (SelectedOutput.scalar_fromClosed x d n S hS hAb anchor hn w pos hR) [s, R0, Ra, R2]
  have hf₂ := k036_call (SelectedOutput.two_fromClosed x d n S hS hAb anchor hn w pos hR) [s, R0, Ra, R2]
  have hg := k036_call (SelectedOutput.rightTarget_read x d n S hS hAb anchor hn w pos hR s D26) [δ]
  have hc₀ := k036_call (SelectedOutput.outgoing_retained_cross x d n S hS hAb anchor hn w pos hR (r := 0)) [q₀, R0]
  have hc₂ := k036_call (SelectedOutput.outgoing_retained_cross x d n S hS hAb anchor hn w pos hR (r := 2)) [q₂, R2]
  let zNative := k036_call (runLinear (Hf)) [nativeValue]
  let zCap := k036_call (runLinear (zf)) [capValue]
  have hCore₀ := congrArg (fun y => (coreA) R0 y) hf₀
  have hCap₀ := congrArg (fun t => runLinear ((scatter) 0) (t)) hg.1
  have hRead₀ := retained_read_chain ha.1 hCore₀ hc₀ hCap₀ hb.1
  have hEq₀ := k036_call (old_injective x d n hn S hS hAb anchor D26 w 0)
    [zNative.1, zCap.1, hRead₀]
  have hCore₂ := congrArg (fun y => (coreA) R2 y) hf₂
  have hCap₂ := congrArg (fun t => runLinear ((scatter) 2) (t)) hg.2
  have hRead₂ := retained_read_chain ha.2 hCore₂ hc₂ hCap₂ hb.2
  have hEq₂ := k036_call (old_injective x d n hn S hS hAb anchor D26 w 2)
    [(TZ) zNative.2, (TZ) zCap.2, hRead₂]
  p053_kernel_application (Back.ext_target (C)) [zNative, zCap, hEq₀, hEq₂]

#print axioms retained_cross

end Outgoing

end Knot036.Atlas
end
