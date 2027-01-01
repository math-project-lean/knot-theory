import TailEntry
import K036TargetReadbacks
import KnotHolonomy.ContractRevision20261029.NativeNormalTopFormPullback
import KnotHolonomy.ContractRevision20261030.ActualRegularOriginalHighFredholm
import ColumnDiagonal
import CurvatureSums
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Data.Sum.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Function.Basic
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.A12
import Lean.Elab.BuiltinCommand
import Lean.Elab.Term
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Defs
import Mathlib.MeasureTheory.Measure.Map
import P053FirstJetCoercivity
import P053IncomingAdjointReadback
import P053N12OriginalNativeCompleteness
import P053OutgoingAdjointReadback
import P037OriginalCalibratedCopyData
import P053IncomingBallChartMeasure
import P053IncomingCylinderOrientation
import P053N12CompactWeightSameQReadbacks
import P053N12OriginalActualWeightMatching
import P053ProductCoefficientReadback
import P053RefinedHodgeDescent
import P053TailChartMeasure
import OriginalProductInstances
import P053N12OriginalChannelDifferential
import P053OrientedChartMeasure
import P053RefinedCoarseSquare
import P053RefinedSignedCore
import K036ForwardSource
import P053N12OriginalCoreDefect
import K036PhysicalMixed
import CapSupport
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
local notation "RF" => P043RotationWholeTarget.R_F x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R0 Ra R2
local notation "capBL" => P053N12OriginalActualDifferentials.capLaws
  x d n S hS hAb anchor hn w D26 (reducible := fun _ => True) mu
local notation "closedBL" => P053N12OriginalActualDifferentials.closedLaws
  x d n S hS hAb pos anchor hn w hR hphi mu
local notation "cylBL" => P053N12OriginalActualDifferentials.cylinderLaws
  x d n S hS hAb anchor hn w D26 hphi mu
local notation "B" => NativeGraph.piece C closedBL

open P043OriginalProductOrders
attribute [local instance] zeroGroup minusGroup

local notation "RI" => P043RotationWholeSource.Rinv x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R1


open Knot036.Atlas
local notation "rate" => effectiveRate (reducible:=fun _ => True) (delta:=S.delta)
local notation "iTC" => P043CoreCapCylinderPhysicalSource.Incoming.toCap x d n hn S hS hAb
  anchor w.B D26 (rate false) (mu false) (rate false) (mu false)
local notation "oTC" => P043CoreCapCylinderPhysicalSource.Outgoing.toCap x d n hn S hS hAb
  anchor w.B D26 (rate true) (mu true) (rate true) (mu true)
local notation "iTZ" => P043CoreCapCylinderPhysicalTarget.Incoming.toCylinder x d n hn S hS hAb
  anchor w.B D26 (rate false) (mu false) (rate false) (mu false)
local notation "oTZ" => P043CoreCapCylinderPhysicalTarget.Outgoing.toCylinder x d n hn S hS hAb
  anchor w.B D26 (rate true) (mu true) (rate true) (mu true)

def sourceSlot : ∀ i, (D i).SourceCore →ₗ[ℝ] (Cap i).SourceCore
  | false => by k036_done (iTC)
  | true => by k036_done (oTC)

def targetSlot : ∀ i, (Cap i).TargetCore →ₗ[ℝ] (D i).TargetCore
  | false => by k036_done (iTZ)
  | true => by k036_done (oTZ)

theorem slot_positive {X Y : Type*} {_x : AddCommMonoid X} {_mx : Module ℝ X}
    {_y : AddCommMonoid Y} {_my : Module ℝ Y} (f : X →ₗ[ℝ] Y) (a : Y) :
    f 0 + a = a := by rw [map_zero,zero_add]

theorem neg_apply_zero {Z : Type*} [AddCommGroup Z] (b a : Z) (h : b = 0) :
    -b + a = a := by rw [h,neg_zero,zero_add]

theorem slot_negative (Y : OriginalNativeAnalyticChannel) (X : Type*) [AddCommGroup X] [Module ℝ X]
    (f : X →ₗ[ℝ] Y.TargetCore) (a : Y.TargetCore) :
    -f 0 + a = a := by
  k036_done neg_apply_zero (f 0) a (map_zero f)

local notation "PS" => sourceSlot x d n S hS hAb anchor hn w D26 hphi mu
local notation "PT" => targetSlot x d n S hS hAb anchor hn w D26 hphi mu

theorem inverse_slots (a : ∀ i, (D i).SourceCore) (i : Bool) :
    ((RI) (0,a)).2 i = (PS) i (a i) := by
  cases i
  ·
    k036_done slot_positive (P043RotationCompactToIncoming.linear x d n S hS hAb anchor hn w pos hR D26
      P043RotationWholeSource.incomingCenter) (runLinear (iTC) (a false))
  ·
    k036_done slot_positive (P043RotationCompactToOutgoing.linear x d n S hS hAb anchor hn w pos hR D26)
      (runLinear (oTC) (a true))

theorem forward_slots (a : ∀ i, (Cap i).TargetCore) (i : Bool) :
    ((RF) (0,a)).2 i = (PT) i (a i) := by
  cases i
  ·
    k036_bind (slot_negative (D false) (Analytic.A07.targetCore S hS R0 Ra)) from_slots
      [(P043OriginalIncomingPhysicalForward.targetLinear x d n S hS hAb pos anchor
        hR tau hn w D26 Ra R2 R0 (rate false) (mu false)),(runLinear (iTZ) (a false))]
  ·
    k036_bind (slot_negative (D true) (Analytic.A07.targetCore S hS R0 Ra)) from_slots
      [(P043OriginalOutgoingPhysicalForward.targetLinear x d n S hS hAb pos anchor
        hn w D26 Ra R2 R0 (rate true) (mu true)),(runLinear (oTZ) (a true))]

#print axioms sourceSlot
#print axioms targetSlot
#print axioms inverse_slots
#print axioms forward_slots
end Knot036.Neck
end