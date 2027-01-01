import K036ExplicitApplication
import Synthesis
import PostedInputs
import ReferenceCount
import K036IncomingDeep
import K036OutgoingDeep
import K036OriginalDiagonal
import K036OutgoingMixed
import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import CapGMatch
import EndZone
import K036IncomingMassChart
import RegularEndExtension
import CapCoefficients
import OutgoingPosting
import IncomingPosting
import OutgoingWindow
import IncomingCentre
import OutgoingMass
import OutsideRule
import AddedCapsRead
import CapGapOutside
import RetainedEndIntegral
import LeftBackEnergy
import RetainedBackEnergy
import OutgoingRetainedCross
import TwinSquare
import CylinderTargetInverse
import OutgoingWeighted
import IncomingProjected
import IncomingWeighted
import BothSlices
import OutgoingProjected
import OriginalPhysicalSquare
import RightBackEnergy
import OutgoingSlots
import OutgoingZone
import IncomingSlots
import IncomingZone
import TargetMatch
import OrdinaryProjected
import OutgoingCentre
import FlatSlots
import CapClosedSquare
import ClosedCoreDiagonal
import RetainedClosedOutside
import OrdinarySlots
import IncomingReadPair
import AddedMove

set_option linter.unusedSectionVars false
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 10600

open Set Filter Topology MeasureTheory
open scoped Topology ContDiff

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P036OriginalTargetDensity P037SameWitness

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  {reducible : Bool → Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool → ℝ)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

local notation "A" => w.Q.D7.native
local notation "CC" => P043N01CompactReceiver.compactChannel x d n S hS hAb pos anchor hn w hphi mu hR
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "N" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "R₀" => (N).D29.tensor.ordered 0
local notation "R₂" => (N).D29.tensor.alternating 2
local notation "inv" => P038Geometry.originalPhysicalTargetInverse x d n S hS hAb pos anchor hn w.Q hR


open P043NativeChannelCores P039OriginalChannelDensity

local notation "V12" => (EuclideanSpace ℝ (Fin 12))
local notation "ν" a:arg => volume.restrict ((A).domain a)
local notation "input" => (CC).targetInsertion 0
local notation "Space" => (CC).TargetSpace 0
local notation "Core" => (CC).TargetCore
local notation "rows" => tgtRows x d n S hS hAb pos anchor hn w hR hphi mu
local notation "slice" => target_slice x d n S hS hAb pos anchor hn w hR hphi mu
-- Resolve the Hilbert-space instances on a variable channel.  In the
-- concrete applications below only the domain, maps and vectors change.
section
universe p q
variable (D : OriginalNativeAnalyticChannel.{p,q}) (U : Set E4)
attribute [local instance] P043OriginalCompletionInstances.nativeTargetComplete

private abbrev tgtSynthesisAt
    (R : D.TargetSpace 0 →L[ℝ] Lp V12 2 (volume.restrict U)) :
    Lp V12 2 (volume : Measure E4) →L[ℝ] D.TargetSpace 0 :=
  synthesis volume U R

private abbrev tgtBoundsAt
    (R : D.TargetSpace 0 →L[ℝ] Lp V12 2 (volume.restrict U))
    (P : Lp V12 2 (volume : Measure E4) →L[ℝ] D.TargetSpace 0) : Prop :=
  ‖R‖ ≤ 1 ∧ ‖P‖ ≤ 1

private theorem tgtBoundsOfRead
    (R : D.TargetSpace 0 →L[ℝ] Lp V12 2 (volume.restrict U)) (h : ‖R‖ ≤ 1) :
    tgtBoundsAt D U R (tgtSynthesisAt D U R) :=
  ⟨h, synthesis_bound volume U R h⟩

private abbrev tgtReadAt
    (R : D.TargetSpace 0 →L[ℝ] Lp V12 2 (volume.restrict U))
    (a : D.TargetSpace 0) (f : E4 → V12) : Prop :=
  (R a : E4 → V12) =ᵐ[volume.restrict U] f

private abbrev tgtTestAt
    (P : Lp V12 2 (volume : Measure E4) →L[ℝ] D.TargetSpace 0)
    (a : D.TargetSpace 0) (b : Lp V12 2 (volume : Measure E4))
    (f v : E4 → V12) : Prop :=
  Integrable (fun z => inner ℝ (f z) (v z)) (volume.restrict U) ∧
    inner ℝ a (P b) = ∫ z in U, inner ℝ (f z) (v z)

private theorem tgtTestOfRead
    (R : D.TargetSpace 0 →L[ℝ] Lp V12 2 (volume.restrict U))
    (a : D.TargetSpace 0) (b : Lp V12 2 (volume : Measure E4))
    (f v : E4 → V12) (hf : tgtReadAt D U R a f)
    (hv : (b : E4 → V12) =ᵐ[volume.restrict U] v) :
    tgtTestAt D U (tgtSynthesisAt D U R) a b f v :=
  synthesis_test volume U R a b f v hf hv

end

def tgtRead (i : (A).Chart) := Classical.choose (slice i)
local notation "read" => tgtRead x d n S hS hAb pos anchor hn w hR hphi mu

def tgtPut (i : (A).Chart) :=
  k036_call (tgtSynthesisAt (CC)) [(A).domain i, read i]
local notation "put" => tgtPut x d n S hS hAb pos anchor hn w hR hphi mu

theorem tgt_bound (i : (A).Chart) :
    k036_call (tgtBoundsAt (CC)) [(A).domain i, read i, put i] := by
  k036_bind (tgtBoundsOfRead (CC)) from_slots
    [(A).domain i, read i, (Classical.choose_spec (slice i)).1]

theorem tgt_read (i : (A).Chart) (s : Core) :
    k036_call (tgtReadAt (CC))
      [(A).domain i, read i, k036_call (input) [s], k036_call (rows) [i, s]] := by
  k036_bind (Classical.choose_spec (slice i)).2.1 from_slots [s]

theorem tgt_test (i : (A).Chart) (s : Core) (b : Lp V12 2 (volume : Measure E4))
    (v : E4 → V12) (hv : (b : E4 → V12) =ᵐ[ν i] v) :
    k036_call (tgtTestAt (CC))
      [(A).domain i, put i, k036_call (input) [s], b, k036_call (rows) [i, s], v] := by
  have hf := k036_call (tgt_read x d n S hS hAb pos anchor hn w hR hphi mu) [i, s]
  k036_bind (tgtTestOfRead (CC)) from_slots
    [(A).domain i, read i, k036_call (input) [s], b, k036_call (rows) [i, s], v, hf, hv]

#print axioms tgtRead
#print axioms tgtPut
#print axioms tgt_bound
#print axioms tgt_read
#print axioms tgt_test
end Knot036.Chart
end
