import SectorFinitePart
import DeckIdentity
import KadBalance
import ClosedFormula
import PatchDensity
import ActualFreeze

set_option linter.unusedSectionVars false
noncomputable section


set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option debug.skipKernelTC false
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


open NativeFiniteJets NativeInvariantSmoothing

open P043NativeChannelCores
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "F0" => (fun j => NativeOrdered 4 0 ((F) j))
local notation "F2" => (fun j => NativeAlternating 4 2 ((F) j))
local notation "RT" => _root_.P038.NativeProductTransport.transport (A) F0 F2
  (R₀).toNativeLinearTransport (R₂).toNativeLinearTransport

open P039OriginalChannelDensity
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion

local notation "grid" => actual_row x d n S hS hAb pos anchor hn w hR hphi mu


local notation "FrameAt" => fun l : Label (A) =>
  P038Geometry.actualTangentFrameCLE w.Q.D8.metric (patch (A) l)


local notation "cc" => chartConnection x d n S hS hAb pos anchor hn w hR
local notation "wt" => fun l : Label (A) => (((A).order (patch (A) l) : ℝ)⁻¹)
local notation "bb" => fun l : Label (A) => eraseColour ((grid) (l,0)).A ((grid) (l,0)).B ((cc) (patch (A) l))

abbrev BackgroundSeries (l : Label (A)) :=
  GaussianAtlas ((A).domain (patch (A) l)) ((FrameAt) l) (factor (A) l)
    ((grid) (l,0)).A ((bb) l)

local notation "Back" => BackgroundSeries x d n S hS hAb pos anchor hn w hR hphi mu

theorem background_exists (l : Label (A)) : Nonempty ((Back) l) := by
  let r := (grid) (l,0)
  let i := patch (A) l
  let rowPair := r.localPair
  let b₀ := eraseColour r.A r.B ((cc) i)
  have hA := rowPair.smoothA
  have hC := connection_good x d n S hS hAb pos anchor hn w hR i
  have hB := k036_call (@erase_smooth ((A).domain i) r.A r.B ((cc) i))
    [hA, rowPair.smoothB, hC.1]
  have h := actual_freeze x d n S hS hAb pos anchor hn w hR hphi mu (l,0)
  k036_bind (GaussianAtlas.exists_for ((A).domain i) ((FrameAt) l)
      (factor (A) l) r.A b₀) from_slots
    [(A).domain_open i, factor_smooth (A) (CC).atlasLaws l,
      factor_compact (A) l, factor_support (A) l, hA, hB, h]

def background_series (l : Label (A)) : (Back) l :=
  Classical.choice (background_exists x d n S hS hAb pos anchor hn w hR hphi mu l)

local notation "Src₀" => background_series x d n S hS hAb pos anchor hn w hR hphi mu

def background_four := ∑ l, (wt) l * ((Src₀) l).coeff 4
#print axioms BackgroundSeries
#print axioms background_exists
#print axioms background_series
#print axioms background_four
end Knot036.Chart
end
