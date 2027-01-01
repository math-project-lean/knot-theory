import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import OutgoingMass
import LeftBackEnergy
import CoordinateSymbol
import AddedMove
import ClosedCoreDiagonal
import PeriodExact036
import PeriodSum036
import PositiveChart036
import RationalAbs036
import TwoLog036
import MiddleSign036
import RationalReps036
import CastRead036
import RawTests036
import ThomSign036
import ChainSupport036
import ConeRegularSite036
import SurfaceMarks036
import TopAdditive036
import FinitePositive036
import CoherentSign036
import LiftIndependence036
import SmallPrism036
import PrismAffine036
import VolumeWitness036
import PairRepresentative036
import SquareRead036
import SegmentEdge036
import NativeDifferential036
import NativeStokes036

set_option linter.unusedSectionVars false
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3650000
set_option debug.skipKernelTC false
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 18000

open Set Filter Topology MeasureTheory Function
open scoped Topology ContDiff

namespace Knot036.Coh
open Knot036.Chart Knot036.Trivial Knot036.Clear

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
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "N" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "R₀" => (clearTensor x d n S hS hAb pos anchor hn w hR).ordered 0
local notation "R₂" => (clearTensor x d n S hS hAb pos anchor hn w hR).alternating 2
local notation "H" => P030ExactHodge.originalSelectedHodge x d n S hS hAb anchor hn w.Q


open NativeFiniteJets NativeInvariantSmoothing
local notation "Conn" => Trivial.silent (A) (F) w.Q.D8.metric
local notation "g" => w.Q.D8.metric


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


open Knot036.Coh Knot036.Clear Knot036.Gaussian Knot036.Cutoff
open NativeTargetJets NativeExteriorJets I13OriginalNormalizedConjugation
open KnotHolonomy.P007I13.GaugeTrace GG29Construction
open P053E28 P043ChannelMeasureTransport
open scoped RealInnerProductSpace
local notation "Bₐ" => (N).D28.native
local notation "R₁" => (clearTensor x d n S hS hAb pos anchor hn w hR).ordered 1
local notation "RFr" => P038Geometry.actualTangentFrameCLE (g)
local notation "clr" => Geometry.GG37.nativeColour (A) (F) (Bₐ)
local notation "μ₀" i:arg => volume.restrict ((A).domain i)

local notation "One" => (ActualNativeCores.Source (A) (F) (neutral (Bₐ)) (R₁))

open OX07 SC24 SC22R1 SC25 Knot036.Box Knot036.Forms Knot036.Pairing
local notation "Eₚ" => (ContinuousLinearEquiv.refl ℝ E4)
local notation "alt" => (fun (i : (A).Chart) (s : One) (z : E4) =>
  realAlternationLinear 4 2 ((F) i) (orderedCovariantTensor (Conn) i (s.val i) z))

theorem sign_read (a : InvariantForm (A) 4) (i : (A).Chart) (z : E4) :
    @value _ _ (A) (Eₚ) a i z = (a.coefficient i z unit).re := by
  have h : (fun j => SC25.coordinatesToE4 ((Pi.basisFun ℝ (Fin 4)) j)) = unit := by
    funext j
    rw [SC25.coordinatesToE4_basis]
    rfl
  exact congrArg (fun v => (a.coefficient i z v).re) h

theorem sign_slots (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i) (t : (F2) i)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (hs : (H).star i z t = σ • t)
    (β : RGB → InvariantForm (A) 2) (a : RGB → InvariantForm (A) 4)
    (hβ : ∀ b u v, (β b).coefficient i z ![u,v] = (↑(inner ℝ b ((clr) i (t ![u,v]))) : ℂ))
    (ha : ∀ b, ((a b).coefficient i z unit).re =
      σ * ((topWedgeForm (A) 2 (β b) (β b)).coefficient i z unit).re) :
    TestSquares t (fun b => @value _ _ (A) (Eₚ) (a b) i z) := by
  have hd := (actual_jacobian x d n S anchor hn w.Q i z hz).1
  have ht := stars_at x d n S hS hAb anchor hn w i z hz t
  have hr := fun b => (sign_read x d n S anchor hn w (a b) i z).trans (ha b)
  k036_bind (slots_square ((RFr) i z) ((clr) i) t ((H).star i z t)) from_slots
    [hd,ht,σ,hσ,hs,(fun b => (β b).coefficient i z),(fun b => @value _ _ (A) (Eₚ) (a b) i z),hβ,hr]

#print axioms sign_read
#print axioms sign_slots
end Knot036.Coh
end
