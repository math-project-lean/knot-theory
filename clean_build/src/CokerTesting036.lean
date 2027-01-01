import K036ExplicitApplication
import TrivialKernel036
import SliceGreen036
import SilentPhysicalDeck036
import SignAt036
import RecoverSource036
import ColourPrimitive036
import KadBalance
import ActualLocalPair
import FlatDualColumn036
import RecoverTarget036
import FlatDeckIdentity036
import ErasedTerm036
import PulledOperator036
import ClearSheet036
import TangentRead036
import ConeSlope036
import SimplifyOrbital036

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
local notation "CC" => clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "N" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "R₀" => (clearTensor x d n S hS hAb pos anchor hn w hR).ordered 0
local notation "R₂" => (clearTensor x d n S hS hAb pos anchor hn w hR).alternating 2
local notation "H" => P030ExactHodge.originalSelectedHodge x d n S hS hAb anchor hn w.Q


open NativeFiniteJets NativeInvariantSmoothing
local notation "Conn" => Trivial.silent (A) (F) w.Q.D8.metric
local notation "g" => w.Q.D8.metric

local notation "rt" => flat_tgtRows x d n S hS hAb pos anchor hn w hR hphi mu

open P043NativeChannelCores
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "L" => flat_chartOp x d n S hS hAb pos anchor hn w hR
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
local notation "Sc" => (ActualNativeCores.Scalar (A) (F) (neutral (Bₐ)) (R₀))
local notation "RFr" => P038Geometry.actualTangentFrameCLE (g)
local notation "HH" => P038Geometry.originalHalfDensity x d n S anchor hn w.Q
local notation "PS" => P038Geometry.originalPhysicalSource x d n S hS hAb pos anchor hn w.Q hR
local notation "clr" => Geometry.GG37.nativeColour (A) (F) (Bₐ)
local notation "μ₀" i:arg => volume.restrict ((A).domain i)
local notation "Tgt" => (CC).TargetCore

local notation "One" => (ActualNativeCores.Source (A) (F) (neutral (Bₐ)) (R₁))

open OX07 SC24 SC22R1 SC25 Knot036.Box Knot036.Forms Knot036.Pairing
local notation "alt" => (fun (i : (A).Chart) (s : One) (z : E4) =>
  realAlternationLinear 4 2 ((F) i) (orderedCovariantTensor (Conn) i (s.val i) z))
local notation "α₂" => twoForm (Bₐ) (R₂)

theorem test_slot (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i)
    (b : RGB) (α : Plane → Plane [⋀^Fin 1]→L[ℝ] ℂ)
    (ha : ContDiff ℝ ∞ α) (hr : ∀ z v, (α z ![v]).im = 0) :
    let s := testCoefficient (((clr) i).symm b) α
    let a := realAlternationLinear 4 2 ((F) i) (orderedCovariantTensor (Conn) i s z)
    ∀ u v : Plane, a ![u,v] = (extDerivWithin α ((A).domain i) z ![u,v]).re • ((clr) i).symm b ∧
      (extDerivWithin α ((A).domain i) z ![u,v]).im = 0 := by
  intro s a u v
  have he := testCoefficient_alt (((clr) i).symm b) α ha hr ((A).domain i) ((A).domain_open i) z hz u v
  have hh := k036_call (alt_flat (V:=(F)) (g))
    [i, s, z, native_torsion (A) (g) i z hz, u, v]
  k036_done And.intro (hh.trans he.1) he.2

theorem test_read (t : Tgt) (h0 : t.1 = 0)
    (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i)
    (b : RGB) (α : Plane → Plane [⋀^Fin 1]→L[ℝ] ℂ)
    (ha : ContDiff ℝ ∞ α) (hr : ∀ z v, (α z ![v]).im = 0)
    (c : ℝ) (hc : (HH) i z ^ 2 * (planeMatrix (frameMap ((RFr) i) z)).det = c) :
    let s := testCoefficient (((clr) i).symm b) α
    inner ℝ ((rt) i t z) ((L) i (fun y => (PS) i y (s y)) z) =
      (c * Real.sqrt 2) * (SC03.complexWedge₂₂ (extDerivWithin α ((A).domain i) z)
        (((α₂) t.2.val b).coefficient i z) unit).re := by
  intro s
  let u := orderedCovariantTensor (Conn) i s z
  let a := realAlternationLinear 4 2 ((F) i) u
  let v : (F2) i := t.2.val.val i z
  let p : (F) i := t.1.val i z Fin.elim0
  have hp : p = 0 := by
    k036_done congrArg (fun r : Sc => r.val i z Fin.elim0) h0
  have he := k036_call (projected_slots x d n S hS hAb pos anchor hn w hR hphi mu)
    [t, i, z, hz, s]
  have hj : (HH) i z ^ 2 * LinearMap.det ((RFr) i z).toLinearEquiv.toLinearMap = c := by
    k036_done (congrArg (fun u => (HH) i z ^ 2 * u) (frame_det_matrix ((RFr) i z)).symm).trans hc
  have hb := fun u' v' : Plane =>
    k036_call (twoForm_apply (Bₐ) (R₂)) [t.2.val, b, i, z, ![u',v']]
  have hs := k036_call (test_slot x d n S hS hAb pos anchor hn w hR)
    [i, z, hz, b, α, ha, hr]
  have ht : (H).star i z v = v := by k036_done t.2.property i z hz
  have hv := k036_call (stars_at x d n S hS hAb anchor hn w) [i, z, hz, v]
  have hn' := k036_call (stars_at x d n S hS hAb anchor hn w) [i, z, hz, a]
  k036_bind (test_density v a ((H).star i z a) ((H).star i z v)
    (((α₂) t.2.val b).coefficient i z) (extDerivWithin α ((A).domain i) z)
    ((RFr) i z) ((clr) i) b ((HH) i z) c
    (inner ℝ ((rt) i t z) ((L) i (fun y => (PS) i y (s y)) z)) p (-metricTrace (g) i z u))
    from_slots [hp,he,hj,hb,hs,ht,hv,hn']

#print axioms test_slot
#print axioms test_read
end Knot036.Coh
end
