import K036ExplicitApplication
import VerticalPart036
import K036CylinderIncoming
import K036CylinderOutgoing
import IncomingEndGap
import OutgoingEndGap
import SilentPhysicalNatural036
import SourceParallel036
import ChartOrtho036
import CokerTesting036
import FlatActualModelRow036
import SilentSourceParallel036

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


open NativeFiniteJets NativeInvariantSmoothing
local notation "Conn" => Trivial.silent (A) (F) w.Q.D8.metric

local notation "BL" => clearLaws x d n S hS hAb pos anchor hn w hR hphi mu
local notation "P" => Knot036.NativeGraph.plain (CC) (BL)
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
local notation "PS" => P038Geometry.originalPhysicalSource x d n S hS hAb pos anchor hn w.Q hR
local notation "clr" => Geometry.GG37.nativeColour (A) (F) (Bₐ)
local notation "μ₀" i:arg => volume.restrict ((A).domain i)
local notation "Tgt" => (CC).TargetCore

local notation "One" => (ActualNativeCores.Source (A) (F) (neutral (Bₐ)) (R₁))

open OX07 SC24 SC22R1 SC25 Knot036.Box Knot036.Forms Knot036.Pairing
local notation "alt" => (fun (i : (A).Chart) (s : One) (z : E4) =>
  realAlternationLinear 4 2 ((F) i) (orderedCovariantTensor (Conn) i (s.val i) z))
local notation "α₂" => twoForm (Bₐ) (R₂)

local notation "Perp" => orthogonalTo (CC) (P)

private theorem cancel_frame_value (U : Set Plane) (hu : IsOpen U)
    (D a q : Plane → ℝ)
    (h : ∃ c : ℝ, c ≠ 0 ∧ ∀ z ∈ U, D z = c)
    (hi : IntegrableOn a U ∧ (∫ z in U, a z) = 0)
    (he : ∀ c : ℝ, ∀ z ∈ U, D z = c → a z = (c * Real.sqrt 2) * q z) :
    IntegrableOn q U ∧ (∫ z in U, q z) = 0 := by
  let c := Classical.choose h
  have hc := Classical.choose_spec h
  have hne : c * Real.sqrt 2 ≠ 0 := mul_ne_zero hc.1 (by positivity)
  exact integral_cancel U hu (c * Real.sqrt 2) hne a q hi.1 hi.2
    (fun z hz => he c z hz (hc.2 z hz))

theorem tested_closed (t : Tgt) (ht : (Perp) t) (hp : t.1 = 0)
    (b : RGB) (i : (A).Chart) :
    WeakTwo ((A).domain i) (((α₂) t.2.val b).coefficient i) := by
  intro α ha hr hk hs
  let U := (A).domain i
  let s := testCoefficient (((clr) i).symm b) α
  let f := fun y => (PS) i y (s y)
  have hq := testCoefficient_support (((clr) i).symm b) α
  have hsm := testCoefficient_smooth (((clr) i).symm b) α ha
  have hsk : HasCompactSupport s := hk.of_isClosed_subset (isClosed_tsupport _) hq
  have hF := P038Geometry.originalPhysicalSource_smooth x d n S hS hAb pos anchor hn w.Q hR i
  have hu := (A).domain_open i
  have hf := test_fibre U hu ((PS) i) hF s hsm hsk (hq.trans hs)
  have hI := k036_call (chart_ortho x d n S hS hAb pos anchor hn w hR hphi mu)
    [t, ht, i, f, hf]
  have hframe := (actual_frames x d n S anchor hn w i).value
  let D := fun z : Plane => (P038Geometry.originalHalfDensity x d n S anchor hn w.Q i z) ^ 2 *
    (planeMatrix (frameMap (P038Geometry.actualTangentFrameCLE w.Q.D8.metric i) z)).det
  let a := fun z => inner ℝ ((rt) i t z) ((L) i f z)
  let q := fun z => (SC03.complexWedge₂₂ (extDerivWithin α U z)
    (((α₂) t.2.val b).coefficient i z) unit).re
  have he (c : ℝ) (z : Plane) (hz : z ∈ U) (hc : D z = c) :
      a z = (c * Real.sqrt 2) * q z := by
    k036_bind (test_read x d n S hS hAb pos anchor hn w hR hphi mu)
      from_slots [t, hp, i, z, hz, b, α, ha, hr, c, hc]
  k036_bind (cancel_frame_value U hu) from_slots [D, a, q, hframe, hI, he]

private theorem read_real_three (p q : Plane [⋀^Fin 3]→L[ℝ] ℂ)
    (v : Fin 3 → Plane) (hd : p = q) (hv : (q v).im = 0) : (p v).im = 0 :=
  (congrArg (fun r : Plane [⋀^Fin 3]→L[ℝ] ℂ => (r v).im) hd).trans hv

theorem coker_closed (t : Tgt) (ht : (Perp) t) (hp : t.1 = 0)
    (b : RGB) : OX07.Closed (A) ((α₂) t.2.val b) := by
  intro i z hz
  let β := (α₂) t.2.val b
  have hI := k036_call (tested_closed x d n S hS hAb pos anchor hn w hR hphi mu)
    [t, ht, hp, b, i]
  have hb (y : E4) (hy : y ∈ (A).domain i) (v : Fin 3 → E4) :
      (extDerivWithin (β.coefficient i) ((A).domain i) y v).im = 0 := by
    have hd := k036_call (deriv_read β) [i, y, hy]
    have hv := k036_call (twoForm_deriv_real (Bₐ) (R₂)) [t.2.val, b, i, y, hy, v]
    k036_bind (read_real_three) from_slots
      [extDerivWithin (β.coefficient i) ((A).domain i) y,
       (derivForm β).coefficient i y, v, hd, hv]
  k036_bind (weak_closed) from_slots
    [(A).domain i, (A).domain_open i, β.coefficient i, β.smooth i, hI, hb, z, hz]

#print axioms tested_closed
#print axioms coker_closed
end Knot036.Coh
end
