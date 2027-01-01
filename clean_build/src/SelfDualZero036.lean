import FlatTwoForm036
import SignAt036
import RecoverSource036
import ColourPrimitive036
import RecoverTarget036
import OppositeExact036
import SilentPhysicalNatural036
import ClosedIntersection036
import ClearSheet036
import ReadTangent036
import SurfacePoint036
import SilentSourceParallel036
import FlatActualModelRow036
import SquareZero036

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

private theorem core_zero_on_domains {M : Type*} [TopologicalSpace M]
    (G : NativeAtlasData M) (Y : G.Chart → Type*)
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    (T : NativeLinearTransport G Y) (s : NativeCompactCore.Core G Y T)
    (h : ∀ i z, z ∈ G.domain i → s.val i z = 0) : s = 0 :=
  NativeCompactCore.ext_on (A := G) (F := Y) (R := T) (s := s) (t := 0) h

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
local notation "μ₀" i:arg => volume.restrict ((A).domain i)

local notation "One" => (ActualNativeCores.Source (A) (F) (neutral (Bₐ)) (R₁))

open OX07 SC24 SC22R1 SC25 Knot036.Box Knot036.Forms Knot036.Pairing
local notation "Eₚ" => (ContinuousLinearEquiv.refl ℝ E4)
local notation "alt" => (fun (i : (A).Chart) (s : One) (z : E4) =>
  realAlternationLinear 4 2 ((F) i) (orderedCovariantTensor (Conn) i (s.val i) z))
local notation "Two" => NativeCompactCore.Core (A) (F2) (R₂).toNativeLinearTransport
local notation "α₂" => twoForm (Bₐ) (R₂)

theorem two_vanish (h3 : 2 < n) (t : Two)
    (hs : ∀ i z, z ∈ (A).domain i → (H).star i z (t.val i z) = t.val i z)
    (hc : ∀ b : RGB, OX07.Closed (A) ((α₂) t b)) :
    t = 0 := by
  let β := fun b => (α₂) t b
  let a := fun b => topWedgeForm (A) 2 (β b) (β b)
  have he (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i) :
      TestSquares (t.val i z) (fun b => @value _ _ (A) (Eₚ) (a b) i z) := by
    have hr (b : RGB) : ((a b).coefficient i z unit).re =
        (1:ℝ) * ((topWedgeForm (A) 2 (β b) (β b)).coefficient i z unit).re :=
      (one_mul _).symm
    have hh : (H).star i z (t.val i z) = (1 : ℝ) • (t.val i z) :=
      (hs i z hz).trans (one_smul ℝ (t.val i z)).symm
    have hb := fun b (u v : E4) => twoForm_apply (Bₐ) (R₂) t b i z ![u,v]
    k036_bind (sign_slots x d n S hS hAb pos anchor hn w hR i z hz (t.val i z)
      1 (Or.inl rfl)) from_slots [hh,β,a,hb,hr]
  have hn' (b : RGB) : @NN _ _ (A) (Eₚ) (a b) := fun i z hz => (he i z hz).1 b
  have vanish (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i) (b : RGB) :
      @value _ _ (A) (Eₚ) (a b) i z = 0 := by
    k036_bind (square_zero x d n S anchor hn w h3) from_slots
      [β b, hc b, twoForm_real (Bₐ) (R₂) t b, hn' b, i, z, hz]
  have point (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i) : t.val i z = 0 := by
    k036_bind (he i z hz).2 from_slots [vanish i z hz]
  k036_bind (core_zero_on_domains (A) (F2) (R₂).toNativeLinearTransport) from_slots [t, point]

#print axioms two_vanish
end Knot036.Coh
end
