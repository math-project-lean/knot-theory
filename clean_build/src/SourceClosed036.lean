import K036ExplicitApplication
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
import OriginalPositive036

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
local notation "clr" => Geometry.GG37.nativeColour (A) (F) (Bₐ)
local notation "μ₀" i:arg => volume.restrict ((A).domain i)

local notation "One" => (ActualNativeCores.Source (A) (F) (neutral (Bₐ)) (R₁))

open OX07 SC24 SC22R1 SC25 Knot036.Box Knot036.Forms Knot036.Pairing
local notation "Eₚ" => (ContinuousLinearEquiv.refl ℝ E4)
local notation "Iₚ" => original_lift w.Q.D7.laws
local notation "alt" => (fun (i : (A).Chart) (s : One) (z : E4) =>
  realAlternationLinear 4 2 ((F) i) (orderedCovariantTensor (Conn) i (s.val i) z))
local notation "α₁" => oneForm (Bₐ) (R₁)

private theorem real_opposite {p q : ℂ} (h : p = -q) : p.re = (-1:ℝ) * q.re := by
  rw [h,Complex.neg_re,neg_one_mul]

private theorem neg_weight {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    {u v : Y} (h : u = -v) : u = (-1 : ℝ) • v :=
  h.trans (neg_one_smul ℝ v).symm

private theorem kill_alt {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (t : NativeAlternating 4 2 Y) (C : Y ≃ₗᵢ[ℝ] RGB) (b : RGB)
    (a : Plane [⋀^Fin 2]→L[ℝ] ℂ)
    (h : ∀ u v, a ![u,v] = (↑(inner ℝ b (C (t ![u,v]))) : ℂ)) (ht : t = 0) : a = 0 := by
  apply ContinuousAlternatingMap.ext
  intro p
  have hp : p = ![p 0,p 1] := by funext k; fin_cases k <;> rfl
  rw [hp,h,ht]
  change (↑(inner ℝ b (C 0)) : ℂ) = 0
  simp

theorem visible_one (s : One) (b : RGB) (i : (A).Chart) (z : E4)
    (hz : z ∈ (A).domain i) (u v : E4) :
    (derivForm ((α₁) s b)).coefficient i z ![u,v] =
      (↑(inner ℝ b ((clr) i ((alt) i s z ![u,v]))) : ℂ) := by
  have h1 := k036_call (oneForm_deriv (Bₐ)) [(R₁), s, b, i, z, hz, u, v]
  have h2 := k036_call (alt_flat (V:=(F)) (g))
    [i, s.val i, z, native_torsion (A) (g) i z hz, u, v]
  k036_done h1.trans (congrArg (fun y => (↑(inner ℝ b ((clr) i y)) : ℂ)) h2.symm)

theorem one_closed (h3 : 2 < n) (s : One)
    (hs : ∀ i z, z ∈ (A).domain i → (H).star i z ((alt) i s z) = -((alt) i s z)) :
    ∀ b : RGB, OX07.Closed (A) ((α₁) s b) := by
  let β := fun b => derivForm ((α₁) s b)
  let a := fun b => oppositeExact ((α₁) s b)
  have he (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i) :
      TestSquares ((alt) i s z) (fun b => @value _ _ (A) (Eₚ) (a b) i z) := by
    have hr (b : RGB) : ((a b).coefficient i z unit).re =
        (-1:ℝ) * ((topWedgeForm (A) 2 (β b) (β b)).coefficient i z unit).re := by
      k036_done real_opposite (opposite_read ((α₁) s b) i z hz unit)
    have hh := neg_weight (hs i z hz)
    have hb := fun b => visible_one x d n S hS hAb pos anchor hn w hR s b i z hz
    k036_bind (sign_slots x d n S hS hAb pos anchor hn w hR i z hz ((alt) i s z)
      (-1) (Or.inr rfl)) from_slots [hh,β,a,hb,hr]
  have hn' (b : RGB) : @NN _ _ (A) (Eₚ) (a b) := fun i z hz => (he i z hz).1 b
  have hv (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i) : (alt) i s z = 0 := by
    exact (he i z hz).2 fun b =>
      original_zero x d n S anchor hn w h3 (a b) (hn' b)
        (fun t _ => (opposite_zero (Iₚ) ((α₁) s b) t).le) i z hz
  intro b i z hz
  have hd := deriv_read ((α₁) s b) i z hz
  have hr := visible_one x d n S hS hAb pos anchor hn w hR s b i z hz
  k036_done hd.trans (kill_alt ((alt) i s z) ((clr) i) b ((β b).coefficient i z)
    hr (hv i z hz))

#print axioms visible_one
#print axioms one_closed
end Knot036.Coh
end
