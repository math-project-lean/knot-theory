import K036ExplicitApplication
import SectorFinitePart
import SymbolTransport036
import GaugeAxes036
import FamilyTurns036
import SplitAction036
import CartanAngles036
import ColourModelAction036
import K036CylinderIncoming
import K036CylinderOutgoing
import IncomingEndGap
import OutgoingEndGap
import DeckIdentity
import KadBalance
import ClosedFormula
import PhysicalNatural036
import PatchDensity
import SourceParallel036
import VirtualMoment036
import SheetOrbit036
import ActualFrameSplit036
import ChartRepresentation036

set_option linter.unusedSectionVars false
noncomputable section


set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 970000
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



local notation "FrameAt" => fun l : Label (A) =>
  P038Geometry.actualTangentFrameCLE w.Q.D8.metric (patch (A) l)


open Gaussian
local notation "RR" => P038Geometry.actualTangentFrameCLE w.Q.D8.metric
local notation "KK" => chartConnection x d n S hS hAb pos anchor hn w hR

open P053.DeckReconstruction
local notation "B" => (N).D28.native
local instance (i : (A).Chart) : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩

open scoped Kronecker Matrix
local notation "clr" => Geometry.GG37.nativeColour (A) (F) (B)
local notation "hue" => fun i => fun k => colourMatrix (colourPull ((clr) i) ((B).deck i k))
local notation "angle" => fun i => turnAngle ((A).order i)

open Real P030Original Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG06.Rescue809
open KnotHolonomy.ContractRevision20261109 SourceActualDeckCharacter SourceAdjointTrace SourceHeatFourierBridge SourceFiniteFourier
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open P026Curvature
local notation "E₀" => selectedCoordinates x d n S hS hAb anchor hn w.Q.D7
local notation "tag" => fun i => rotationAnchor x d n S anchor (w.Q.D7.charts.finite.index i)
local notation "rho₀" => fun i => fun k : ℤ => nativeIsotropyRealMatrix S.bundle (S.atlas.charts ((tag) i)) k
local notation "K₀" => fun i => fun y => colourSix036 ((KK) i) ((RR) i y) y

local notation "cl" => localCartan x d n S hS hAb pos anchor hn w hR
local notation "site" => w.Q.D7.charts.finite.index
local notation "fieldK" => (N).D32.curvature
local notation "fibre" => fun i => fun y => (cl) i y (unit 0) (unit 1)

private theorem cartan_zero_read {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : E ≃ₗᵢ[ℝ] AdjointModel) (T : NativeAlternating 4 2 E) (h : T = 0) :
    P (T ![unit 0,unit 1]) = 0 := by
  rw [h]
  exact P.map_zero

private theorem cartan_gauge_read {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : E ≃ₗᵢ[ℝ] AdjointModel) (T : NativeAlternating 4 2 E) (t : ℝ) :
    P (T ![retained950NativeGauge t (Geometry.GG33Coordinates.coordinateBasis 0),
      retained950NativeGauge t (Geometry.GG33Coordinates.coordinateBasis 1)]) =
    (if t < 0 then (-1:ℝ) else 1) • P (T ![unit 0,unit 1]) := by
  rw [gauge_basis_first t, gauge_basis_second t]
  exact cartan_scaled P T (if t < 0 then (-1:ℝ) else 1)

private theorem cartan_reflected_read (M M' : Hue) (r t : ℝ) (v b : AdjointModel)
    (hM : M = M') (hv : v = (if t < 0 then (-1:ℝ) else 1) • b)
    (hm : momentLaw M' r v) : momentLaw M r b := by
  apply momentLaw.reflect t
  rw [hM, ← hv]
  exact hm

set_option maxHeartbeats 2800000 in
theorem cartan_fixed_locus (i : (A).Chart) (hO : (A).order i ≠ 1)
    (u : Axis2) (hy : axisBase u ∈ (A).domain i)
    (m ell : ℕ) (hcomp : (n:ℝ)*(x.omega:ℝ) = (ell:ℝ)) :
    momentLaw ((rho₀) i (-(m:ℤ))) (sin ((2*ell:ℕ) * deckAngle n m)) ((fibre) i (axisBase u)) := by
  let y := axisBase u
  let r₀ := sin ((2*ell:ℕ)*deckAngle n m)
  let H₀ := (rho₀) i (-(m:ℤ))
  have hor := k036_call (cap_or_retained x d n hn S w.Q.D7.charts.beta ((site) i)) [hO]
  refine Or.elim hor ?_ ?_
  · intro hi
    have hc : (cl) i (axisBase u) (unit 0) (unit 1) = 0 := by
      k036_bind (cartan_zero_read ((E₀) i) ((fieldK) i y))
        from_slots [(N).D32.capZero i hi y]
    exact (congrArg (momentLaw H₀ r₀) hc).mpr (momentLaw.zero H₀ r₀)
  · intro hret
    let p := hret.choose
    have ha := hret.choose_spec
    let a := ha.choose
    have hi := ha.choose_spec
    let t := retained984Weight x d n S p a.val
    let G := retained950NativeGauge t
    have hA : normalProjection (G.symm y) = 0 := gauge_axis t u
    let v := (E₀) i ((N).D32.axisPair i p a y false)
    have hv : v = (if t < 0 then (-1:ℝ) else 1) • (cl) i y (unit 0) (unit 1) := by
      k036_done cartan_gauge_read ((E₀) i) ((fieldK) i y) t
    have ht : (tag) i = p := by
      k036_done congrArg (rotationAnchor x d n S anchor) hi
    have hv₀ := (N).D33.axisCharacter i p a hi false (-(m:ℤ)) y hy hA
    have hm := k036_call (root_moment x d n S v p m ell hcomp) [hv₀]
    have hL : H₀ = nativeIsotropyRealMatrix S.bundle (S.atlas.charts p) (-(m:ℤ)) :=
      congrArg (fun s => nativeIsotropyRealMatrix S.bundle (S.atlas.charts s) (-(m:ℤ))) ht
    k036_bind (cartan_reflected_read H₀
      (nativeIsotropyRealMatrix S.bundle (S.atlas.charts p) (-(m:ℤ))) r₀ t v ((fibre) i y))
      from_slots [hL, hv, hm]

theorem cartan_components (i : (A).Chart) (y : Plane) (a : ℝ) (ha : axisFrame ((RR) i y) a) :
    (cl) i y ((RR) i y (unit 0)) ((RR) i y (unit 1)) = axisDet ((RR) i y) • (fibre) i y := by
  k036_done cartan_frame ((E₀) i) ((fieldK) i y) ((RR) i y) a ha

private theorem cartan_axis_trace (M : Hue) (θ α : ℝ) (ell : ℕ)
    (v b : AdjointModel) (c l : ℝ) (ha : θ = α)
    (hroot : momentLaw M (sin ((2*ell:ℕ) * α)) b)
    (he : v = c • b)
    (hc : l = Matrix.trace (M * adjointMatrix (nativeHilbertEquiv v))) :
    l = -8*π*sin ((2*ell:ℕ)*θ) * (c * formScalar036 b) := by
  have hm := hroot.smul c
  unfold momentLaw at hm
  rw [formScalar_smul] at hm
  rw [he] at hc
  rw [ha]
  exact hc.trans hm

private theorem cartan_order_transport (j m : ℕ) (ho : j = m) (h : 2 < m) :
    2 < j := (congrArg (fun q : ℕ => 2 < q) ho).mpr h

private theorem cartan_angle_transport (j m : ℕ) (k : ZMod j) (ho : j = m) :
    turnAngle j k = deckAngle m k.val :=
  (val_angle j k).trans (congrArg (fun q => deckAngle q k.val) ho)

private theorem cartan_frame_components_of_exists (R : Frame4) (v b : AdjointModel)
    (h : ∃ a, axisFrame R a)
    (read : ∀ a : ℝ, axisFrame R a → v = axisDet R • b) :
    v = axisDet R • b :=
  read h.choose h.choose_spec

set_option maxHeartbeats 2800000 in
theorem axis_colour_moment (h3 : 2 < n) (i : (A).Chart) (k : ZMod ((A).order i)) (hk : k ≠ 0)
    (u : Axis2) (hy : axisBase u ∈ (A).domain i)
    (ell : ℕ) (hcomp : (n:ℝ)*(x.omega:ℝ) = (ell:ℝ)) :
    let y := axisBase u
    Matrix.trace ((hue) i k * (K₀) i y 0) =
      -8*π*sin ((2*ell:ℕ)*((angle) i k)) * (axisDet ((RR) i y) * formScalar036 ((fibre) i y)) := by
  let y := axisBase u
  let R := (RR) i y
  have ho := k036_call (order_of_nonzero x d n S anchor hn w) [i, k, hk]
  have hO := cartan_order_transport ((A).order i) n ho h3
  have hθ := cartan_angle_transport ((A).order i) n k ho
  have hframe := k036_call (actual_axis_frame x d n S anchor hn w) [i, hO, u, hy]
  have hne : (A).order i ≠ 1 := Nat.ne_of_gt (lt_trans (by decide : 1 < 2) hO)
  have hroot := k036_call (cartan_fixed_locus x d n S hS hAb pos anchor hn w hR)
    [i, hne, u, hy, k.val, ell, hcomp]
  have hc := k036_call (cartan_product x d n S hS hAb pos anchor hn w hR)
    [i, k, hk, y, hy, R (unit 0), R (unit 1)]
  have he := k036_call (cartan_frame_components_of_exists R
    ((cl) i y (R (unit 0)) (R (unit 1))) ((fibre) i y))
    [hframe, cartan_components x d n S hS hAb pos anchor hn w hR i y]
  k036_bind (cartan_axis_trace ((rho₀) i (-(k.val:ℤ))) ((angle) i k) (deckAngle n k.val) ell
    ((cl) i y (R (unit 0)) (R (unit 1))) ((fibre) i y) (axisDet R)
    (Matrix.trace ((hue) i k * (K₀) i y 0))) from_slots [hθ, hroot, he, hc]

#print axioms cartan_fixed_locus
#print axioms cartan_components
#print axioms axis_colour_moment
end Knot036.Chart
end
