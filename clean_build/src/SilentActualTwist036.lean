import SilentPhysicalNatural036
import NaturalFrame036
import ActualFrameSplit036
import SilentSourceParallel036
import FlatActualModelRow036
import SilentTargetParallel036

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

namespace Knot036.Clear
open Knot036.Chart Knot036.Trivial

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


open NativeFiniteJets NativeInvariantSmoothing
local notation "SI" => P038Geometry.originalPhysicalSourceInverse x d n S hS hAb pos anchor hn w.Q hR

open P043NativeChannelCores
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "F0" => (fun j => NativeOrdered 4 0 ((F) j))
local notation "F2" => (fun j => NativeAlternating 4 2 ((F) j))
local notation "F1" => (fun j => NativeOrdered 4 1 ((F) j))
local notation "RT" => _root_.P038.NativeProductTransport.transport (A) F0 F2
  (R₀).toNativeLinearTransport (R₂).toNativeLinearTransport

open P039OriginalChannelDensity
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion



local notation "FrameAt" => fun l : Label (A) =>
  P038Geometry.actualTangentFrameCLE w.Q.D8.metric (patch (A) l)


open Gaussian
local notation "RR" => P038Geometry.actualTangentFrameCLE w.Q.D8.metric
local notation "HH" => P038Geometry.originalHalfDensity x d n S anchor hn w.Q

open P053.DeckReconstruction
local notation "SW" => flat_srcWeight x d n S hS hAb pos anchor hn w hR
local notation "TW" => flat_tgtWeight x d n S hS hAb pos anchor hn w hR
local notation "B" => (Trivial.neutral (N).D28.native)
local notation "R1" => (GG29Construction.orderedData (A) (F) (B) 1).toNativeLinearTransport
local instance (i : (A).Chart) : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩

open scoped Kronecker Matrix
local notation "clr" => Geometry.GG37.nativeColour (A) (F) (B)
local notation "hue" => fun i => fun k => colourMatrix (colourPull ((clr) i) ((B).deck i k))
local notation "angle" => fun i => turnAngle ((A).order i)

private theorem flatAxisTensorAt (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (basis : E ≃ₗᵢ[ℝ] RGB) (deck : E ≃L[ℝ] E) (density : ℝ)
    (read : Plane → Fibre →L[ℝ] NativeOrdered 4 1 E)
    (move : NativeOrdered 4 1 E →L[ℝ] NativeOrdered 4 1 E)
    (weight : FlatOp) (y y' : Plane) (fixed : y' = y)
    (frame : Frame4) (a : ℝ) (ha : axisFrame frame a)
    (δ : TangentMat) (co si : ℝ) (ht : planeMatrix δ = rot co si)
    (columns : ∀ v j, (density • tensorRead basis (read y v)) (frame (unit j)) = readCol j v)
    (forward : ∀ v, read y' v = move (read y (weight v)))
    (slots : ∀ s t : NativeOrdered 4 1 E, t = move s →
      ∀ z : Plane, t (fun _ => δ z) = deck (s (fun _ => z))) :
    fibreMatrix weight = rot co (-si) ⊗ₖ colourMatrix (colourPull basis deck) := by
  refine spin_of_tensor frame a ha δ co si ht weight (colourPull basis deck)
    (fun v => density • tensorRead basis (read y v)) columns ?_
  intro v z
  have h := forward v
  rw [fixed] at h
  exact pull_read basis deck density (read y (weight v)) (read y v) δ (slots _ _ h) z

private theorem flatAxisZerosAt (frame : Frame4) (a : ℝ) (ha : axisFrame frame a) :
    frame (unit 2) 0 = 0 ∧ frame (unit 3) 0 = 0 := by
  constructor
  · rw [ha.2.1]; simp [unit]
  · rw [ha.2.2.1]; simp [unit]

theorem flat_source_at_axis (i : (A).Chart) (k : ZMod ((A).order i)) (hk : k ≠ 0)
    (u : Axis2) (hy : axisBase u ∈ (A).domain i) (a : ℝ)
    (ha : axisFrame ((RR) i (axisBase u)) a) :
    fibreMatrix ((SW) i k (axisBase u)) =
      rot (Real.cos ((angle) i k)) (-Real.sin ((angle) i k)) ⊗ₖ ((hue) i k) := by
  let y := axisBase u
  let δ := turnBy ((A).order i) k
  have he := original_turn x d n S anchor hn w i k hk
  have ht := turn_matrix ((A).order i) k
  have hf : (A).deck i k y = y := (he hy).trans (rot_base δ _ _ ht u)
  have hd : ((A).deckDerivative i k y).toContinuousLinearMap = δ :=
    (GG29Construction.deckDerivative_eq_fderiv (A) i k y hy).trans
      (linear_read_deriv ((A).domain_open i) he hy)
  have slots (s t : (F1) i) (hq : t = (R1).deck i k y s) :=
    k036_call (pull_slots (A) (F) (B)) [i, k, y, hy, s, t, hq, δ, hd]
  k036_bind (flatAxisTensorAt ((F) i))
    from_slots [(clr) i, (B).deck i k, (HH) i y, (SI) i, (R1).deck i k y,
      (SW) i k y, y, (A).deck i k y, hf, (RR) i y, a, ha, δ,
      Real.cos ((angle) i k), Real.sin ((angle) i k), ht,
      physical_const_read x d n S hS hAb pos anchor hn w hR i y hy,
      flat_physical_forward x d n S hS hAb pos anchor hn w hR i k y hy, slots]

include hphi mu in
theorem flat_equal_at_axis (l : Label (A)) (k : ZMod ((A).order (patch (A) l))) (hk : k ≠ 0)
    (u : Axis2) (hy : axisBase u ∈ (A).domain (patch (A) l)) (a : ℝ)
    (ha : axisFrame ((RR) (patch (A) l) (axisBase u)) a) :
    (TW) (patch (A) l) k (axisBase u) = (SW) (patch (A) l) k (axisBase u) := by
  let i := patch (A) l
  let y := axisBase u
  let δ := turnBy ((A).order i) k
  have he := original_turn x d n S anchor hn w i k hk
  have ht := turn_matrix ((A).order i) k
  have hf := rot_base δ _ _ ht u
  have hm := flat_symbol_deck x d n S hS hAb pos anchor hn w hR hphi mu l k δ he
  have hW := flat_source_at_axis x d n S hS hAb pos anchor hn w hR i k hk u hy a ha
  have hz := k036_call (flatAxisZerosAt) [(RR) i y, a, ha]
  k036_bind (same_axis_action)
    from_slots [(RR) i, (SW) i k, (TW) i k, δ, Real.cos ((angle) i k),
      Real.sin ((angle) i k), ht, y, hf, hz.1, hz.2, (hue) i k, hW, hm y hy]

#print axioms flat_source_at_axis
#print axioms flat_equal_at_axis
end Knot036.Clear
end
