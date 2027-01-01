import SilentPhysicalNatural036
import NaturalFrame036
import SilentSourceParallel036
import FlatActualModelRow036
import ActualFreeze
import SilentActualTravel036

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

local notation "L" => flat_chartOp x d n S hS hAb pos anchor hn w hR
local notation "grid" => flat_actual_row x d n S hS hAb pos anchor hn w hR hphi mu


local notation "FrameAt" => fun l : Label (A) =>
  P038Geometry.actualTangentFrameCLE w.Q.D8.metric (patch (A) l)


open Gaussian
local notation "RR" => P038Geometry.actualTangentFrameCLE w.Q.D8.metric
local notation "GG" => P026LC.nativeLC (A) (g)
local notation "HH" => P038Geometry.originalHalfDensity x d n S anchor hn w.Q
local notation "KK" => (fun _ : (A).Chart => (0 : Connection RGB))
local notation "ZP" => fun i => frameSymbol primary (frameMap ((RR) i))
local notation "ZC" => fun i => srcConn ((RR) i) ((GG) i) ((HH) i) ((KK) i)
local notation "ZD" => fun i => tgtConn ((RR) i) ((GG) i) ((HH) i) ((KK) i)

open P053.DeckReconstruction
local notation "SW" => flat_srcWeight x d n S hS hAb pos anchor hn w hR
local notation "TW" => flat_tgtWeight x d n S hS hAb pos anchor hn w hR
local notation "B" => (Trivial.neutral (N).D28.native)
local instance (i : (A).Chart) : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩

private theorem flat_symbol_of_row_naturality {W : Set Plane} (hu : IsOpen W)
    {e : Plane → Plane} {δ : TangentMat} (hd : EqOn e δ W) (hm : MapsTo δ W W)
    (J Z : ZeroMatrix) (a p : FirstMatrix) (b : ZeroMatrix)
    (op : (Plane → Fibre) → Plane → Fibre)
    (hh : ContDiffOn ℝ ∞ J W) (he : ContDiffOn ℝ ∞ e W) (hm₀ : MapsTo e W W)
    (hop : ∀ f : Plane → Fibre, ContDiffOn ℝ ∞ f W → ∀ z ∈ W, op f z = operate a b f z)
    (hnat : ∀ f : Plane → Fibre, ContDiffOn ℝ ∞ f W → ∀ z ∈ W,
      op (fun y => J y (f (e y))) z = Z z (op f (e z)))
    (ha : ∀ j, EqOn (a j) (p j) W) :
    ∀ z ∈ W, ∀ t : Fin 4, (∑ j : Fin 4, δ (unit j) t • p j z) * J z =
      Z z * p t (δ z) := by
  have hn₀ : ∀ f : Plane → Fibre, ContDiffOn ℝ ∞ f W → ∀ z ∈ W,
      operate a b (fun y => J y (f (δ y))) z = Z z (operate a b f (δ z)) := by
    apply linear_natural hu hd
    intro f hf z hz
    have hf' : ContDiffOn ℝ ∞ (fun y => J y (f (e y))) W :=
      hh.clm_apply (hf.comp he hm₀)
    exact (hop _ hf' z hz).symm.trans ((hnat f hf z hz).trans
      (congrArg (Z z) (hop f hf (e z) (hm₀ hz))))
  have eq₁ := symbol_covariant hu δ J Z a b hh hn₀
  intro z hz t
  have hs : (∑ j : Fin 4, δ (unit j) t • p j z) = ∑ j : Fin 4, δ (unit j) t • a j z :=
    Finset.sum_congr rfl fun j _ => congrArg (fun q : FlatOp => δ (unit j) t • q) (ha j hz).symm
  exact (congrArg (fun q : FlatOp => q * J z) hs).trans
    ((eq₁ z hz t).trans (congrArg (fun q : FlatOp => Z z * q) (ha t (hm hz))))

include hphi mu in
theorem flat_symbol_deck (l : Label (A)) (k : ZMod ((A).order (patch (A) l)))
    (δ : TangentMat) (hd : EqOn ((A).deck (patch (A) l) k) δ ((A).domain (patch (A) l))) :
    let i := patch (A) l
    ∀ z ∈ (A).domain i, ∀ t : Fin 4, (∑ j : Fin 4, δ (unit j) t • (ZP) i j z) * (SW) i k z =
      (TW) i k z * (ZP) i t (δ z) := by
  let i := patch (A) l
  let r := (grid) (l,0)
  let H₀ := (SW) i k
  let U := (A).domain i
  have hh := flat_srcWeight_smooth x d n S hS hAb pos anchor hn w hR i k
  have hm : MapsTo δ U U := by
    intro z hz
    exact (congrArg (· ∈ U) (hd hz)).mp ((A).deck_mem i k z hz)
  have hm₀ : MapsTo ((A).deck i k) U U := fun z hz => (A).deck_mem i k z hz
  have hop : ∀ f : Plane → Fibre, ContDiffOn ℝ ∞ f U → ∀ z ∈ U,
      (L) i f z = operate r.A r.B f z := by
    k036_done flat_actual_row_op x d n S hS hAb pos anchor hn w hR hphi mu (l,0)
  have ht := flat_chart_natural x d n S hS hAb pos anchor hn w hR hphi mu i k
  have hN := (actual_freeze x d n S hS hAb pos anchor hn w hR hphi mu (l,0)).2.2
  have ha : ∀ j, EqOn (r.A j) ((ZP) i j) U := by
    k036_done frozen_agrees (W := U) (R := (RR) i) (a := r.A) hN
  k036_bind (flat_symbol_of_row_naturality ((A).domain_open i) hd hm H₀ ((TW) i k)
    r.A ((ZP) i) r.B ((L) i)) from_slots [hh, (A).deck_smooth i k, hm₀, hop, ht, ha]

include hphi mu in
theorem flat_target_parallel (l : Label (A)) (k : ZMod ((A).order (patch (A) l)))
    (δ : TangentMat) (hd : EqOn ((A).deck (patch (A) l) k) δ ((A).domain (patch (A) l))) :
    let i := patch (A) l
    deckParallel ((A).domain i) δ ((ZD) i) ((TW) i k) := by
  let i := patch (A) l
  let U := (A).domain i
  let r := (grid) (l,0)
  have hs := flat_source_parallel x d n S hS hAb pos anchor hn w hR hphi mu i k
  have hs' := linear_read_parallel ((A).domain_open i) hd hs
  have hh := flat_srcWeight_smooth x d n S hS hAb pos anchor hn w hR i k
  have hz := flat_tgtWeight_smooth x d n S hS hAb pos anchor hn w hR i k
  have hm : MapsTo δ U U := by
    intro z hy
    exact (congrArg (· ∈ U) (hd hy)).mp ((A).deck_mem i k z hy)
  have he := flat_symbol_deck x d n S hS hAb pos anchor hn w hR hphi mu l k δ hd
  have hg : ∀ z ∈ U, ∀ v u, δ ((GG) i z v u) = (GG) i (δ z) (δ v) (δ u) := by
    k036_done linear_read_connection ((A).domain_open i) hd ((GG) i)
      (P026LC.nativeLC_deck (A) w.Q.D7.laws (g) i k)
  have hN := (actual_freeze x d n S hS hAb pos anchor hn w hR hphi mu (l,0)).2.2
  have ha : ∀ j, EqOn (r.A j) ((ZP) i j) U := by
    k036_done frozen_agrees (W := U) (R := (RR) i) (a := r.A) hN
  have hcancel : ∀ z ∈ U, ∀ L₀ : FlatOp, (∀ j, L₀ * (ZP) i j z = 0) → L₀ = 0 := by
    intro z hy L₀ hL
    exact cancel_primary ((RR) i z) r.A z (hN z hy) L₀
      (fun j => (congrArg (fun q : FlatOp => L₀ * q) (ha j hy)).trans (hL j))
  have hF := actual_frames x d n S anchor hn w i
  have hk := (silent_good ((A).domain i)).1
  have hM := hF.moving hk
  k036_bind (parallel_target_of_symbol ((A).domain_open i) δ hm ((ZC) i) ((ZD) i)
    ((SW) i k) ((TW) i k) ((ZP) i) ((GG) i) (frame_symbol_smooth hM.frame primary))
    from_slots [hh, hz, hs', hM.parallel, hg, he, hcancel]

#print axioms flat_symbol_deck
#print axioms flat_target_parallel
end Knot036.Clear
end
