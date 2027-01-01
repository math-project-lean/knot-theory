import P053E29OriginalOutgoingPhysicalAtlas
import P037OutgoingNativeCapArrow

/-! The actual outgoing normalized parameter in the unchanged auxiliary
native cap. Every original outgoing arrow is read through the existing
full-axis finite deck germ. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 240000
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingCapParameter
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceOpenCollarGluing SourceActualCapInteriorModel SourceActualCapInteriorMembership
open SourceCapFilledDeckSmooth SourceActualCapPositiveDeck SourceCapFullDiskTransition
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry1002
open Geometry.GG25Canonical Geometry.GG41Original
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037OriginalFlat P037ActualNative P037OutgoingOriginalCap P037NativeCapArrows
open P026FullBundle

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions) [NeZero n]
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "U" => nativeAuxCapInterior x d n
local notation "L" => leftInclusion (outgoingActualNativeOverlap x d n hn)
local notation "F" => outgoingCapFiniteDiffeomorph x d S hS anchor hn B
local notation "C" => P037OutgoingCalibration.actualCharts x d n hn S anchor B hS
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local instance : TopologicalSpace
    (SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

def parameter (q : actual962FullPiece x d n) :
    letI := CS
    PartialDiffeomorph (𝓡 4) (𝓡 4) E4 N ∞ := by
  letI := CS
  exact (toRawCoordinates x d n hn S q).toDiffeomorph.toPartialDiffeomorph.trans
    (C (.inl (capIndex x d n q))).symm

theorem parameter_source (q : actual962FullPiece x d n) (z : E4)
    (hz : z∈(outgoing809NormalizedChart x d n S hn q).domain) :
    letI := CS
    z∈(parameter x d n hn S anchor B hS q).source := by
  letI := CS
  change z∈univ ∧ toRawCoordinates x d n hn S q z∈
    (P037OutgoingAtlas.capChart x d n hn (capIndex x d n q)).target
  exact ⟨mem_univ _,normalized_mem_cap_target x d n hn S q z hz⟩

theorem parameter_value (q : actual962FullPiece x d n) (z : E4) :
    letI := CS
    parameter x d n hn S anchor B hS q z = L (outgoingParameter x d n hn S q z) := by
  letI := CS
  rfl

theorem capIterate_val (r : ℕ) (a : U) :
    (P037OutgoingCapDeck.capIterate x d n r a).val =
      (capFilledPositiveDeck x d n)^[r] a.val := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change (((outgoingActualPositiveDeckInterior x d n)^[r+1]) a).val = _
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change capFilledPositiveDeck x d n
      (P037OutgoingCapDeck.capIterate x d n r a).val = _
    rw [ih]

theorem finite_cap_posting_nat (r : ℕ) (a : U) :
    letI := CS
    F (r : ZMod n) (L a) = L (P037OutgoingCapDeck.capIterate x d n r a) := by
  letI := CS
  have hc : Semiconj L (outgoingActualPositiveDeckInterior x d n)
      (outgoingActualPositiveDeckHomeomorph x d n hn) :=
    fun b => (outgoingActualPositiveDeck_on_left x d n hn b).symm
  change nativeIterateHomeomorph (outgoingActualPositiveDeckHomeomorph x d n hn)
    (r : ZMod n).val (L a) = _
  rw [nativeIterateHomeomorph_apply, ZMod.val_natCast]
  have hp : Function.IsPeriodicPt
      (outgoingActualPositiveDeckHomeomorph x d n hn : N→N) n (L a) :=
    outgoingActualPositiveDeck_iterate_period x d n hn (L a)
  rw [hp.iterate_mod_apply, ←hc.iterate_right r a]
  rfl

theorem arrow_germ (beta : ℝ) (q r : actual962FullPiece x d n)
    (A : Arrow x d n S hn beta (Sum.inl q) (Sum.inl r))
    (z : E4) (hz : z∈A.base.source) :
    letI := CS
    (fun y => parameter x d n hn S anchor B hS r (A.base y)) =ᶠ[𝓝 z]
      (fun y => F (A.outgoing.index z) (parameter x d n hn S anchor B hS q y)) := by
  letI := CS
  filter_upwards [A.base.open_source.mem_nhds hz, A.outgoing.exponent_spec z hz] with y hy he
  have hq := A.source hy
  have hr := A.target (A.base.map_source hy)
  rw [parameter_value, parameter_value]
  change L (outgoingParameter x d n hn S r (A.base y)) =
    F (A.outgoing.exponent z : ZMod n) (L (outgoingParameter x d n hn S q y))
  rw [finite_cap_posting_nat]
  apply congrArg L
  apply Subtype.ext
  rw [capIterate_val, outgoingParameter_physical x d n hn S r _ hr,
    outgoingParameter_physical x d n hn S q y hq]
  exact he

#print axioms parameter
#print axioms arrow_germ
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingCapParameter
end
