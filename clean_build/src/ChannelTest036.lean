import NativeHeights036
import MinusSwitch036
import PlusSwitch036
import EndSpecial036
import K036IncomingHom
import K036OutgoingHom
import FullGreen036
import ScalarCohomology036
import SurfaceRows036
import SurfaceRegion036
import OriginalCycles036
import CokerClosed036
import SigmaInverse036
import NormalLiftRead036
import FixedData036
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12500
set_option synthInstance.maxHeartbeats 440000
set_option maxHeartbeats 5400000
set_option linter.unusedSectionVars false
open Set Function Manifold
set_option linter.style.haveILetI false
open scoped Topology Manifold ContDiff
namespace Knot036.Tail
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativePositiveWeights P037OriginalFlat P037ActualNative P037NativeAtlas P043N01
open P037IncomingAuxiliary P037IncomingGeometry P037IncomingShort P037Postings
open Geometry.GG26CanonicalFibre Geometry.GG41Original Geometry.GG41Product
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary P036OriginalTargetDensity
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingUnknotCollar001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open Knot036.Neck P037SameWitness
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) (w : Paired x d n S hn anchor)

local notation "g₀" => deck x d n S hS hAb pos anchor
local notation "D₁" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor w.B g₀ 0 (-0)
local notation "B₁" => P043IncomingPhysicalChannel.coefficientLaws x d n hn S hS hAb anchor w.B g₀ 0 (-0)
local notation "D₂" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B g₀ 0 (-0)
local notation "B₂" => P043OutgoingPhysical.coefficientLaws x d n hn S hS hAb anchor w.B g₀ 0 (-0)
local notation "W₁" => fun t : ℝ => P043IncomingPhysicalWeight.weight x d n hn S anchor w.B t (-t)
local notation "W₂" => fun t : ℝ => P043OutgoingPhysical.weight x d n hn S anchor w.B hS t (-t)
def frontTest : Prop := testEnd D₁ B₁ (W₁) (Fin 0 → ℝ)
def backTest : Prop := testEnd D₂ B₂ (W₂) (Fin 2 → ℂ)

local notation "inT" => frontTest x d n S hS hAb pos anchor hn w
local notation "outT" => backTest x d n S hS hAb pos anchor hn w

theorem front_index (h : inT) :
    hasIndex D₁ B₁ (W₁) 0 := by
  k036_bind (@rankNil.{0,u,0}) from_slots [D₁, B₁, (W₁), (ActualIncomingNativeCap x d),
    (inferInstance : TopologicalSpace (ActualIncomingNativeCap x d)),
    (physicalProjection x d n), (endHeight x d), (onto_in x d n), (endHeight_sublevel_compact x d 0),
    (in_continuous x d n hn S anchor w.B), (in_exp x d n hn S anchor w.B), h]

theorem back_index (h : outT) :
    hasIndex D₂ B₂ (W₂) (-4) := by
  k036_bind (@rankCplx.{0,u,0}) from_slots [D₂, B₂, (W₂), (ActualOutgoingAuxiliaryNativeCap x d n hn),
    (inferInstance : TopologicalSpace (ActualOutgoingAuxiliaryNativeCap x d n hn)),
    (outgoingNativeToPhysical x d n hn), (actualOutgoingNativeEndHeight x d n hn),
    (outgoingNativeToPhysical_surjective x d n hn),
    (actualOutgoingNativeEndHeight_sublevel_compact x d n hn 0),
    (out_continuous x d n hn S hS anchor w.B), (out_exp x d n hn S hS anchor w.B), h]

open NativePositiveWeights P053N12OriginalChannelDifferential
universe v
theorem combine_indices (D E : OriginalNativeAnalyticChannel.{0,v})
    (L : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint)
    (K : NativeAdjointLaws E.atlas E.atlasLaws E.colour E.adjoint)
    (u : ℝ → BaseWeight D.atlas) (v : ℝ → BaseWeight E.atlas)
    (h : hasIndex D L u 0) (g : hasIndex E K v (-4)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (δ : Bool → ℝ), (∀ i, 0 < δ i ∧ δ i < ε) →
      (weighted D L u (δ false)).D.IsFredholm → (weighted E K v (δ true)).D.IsFredholm →
      (weighted D L u (δ false)).D.index + (weighted E K v (δ true)).D.index = -4 := by
  obtain ⟨a,ha,qa⟩ := h
  obtain ⟨b,hb,qb⟩ := g
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro δ hd hf hg
  have ra := qa _ (hd false).1 (lt_of_lt_of_le (hd false).2 (min_le_left ..)) hf
  have rb := qb _ (hd true).1 (lt_of_lt_of_le (hd true).2 (min_le_right ..)) hg
  exact (congrArg₂ (· + ·) ra rb).trans (zero_add _)

theorem pair_index (h : inT) (g : outT) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (δ : Bool → ℝ), (∀ i, 0 < δ i ∧ δ i < ε) →
      fixedTest x d n S hS hAb pos anchor hn w δ := by
  k036_bind (@combine_indices.{u}) from_slots [D₁, D₂, B₁, B₂, (W₁), (W₂),
    (front_index x d n S hS hAb pos anchor hn w h),
    (back_index x d n S hS hAb pos anchor hn w g)]

def BothEnds : Prop :=
  SourceEndpointContracts.Task0306.Input →
    ∀ (x : TargetSpectralPoint) (n : ℕ), 3 ≤ n → ∀ hn : 0 < n,
      letI : NeZero n := ⟨hn.ne'⟩
      (∃ ell : ℕ, (n : ℝ) * (x.omega : ℝ) = (ell : ℝ)) →
      ∀ (d : SourceWorkingDisk x) (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
        (hS : S.GeometryConditions) (hp : PositiveNormalConvention S)
        (hAb : AbelianBoundary S) (w : Paired x d n S hn 1),
        frontTest x d n S hS hAb hp 1 hn w ∧ backTest x d n S hS hAb hp 1 hn w

#print axioms frontTest
#print axioms backTest
#print axioms front_index
#print axioms back_index
#print axioms combine_indices
#print axioms pair_index
#print axioms BothEnds
end Knot036.Tail
end
