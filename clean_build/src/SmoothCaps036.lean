import SigmaCap036
import CapColour036
import K036IncomingHom
import K036OutgoingHom
import ChannelLaws036
import SmoothEnds036
import SurfaceRows036
import SurfaceRegion036
import OriginalCycles036
import CokerClosed036
import SigmaInverse036
import NormalLiftRead036
import FilledExact036
import ChannelTest036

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

def frontSmooth : Prop := testSmooth D₁ B₁ (W₁) (Fin 0 → ℝ)
def backSmooth : Prop := testSmooth D₂ B₂ (W₂) (Fin 2 → ℂ)

theorem front_suffices (h : frontSmooth x d n S hS hAb pos anchor hn w) :
    frontTest x d n S hS hAb pos anchor hn w := by
  k036_bind (@smooth_suffices.{0,u,0}) from_slots [D₁,B₁,(W₁),(Fin 0 → ℝ),
    (inferInstance : AddCommGroup (Fin 0 → ℝ)),(inferInstance : Module ℝ (Fin 0 → ℝ)),
    (inferInstance : FiniteDimensional ℝ (Fin 0 → ℝ)),sigma_in x d,
    incoming_laws x d n hn S hS anchor w.B hAb g₀,h]

theorem back_suffices (h : backSmooth x d n S hS hAb pos anchor hn w) :
    backTest x d n S hS hAb pos anchor hn w := by
  k036_bind (@smooth_suffices.{0,u,0}) from_slots [D₂,B₂,(W₂),(Fin 2 → ℂ),
    (inferInstance : AddCommGroup (Fin 2 → ℂ)),(inferInstance : Module ℝ (Fin 2 → ℂ)),
    (inferInstance : FiniteDimensional ℝ (Fin 2 → ℂ)),sigma_out x d n hn,
    outgoing_laws x d n hn S hS anchor w.B hAb g₀,h]

def SmoothCaps : Prop :=
  SourceEndpointContracts.Task0306.Input →
    ∀ (x : TargetSpectralPoint) (n : ℕ), 3 ≤ n → ∀ hn : 0 < n,
      letI : NeZero n := ⟨hn.ne'⟩
      (∃ ell : ℕ, (n : ℝ) * (x.omega : ℝ) = (ell : ℝ)) →
      ∀ (d : SourceWorkingDisk x) (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
        (hS : S.GeometryConditions) (hp : PositiveNormalConvention S)
        (hAb : AbelianBoundary S) (w : Paired x d n S hn 1),
        frontSmooth x d n S hS hAb hp 1 hn w ∧ backSmooth x d n S hS hAb hp 1 hn w

#print axioms frontSmooth
#print axioms backSmooth
#print axioms front_suffices
#print axioms back_suffices
#print axioms SmoothCaps
end Knot036.Tail
end
