import ColourFrames036
import ColourData036
noncomputable section
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
namespace Knot036.Recolour
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24000000
set_option maxRecDepth 14000
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001 SourceActualCapAttachment
open KnotHolonomy.P043OriginalWeight
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure
open ActualReferencePairClosure ActualReferencePairFredholm
open Geometry.GG26CanonicalFibre
open P037SameWitness Geometry.GG41Original Geometry.GG41Product
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037IncomingAuxiliary P037IncomingGeometry
open Knot036.Neck
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261030.ActualRegularUniformPhysicalTailEnergy (actualGeometryConditions_withWeight)
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open P036OriginalTargetDensity
set_option Elab.async false
set_option autoImplicit false
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) (r : ℝ)
  (ρ : Bool → ℝ) (φ : ASDGeometry.Complement S.completion → ℝ)
local notation "W₀" => (withWeight S ρ φ)
local notation "G₀" => (actualGeometryConditions_withWeight S hS ρ φ)
variable (B : GG41OriginalSelection x d n S hn anchor)
  (B' : GG41OriginalSelection x d n W₀ hn anchor)

open P037OriginalFlat P037ActualNative
open P037BandFields
local notation "jV" => InitialFibre x d W₀ G₀ hAb anchor
local notation "pD" => deck x d n S hS hAb pos anchor
local notation "qD" => deck x d n W₀ G₀ hAb pos anchor
local notation "act" => signedTransport x d S hS hAb anchor pD
local notation "act'" => signedTransport x d W₀ G₀ hAb anchor qD
open MeasureTheory Knot036.NativeGraph
open scoped ContDiff

def asPaint (D : OriginalNativeAnalyticChannel.{0,u})
    (B : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint)
    (h0 : ∀ i z a b, D.connection.coefficient i z a b = 0)
    (h1 : ∀ i z a b, D.connection.christoffel i z a b =
      P026LC.nativeLC D.atlas D.metric i z a b) :
    Paint D.metric D.atlasLaws D.colour :=
  ⟨D.adjoint,B,D.connection,D.reference_smooth,D.lc_smooth,D.actual_first_covariant,
   D.ordered,D.alternating2,D.hodge,D.hodgeLaws,h0,h1⟩

theorem reverse_switch (k : ZMod n) (v : jV) :
    (switch x d n S hS hAb anchor ρ φ).symm (act' k v) =
      act k ((switch x d n S hS hAb anchor ρ φ).symm v) := by
  apply (switch x d n S hS hAb anchor ρ φ).injective
  rw [switch_deck,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]

#print axioms asPaint
#print axioms reverse_switch
end Knot036.Recolour
end
