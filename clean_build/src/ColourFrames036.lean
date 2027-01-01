import PostedInputs
import ProjectionMove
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
local notation "iV" => InitialFibre x d S hS hAb anchor
local notation "jV" => InitialFibre x d W₀ G₀ hAb anchor
local notation "pD" => deck x d n S hS hAb pos anchor
local notation "qD" => deck x d n W₀ G₀ hAb pos anchor
local notation "act" => signedTransport x d S hS hAb anchor pD
local notation "act'" => signedTransport x d W₀ G₀ hAb anchor qD

def switch : iV ≃ₗᵢ[ℝ] jV :=
  (initialFrame S hS hAb anchor).symm.trans (initialFrame W₀ G₀ hAb anchor)

theorem switch_deck (k : ZMod n) (v : iV) :
    switch x d n S hS hAb anchor ρ φ (act k v) =
      act' k (switch x d n S hS hAb anchor ρ φ v) := by
  let a := initialFrame S hS hAb anchor
  let b := initialFrame W₀ G₀ hAb anchor
  let R := Geometry.GG26.originalFiniteIsometry S.bundle
    (S.atlas.charts (Geometry.GG21PositiveAxisPoint.positiveAxisSurface anchor)) k
  change b (a.symm (a (R (a.symm v)))) = b (R (b.symm (b (a.symm v))))
  rw [a.symm_apply_apply,b.symm_apply_apply]

theorem star_switch {U T : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    (g : E4 →L[ℝ] E4 →L[ℝ] ℝ) (J : U ≃ₗᵢ[ℝ] T) (a : NativeAlternating 4 2 U) :
    P039CalibratedHodge.starOperator nativeBasis T g
      (P030GG42Retained.alternatingPullbackEquiv 2 (ContinuousLinearEquiv.refl ℝ E4) J a) =
    P030GG42Retained.alternatingPullbackEquiv 2 (ContinuousLinearEquiv.refl ℝ E4) J
      (P039CalibratedHodge.starOperator nativeBasis U g a) := by
  rw [P039CalibratedHodge.starOperator_actual, P039CalibratedHodge.starOperator_actual]
  exact Cutoff.calibrated_copy g g (ContinuousLinearEquiv.refl ℝ E4) J
    (by change (0:ℝ) < LinearMap.det (LinearMap.id : E4 →ₗ[ℝ] E4); simp) (fun _ _ => rfl) a

#print axioms switch
#print axioms switch_deck
#print axioms star_switch
end Knot036.Recolour
end
