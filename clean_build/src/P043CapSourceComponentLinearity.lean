import P043OutgoingCapAdd
import P043OutgoingCapSmul

set_option maxErrors 1 -- P043_FIRST_ERROR_REPORTING_ONLY

/-! Literal source/inverse helper assembly; original file scopes are isolated below. -/

/-! Original helper P043RotationCapSourceLinearity; exact post-import bytes follow. -/
section SourceAssemblyPart1


/-! Linearity of both literal physical cap SOURCE producers. The outgoing
restriction inverse and finite quotient inverse keep the same native values. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapSourceLinearity
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.NormalizedFamily809
open Geometry.GG26CanonicalFibre GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037OriginalFlat P037ActualNative P043RotationOutgoingPhysicalSource
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "V" => InitialFibre x d S hS hAb anchor
local instance capLinNormed : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance capLinInner : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor
local instance capLinT2 : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn

variable (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)

theorem incoming_add (s t : P043RotationIncomingCapSource.CapCore n x d S hS hAb anchor D26)
    (a : incomingCapBall) (z : E4) :
    P043RotationIncomingCapSource.one n x d S hS hAb anchor D26 (s+t) a z=
      P043RotationIncomingCapSource.one n x d S hS hAb anchor D26 s a z+
      P043RotationIncomingCapSource.one n x d S hS hAb anchor D26 t a z := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.add_apply,P043RotationIncomingCapSource.one_apply]
  exact map_add (initialFrame S hS hAb anchor).symm _ _

theorem incoming_smul (c : ℝ) (s : P043RotationIncomingCapSource.CapCore n x d S hS hAb anchor D26)
    (a : incomingCapBall) (z : E4) :
    P043RotationIncomingCapSource.one n x d S hS hAb anchor D26 (c•s) a z=
      c•P043RotationIncomingCapSource.one n x d S hS hAb anchor D26 s a z := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.smul_apply,P043RotationIncomingCapSource.one_apply]
  exact map_smul (initialFrame S hS hAb anchor).symm c _

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapSourceLinearity

end
end SourceAssemblyPart1

