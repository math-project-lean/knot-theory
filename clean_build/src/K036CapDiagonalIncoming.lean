import P053KernelApplication
import K036CapColumns
import K036LocalPhysicalSquare
import K036CapSourceOriginalRead
import K036IncomingCapSquare
import K036OutgoingCapSquare
set_option linter.unusedSectionVars false

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

section K036ReusedSlice0
section P043SourceWholeInverseAssemblyPart1


/-! Literal source/inverse helper assembly; original file scopes are isolated below. -/

/-! Original helper P043RotationCapDiagonals; exact post-import bytes follow. -/
section SourceAssemblyPart1

/-! Both complete physical cap diagonal identities of the original source
rotation. The other cap's compact contribution is already zero in the
literal own-cap reading of the full compact core. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapDiagonals
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open Geometry.GG02 Geometry.GG26CanonicalFibre Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary
open P037OriginalFlat P037ActualNative P037IncomingGeometry P043RotationNativeCoordinates
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor) (di mi dout mout : ℝ)
local notation "Qi" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor w.B D26 di mi
local notation "Qo" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26 dout mout
local notation "compact" => P043RotationCompactCaps.core x d n S hS hAb anchor hn w pos hR D26
local notation "TCi" => P043CoreCapCylinderPhysicalSource.Incoming.toCap x d n hn S hS hAb anchor w.B D26 di mi di mi
local notation "TZi" => P043CoreCapCylinderPhysicalSource.Incoming.toCylinder x d n hn S hS hAb anchor w.B D26 di mi di mi
local notation "TCo" => P043CoreCapCylinderPhysicalSource.Outgoing.toCap x d n hn S hS hAb anchor w.B D26 dout mout dout mout
local notation "TZo" => P043CoreCapCylinderPhysicalSource.Outgoing.toCylinder x d n hn S hS hAb anchor w.B D26 dout mout dout mout

theorem incoming (si : (Qi).SourceCore) (so : (Qo).SourceCore) (a : incomingCapBall) :
    (show (Qi).SourceCore from
      P043RotationCompactToIncoming.core x d n S hS hAb anchor hn w pos hR D26 (compact si so) a) +
      TCi (TZi si)=si := by
  letI := P037IncomingShort.chartedSpace x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
  apply NativeCompactCore.ext
  intro i z
  cases i
  apply ContinuousMultilinearMap.ext
  intro v
  letI : NormedAddCommGroup (InitialFibre x d S hS hAb anchor) :=
    P043InitialFibreInstances.normed x d S hS hAb anchor
  letI : InnerProductSpace ℝ (InitialFibre x d S hS hAb anchor) :=
    P043InitialFibreInstances.inner x d S hS hAb anchor
  let addInFibre : InitialFibre x d S hS hAb anchor → InitialFibre x d S hS hAb anchor →
      InitialFibre x d S hS hAb anchor :=
    @HAdd.hAdd (InitialFibre x d S hS hAb anchor) (InitialFibre x d S hS hAb anchor)
      (InitialFibre x d S hS hAb anchor) inferInstance
  let fromCompact : InitialFibre x d S hS hAb anchor :=
    (P043RotationCompactToIncoming.core x d n S hS hAb anchor hn w pos hR D26
      (compact si so) a).val () z v
  let fromCylinder : InitialFibre x d S hS hAb anchor := (TCi (TZi si)).val () z v
  let value : InitialFibre x d S hS hAb anchor := si.val () z v
  change addInFibre fromCompact fromCylinder = value
  let point := (radialDiffeomorph x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le).symm z
  let weightF := P043RotationIncomingCapCutoff.f x d n S hn anchor w.B point
  let weightG := P043RotationIncomingCapCutoff.g x d n S hn anchor w.B point
  have hCompact : fromCompact=weightG^2 • value :=
    P043RotationCompactCapsRoundtrip.incoming_square
      x d n S hS hAb anchor hn w pos hR D26 si so a z v
  have hCylinder : fromCylinder=weightF^2 • value :=
    P043CoreCapCylinderRoundtrip.Incoming.cap_roundtrip_field
      x d n hn S hS hAb anchor w.B D26 di mi di mi si z v
  have hCircle : weightG^2+weightF^2=1 :=
    (add_comm (weightG^2) (weightF^2)).trans
      (P043RotationIncomingCapCutoff.circle x d n S hn anchor w.B point)
  have hWeights : weightG^2 • value+weightF^2 • value=value :=
    (add_smul (weightG^2) (weightF^2) value).symm.trans
      ((congrArg (fun r : ℝ => r • value) hCircle).trans (one_smul ℝ value))
  exact (congrArg₂ addInFibre hCompact hCylinder).trans hWeights

#print axioms incoming
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapDiagonals

end
end SourceAssemblyPart1

end P043SourceWholeInverseAssemblyPart1
end K036ReusedSlice0
