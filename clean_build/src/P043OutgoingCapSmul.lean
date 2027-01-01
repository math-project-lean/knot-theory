import P043CapOutgoingFieldRead

set_option linter.unusedSectionVars false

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
private theorem scaleThroughCore {V W U : Type*}
    [SMul ℝ V] [SMul ℝ W] [SMul ℝ U] (f : V → W) (g : W → U) (c : ℝ) (s : V)
    (h : f (c•s)=c•f s) (k : g (c•f s)=c•g (f s)) :
    g (f (c•s))=c•g (f s) :=
  (congrArg g h).trans k

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local notation "V" => InitialFibre x d S hS hAb anchor
local instance capLinSmulNormed : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance capLinSmulInner : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor
local instance capLinSmulT2 : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cover" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "Cs" => P043OutgoingPhysical.charts x d n hn S anchor w.B hS
local notation "D" => P043OutgoingPhysical.coverData x d n hn S anchor w.B hS
local notation "G" => outgoingCapFiniteDiffeomorph x d S hS anchor hn w.B
local notation "zeroLaw" => P043OutgoingPhysical.base_zero x d n hn S anchor w.B hS
local notation "addLaw" => P043OutgoingPhysical.base_add x d n hn S anchor w.B hS
local notation "orbitLaw" => P043OutgoingPhysical.base_orbit_type x d n hn S anchor w.B hS

variable (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)

theorem outgoing_smul (c : ℝ) (s : QuotientCapCore x d n S hS hAb anchor hn w D26 1)
    (q : actual962FullPiece x d n) (z : E4) :
    (sourceSection x d n S hS hAb anchor hn w D26 pos hR (c•s)).one q z=
      c•(sourceSection x d n S hS hAb anchor hn w D26 pos hR s).one q z := by
  letI := CS
  let hCore := oldCore_smul (r := 1) x d n S hS hAb anchor hn w D26 c s
  let hNative := P043RotationNativeSourceLinearity.one_smul x d S hS hAb anchor (𝓡 4) C cover
    (P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS q) c
    (oldCore (r := 1) x d n S hS hAb anchor hn w D26 s) z
  p053_kernel_application (scaleThroughCore
    (oldCore (r := 1) x d n S hS hAb anchor hn w D26)
    (fun a : P043RotationOutgoingCapSource.CapCore x d n S hS hAb anchor hn w 1 =>
      P043RotationOutgoingCapSource.one x d n S hS hAb anchor hn w a q z)
    c s) [hCore,hNative]

#print axioms outgoing_smul

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapSourceLinearity

end
end SourceAssemblyPart1

