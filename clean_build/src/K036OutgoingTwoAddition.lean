import K036TargetTwoSyntax
set_option linter.unusedSectionVars false
set_option maxErrors 1

/-! Preserved helper module: P043RotationCapTargetLinearity. -/
section P043N04CompactTargetAssemblyPart1


/-! Linearity of both literal physical cap SOURCE producers. The outgoing
restriction inverse and finite quotient inverse keep the same native values. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapTargetLinearity
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.NormalizedFamily809
open Geometry.GG26CanonicalFibre GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037OriginalFlat P037ActualNative P043RotationOutgoingPhysicalSource
private theorem outgoing_scalar_add_from_reads {α : Type*} [Add α]
    {a a' b b' c c' : α} (ha : a=a') (hb : b=b') (hc : c=c')
    (h : a'=b'+c') : a=b+c :=
  ha.trans (h.trans (congrArg₂ (fun x y : α => x+y) hb hc).symm)

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local notation "V" => InitialFibre x d S hS hAb anchor
p043_target_literal_observe "whole_target_original_local_instance_001"
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapTargetLinearity.instNormedAddCommGroupInitialFibre_p043RotationWholeTargetMaps
p043_target_literal_observe "whole_target_original_local_instance_002"
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapTargetLinearity.instInnerProductSpaceRealInitialFibre_p043RotationWholeTargetMaps
p043_target_literal_observe "whole_target_original_local_instance_003"
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapTargetLinearity.instT2SpaceActualOutgoingAuxiliaryNativeCap_p043RotationWholeTargetMaps
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cover" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "Cs" => P043OutgoingPhysical.charts x d n hn S anchor w.B hS
local notation "D" => P043OutgoingPhysical.coverData x d n hn S anchor w.B hS
local notation "G" => outgoingCapFiniteDiffeomorph x d S hS anchor hn w.B
local notation "zeroLaw" => P043OutgoingPhysical.base_zero x d n hn S anchor w.B hS
local notation "addLaw" => P043OutgoingPhysical.base_add x d n hn S anchor w.B hS
local notation "orbitLaw" => P043OutgoingPhysical.base_orbit_type x d n hn S anchor w.B hS

variable (delta mu : ℝ)
local notation "OC" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26 delta mu
local notation "IC" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor w.B D26 delta mu
local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS
local notation "OldScalarCore" =>
  P043RotationOutgoingPhysicalSource.QuotientCapCore x d n S hS hAb anchor hn w D26 0

/-! The four orderedTwo/oldTwo linearity declarations are imported from
P043TargetLiteralTwoLinearity with their original public names and types. -/

variable (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
local notation "os" s => P043RotationOutgoingPhysicalTargetSource.sourceSection
  x d n S hS hAb anchor hn w D26 delta mu pos hR s
local notation "is" s => P043RotationIncomingTargetSource.sourceSection
  n x d S hS hAb anchor hn w pos hR D26 delta mu s

set_option maxHeartbeats 3600000

p043_target_literal_observe "whole_target_original_line_139_outgoing_two_add"
theorem outgoing_two_add (s t : (OC).TargetCore) (q : actual962FullPiece x d n) (z : E4) :
    (os (s+t)).two q z=(os s).two q z+(os t).two q z := by
  letI := CS
  apply ContinuousAlternatingMap.ext
  intro v
  have hSum := p043_whole_two_original_read% "add_sum" (s+t)
  have hs := p043_whole_two_original_read% "add_s" s
  have ht := p043_whole_two_original_read% "add_t" t
  have hOld := p043_whole_original_old_two_add%
  have hTransport := congrArg
    (fun a : P043RotationOutgoingCapSource.CapCore x d n S hS hAb anchor hn w 2 =>
      P043RotationOutgoingTensorSource.ordered x d n S hS hAb anchor hn w a q z v) hOld
  have hNative := congrArg (fun T : NativeOrdered 4 2 AdjointModel => T v)
    (p043_whole_original_ordered_add%)
  have hOriginal := hTransport.trans hNative
  exact outgoing_scalar_add_from_reads hSum hs ht hOriginal

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapTargetLinearity

end
end P043N04CompactTargetAssemblyPart1

