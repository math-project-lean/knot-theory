import P053KernelApplication
import P043TargetScalarConnectionChecks

set_option linter.unusedSectionVars false
section P043FixedTargetScalarConnectionSuppliers
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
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
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local notation "V" => InitialFibre x d S hS hAb anchor
p043_target_literal_observe "whole_target_original_local_instance_001"
local instance : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
p043_target_literal_observe "whole_target_original_local_instance_002"
local instance : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor
p043_target_literal_observe "whole_target_original_local_instance_003"
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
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


/-- The ordinary componentwise target addition, fixed before specialising the atlas. -/
private def originalTargetAdd (chan : P036OriginalTargetDensity.OriginalNativeAnalyticChannel) :
    Add chan.TargetCore := inferInstance

set_option maxHeartbeats 2200000 in
local instance p043LiteralTargetAdd :
    Add (P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26 delta mu).TargetCore :=
  originalTargetAdd (P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26 delta mu)

namespace StoredScalarConnection
set_option maxHeartbeats 1800000

/- The complete original input and dictionary are read from the qualified
scalar supplier. This is an ordinary, separately kernel-checked rfl theorem. -/
p043_target_literal_observe "fixed_target_add_projection"
private theorem p043FixedOriginalAddProjection
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
    (w : P037SameWitness.Paired x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)
    (delta mu : ℝ)
    (s t : (P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26 delta mu).TargetCore) (q : actual962FullPiece x d n) (z : E4) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
    p043_target_stored_projection%
      (P043TargetOriginalScalarLinearity.old_scalar_add
        x d n S hS hAb anchor hn w D26 s.1 t.1 q z) at ((s+t).1) := by
  p053_kernel_application (Eq.refl ((s+t).1)) []

/- The projected original read is proved in a separate ordinary declaration.
The consumer imports the public theorem alias below, never this private name. -/
p043_target_literal_observe "fixed_target_add_read_private"
private def p043FixedOriginalAddReadProof
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
    (w : P037SameWitness.Paired x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)
    (delta mu : ℝ)
    (s t : (P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26 delta mu).TargetCore) (q : actual962FullPiece x d n) (z : E4) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
  have hLinearity := P043TargetOriginalScalarLinearity.old_scalar_add
    x d n S hS hAb anchor hn w D26 s.1 t.1 q z
  run_tac P043TargetProjectionStages.record "fixed_add_linearity" #[`hLinearity]
  have hProjection := p043FixedOriginalAddProjection
    x d n S hS hAb anchor hn w D26 delta mu s t q z
  run_tac P043TargetProjectionStages.record "fixed_add_projection" #[`hProjection]
  have hProjectionRead := congrArg (p043_target_stored_read_map% hLinearity) hProjection
  run_tac P043TargetProjectionStages.record "fixed_add_projection_read" #[`hProjectionRead, `hLinearity]
  run_tac P043TargetStoredReadProjection.assertExactMiddle "add" `hProjectionRead `hLinearity
  have hOriginal := hProjectionRead.trans hLinearity
  run_tac P043TargetProjectionStages.record "fixed_add_original" #[`hOriginal]
  exact hOriginal

p043_target_literal_observe "fixed_target_add_read_public_alias"
theorem addRead : p043_cap_two_slots_whole_type% (@p043FixedOriginalAddReadProof.{u}) :=
  @p043FixedOriginalAddReadProof.{u}

/- The supplier exports only ordinary theorem aliases. The consumer's
unchanged full19 and literal original contracts remain mandatory downstream. -/
p043_target_literal_observe "fixed_target_supplier_alias_layout_guard"
run_cmd P043TargetStoredReadProjection.guardScalarAliases #[
  (``p043FixedOriginalAddReadProof, ``addRead, false)]

#print axioms p043FixedOriginalAddProjection
#print axioms p043FixedOriginalAddReadProof
#print axioms addRead

end StoredScalarConnection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapTargetLinearity
end
end P043FixedTargetScalarConnectionSuppliers

