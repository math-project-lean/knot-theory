import K036ScalarGuard
set_option linter.unusedSectionVars false

/- The original cap-field public declarations and every original guard
are retained here before the unchanged whole-target body. Fixed ordinary
scalar suppliers are imported through P043TargetCapFieldLinearity. -/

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
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapTargetLinearity.instNormedAddCommGroupInitialFibre_p043RotationWholeTargetMaps
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapTargetLinearity.instInnerProductSpaceRealInitialFibre_p043RotationWholeTargetMaps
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

/-! Bounded elaboration resource adjustment for the two unchanged literal outgoing scalar proofs.
Strict kernel/trust, imported original suppliers, physical dictionaries and propositions remain fixed. -/
set_option maxHeartbeats 1800000

attribute [local instance] p043LiteralTargetAdd

section

set_option maxHeartbeats 1800000 in
p043_target_literal_observe "whole_target_inferred_private_outgoing_scalar_add"
private def p043TargetWholeOutgoingScalarAddProof
    (s t : (OC).TargetCore) (q : actual962FullPiece x d n) (z : E4) := by
  letI := CS
  have hSum := p043TargetOutgoingScalarPointReadProof
    x d n S hS hAb anchor hn w D26 delta mu pos hR (s+t) q z
  run_tac P043TargetProjectionStages.record "add_hSum" #[`hSum]
  have hs := p043TargetOutgoingScalarPointReadProof
    x d n S hS hAb anchor hn w D26 delta mu pos hR s q z
  have ht := p043TargetOutgoingScalarPointReadProof
    x d n S hS hAb anchor hn w D26 delta mu pos hR t q z
  run_tac P043TargetProjectionStages.record "add_reads" #[`hSum, `hs, `ht]
  have hOriginal := StoredScalarConnection.addRead
    x d n S hS hAb anchor hn w D26 delta mu s t q z
  run_tac P043TargetProjectionStages.record "add_original" #[`hOriginal]
  exact outgoing_scalar_add_from_reads hSum hs ht hOriginal

end

p043_target_literal_observe "whole_target_outgoing_scalar_add_public_exact_alias"
theorem outgoing_scalar_add :
    p043_cap_two_slots_whole_type% (@p043TargetWholeOutgoingScalarAddProof.{u}) :=
  @p043TargetWholeOutgoingScalarAddProof.{u}

p043_target_literal_observe "whole_target_scalar_full_original_api_guard"
run_cmd checkScalarOriginal #[(``p043TargetWholeOutgoingScalarAddProof, ``outgoing_scalar_add, false)]

/- Every original scalar statement is consumed at its complete literal
forall type. In particular the original cap carrier, all weights, source,
scalar field, points, and operation order remain explicit here. -/
p043_target_literal_observe "whole_target_outgoing_scalar_add_literal_full_type"
#check (@outgoing_scalar_add.{u} :
    ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
      (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
      (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
      (w : P037SameWitness.Paired x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)
      (delta mu : ℝ) (pos : PositiveNormalConvention S)
      (hR : ReductionEndCondition S.bundle S.normalReduction)
      (s t : (P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26 delta mu).TargetCore) (q : actual962FullPiece x d n) (z : E4),
      (P043RotationOutgoingPhysicalTargetSource.sourceSection x d n S hS hAb anchor hn w D26 delta mu pos hR (s+t)).scalar q z=
        (P043RotationOutgoingPhysicalTargetSource.sourceSection x d n S hS hAb anchor hn w D26 delta mu pos hR s).scalar q z+
          (P043RotationOutgoingPhysicalTargetSource.sourceSection x d n S hS hAb anchor hn w D26 delta mu pos hR t).scalar q z)

#print axioms p043TargetWholeOutgoingScalarAddProof
#print axioms outgoing_scalar_add
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapTargetLinearity

end
end P043N04CompactTargetAssemblyPart1
