import P053KernelApplication
import K036OutgoingScalarPoint
import P043TargetScalarAction
set_option linter.unusedSectionVars false

set_option maxErrors 1

section P043N04CompactTargetAssemblyPart1

/-! Linearity of both literal physical cap SOURCE producers. The outgoing
restriction inverse and finite quotient inverse keep the same native values. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 600000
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

private theorem alternating_smul_of_reads
    {fibreDomain fibreRange : Type*} [NormedAddCommGroup fibreDomain] [NormedSpace ℝ fibreDomain]
    [NormedAddCommGroup fibreRange] [NormedSpace ℝ fibreRange]
    (F : fibreDomain ≃ₗᵢ[ℝ] fibreRange) (c : ℝ)
    {s u : E4 [⋀^Fin 2]→L[ℝ]fibreDomain} {S U : E4 [⋀^Fin 2]→L[ℝ]fibreRange}
    (hu : u = c • s)
    (hS : ∀ v, S v = F (s v)) (hU : ∀ v, U v = F (u v)) :
    U = c • S := by
  apply ContinuousAlternatingMap.ext
  intro v
  calc
    U v = F (u v) := hU v
    _ = F ((c • s) v) := congrArg (fun Q : E4 [⋀^Fin 2]→L[ℝ]fibreDomain => F (Q v)) hu
    _ = F (c • s v) := congrArg F
      (ContinuousAlternatingMap.smul_apply
        (M := E4) («N» := fibreDomain) (ι := Fin 2) (R' := ℝ) (A := ℝ) s c v)
    _ = c • F (s v) := LinearIsometryEquiv.map_smul (e := F) c (s v)
    _ = c • S v := congrArg (fun q : fibreRange => c • q) (hS v).symm
    _ = (c • S) v := (ContinuousAlternatingMap.smul_apply
      (M := E4) («N» := fibreRange) (ι := Fin 2) (R' := ℝ) (A := ℝ) S c v).symm

section P043WholeIncomingOriginalScalarCp638

private def inTargetScalar (chan : P036OriginalTargetDensity.OriginalNativeAnalyticChannel) :
    SMul ℝ chan.TargetCore := inferInstance

set_option maxHeartbeats 2200000 in
/-- Product scalar action on the two original target submodules. -/
abbrev p043WholeIncomingOriginalTargetSMulCp638 : SMul ℝ (IC).TargetCore :=
  inTargetScalar (IC)

attribute [local instance] p043WholeIncomingOriginalTargetSMulCp638

theorem incoming_two_smul (c : ℝ) (s : (IC).TargetCore) (a : incomingCapBall) (z : E4) :
    (is (c•s)).two a z=c•(is s).two a z := by
  have hCore := NativeCompactCore.smul_apply c s.2.val () z
  p053_kernel_application (alternating_smul_of_reads (initialFrame S hS hAb anchor).symm c hCore
    (P043RotationIncomingTargetSource.two_all_slots n x d S hS hAb anchor hn w D26 delta mu s a z)
    (P043RotationIncomingTargetSource.two_all_slots n x d S hS hAb anchor hn w D26 delta mu (c•s) a z)) []

end P043WholeIncomingOriginalScalarCp638

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapTargetLinearity

end
end P043N04CompactTargetAssemblyPart1
