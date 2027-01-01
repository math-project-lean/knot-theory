import P053KernelApplication
import K036TargetCompact
import K036TargetIncoming
import K036TargetOutgoing
set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option linter.unusedSectionVars false

/-! Preserved module: P043RotationWholeTargetMaps. -/
section P043WholeTargetAssemblyPart2

/-! The actual genuine scalar plus self-dual-two forward rotation on the
literal five original channels. The target inverse belongs to P049. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationWholeTarget
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open P037SameWitness P043OriginalProductCores P043NativeChannelCores
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeData KnotHolonomy.P043OriginalWeight
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (D26 : GG26Data x d S hS hAb anchor)
  {reducible : Bool→Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool→ℝ)
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
local instance p043RotationWholeTargetMapsTailAttachmentTopology : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "Cap" => P043N01ActualChannels.caps (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (reducible:=reducible) (mu:=mu)
local notation "C" => P043N01ActualChannels.compact (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w)
  (hphi:=hphi) (mu:=mu) (pos:=pos) (hReduction:=hR)
local notation "D" => P043N01ActualChannels.cylinders (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (hphi:=hphi) (mu:=mu)
local notation "Fm" => MinusTargetCore S hS R0 Ra Cap
local notation "Fp" => PlusTargetCore C D

-- Elaborate prod and pi once over abstract modules. The concrete application
-- uses exactly the two original columns and their canonical module structures.
private def targetPairMap (src : Type _) (base : Type _) (ends : Bool → Type _)
    [AddCommMonoid src] [Module ℝ src]
    [AddCommMonoid base] [Module ℝ base]
    [∀ i, AddCommMonoid (ends i)] [∀ i, Module ℝ (ends i)]
    (f : src →ₗ[ℝ] base) (g : ∀ i, src →ₗ[ℝ] ends i) :
    src →ₗ[ℝ] (base × (∀ i, ends i)) :=
  f.prod (LinearMap.pi g)

private def targetBySide (family : Bool → Type _)
    (left : family false) (right : family true) : ∀ i, family i
  | false => left
  | true => right

def cylinderForward : ∀side,Fm→ₗ[ℝ](D side).TargetCore := by
  p053_kernel_application (targetBySide (fun side : Bool => Fm→ₗ[ℝ](D side).TargetCore))
    [(incomingForward x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R0 Ra R2),
     (outgoingForward x d n S hS hAb pos anchor hn w D26 hphi mu R0 Ra R2)]

def R_F : Fm→ₗ[ℝ]Fp := by
  p053_kernel_application (targetPairMap Fm (C).TargetCore (fun i : Bool => (D i).TargetCore))
    [(compactForward x d n S hS hAb pos anchor hn w hR D26 hphi mu R0 Ra R2),
     (cylinderForward x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R0 Ra R2)]

#print axioms R_F

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationWholeTarget

end
end P043WholeTargetAssemblyPart2
