import P043CapSourceComponentLinearity
import P043TargetScalarReadback
import P043RotationCompactCapsTargetGeometry
import P043TargetLiteralTwoLinearity
import P043OriginalOutgoingScalarAdd
import P043OriginalOutgoingScalarSmul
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
local instance k036TargetIncomingAttachmentTopology : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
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
local notation "δ" => effectiveRate (reducible:=reducible) (delta:=S.delta)
local notation "A" => (OriginalCore S 0 R0×SelfDualCore S hS Ra)
local notation "Caps" => (∀side,(Cap side).TargetCore)
local notation "Fm" => MinusTargetCore S hS R0 Ra Cap
local notation "Fp" => PlusTargetCore C D

def incomingForward : Fm→ₗ[ℝ](D false).TargetCore := by
  let signedSum {sourceCore : Type _} {targetCore : Type _}
      [AddCommMonoid sourceCore] [AddCommGroup targetCore]
      [Module ℝ sourceCore] [Module ℝ targetCore]
      (f g : sourceCore →ₗ[ℝ] targetCore) : sourceCore →ₗ[ℝ] targetCore :=
    -f + g
  let originalColumn : Fm→ₗ[ℝ](D false).TargetCore :=
    (P043OriginalIncomingPhysicalForward.targetLinear x d n S hS hAb pos anchor hR tau hn w D26
      Ra R2 R0 (δ false) (mu false)).comp (LinearMap.fst ℝ A Caps)
  let capColumn : Fm→ₗ[ℝ](D false).TargetCore :=
    (P043CoreCapCylinderPhysicalTarget.Incoming.toCylinder x d n hn S hS hAb anchor w.B D26
      (δ false) (mu false) (δ false) (mu false)).comp
      ((LinearMap.proj false).comp (LinearMap.snd ℝ A Caps))
  let channel := D false
  letI : AddCommGroup
      ↥(ActualNativeCores.TwoForm channel.atlas channel.colour channel.adjoint channel.alternating2) :=
    Submodule.addCommGroup
      (ActualNativeCores.TwoForm channel.atlas channel.colour channel.adjoint channel.alternating2)
  letI : AddCommGroup channel.TargetCore :=
    @Prod.instAddCommGroup _ _
      (Submodule.addCommGroup
        (ActualNativeCores.Scalar channel.atlas channel.colour channel.adjoint (channel.ordered 0)))
      (Submodule.addCommGroup
        (ActualNativeCores.selfDualSubmodule channel.atlas channel.colour channel.adjoint
          channel.alternating2 channel.hodge))
  letI : Module ℝ channel.TargetCore :=
    @Prod.instModule ℝ _ _ _ _ _
      (Submodule.module
        (ActualNativeCores.Scalar channel.atlas channel.colour channel.adjoint (channel.ordered 0)))
      (Submodule.module
        (ActualNativeCores.selfDualSubmodule channel.atlas channel.colour channel.adjoint
          channel.alternating2 channel.hodge))
  exact signedSum originalColumn capColumn

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationWholeTarget

end
end P043WholeTargetAssemblyPart2
