import P043OutgoingCapAdd
import P043SourceLocalInverseIncomingLinearPrefixAssembly

set_option linter.unusedSectionVars false


section P043SourceLocalInverseAssemblyPart1
set_option maxErrors 1 -- P043_MINIMAL_INVERSE_INSTRUMENTATION

/-! Original helper P043RotationCompactToIncomingReadbacks; exact post-import bytes follow. -/
section SourceAssemblyPart11

/-! Literal linear map for the actual incoming gC inverse column. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToIncoming
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
  (incoming949Chart incoming949_chart_exact)
open Geometry.GG02 Geometry.GG02.Incoming809 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001
open P037SameWitness P037PairedNative P026FullFamilyGroupoid P026FullBundle P037OriginalFlat
open P037NativeCapArrows
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "Core" => P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29
local notation "V" => InitialFibre x d S hS hAb anchor
local notation "F" => initialFrame S hS hAb anchor
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor w.B
local instance : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "data" s => fullData x d n S hS hAb anchor hn w pos hR s

p043_full_data_linearity_observe "incoming_readbacks_001_core_zero"
theorem core_zero (s : Core) (a : incomingCapBall) (i : Unit) (z : E4)
    (hz : z∉P043RotationIncomingInverseSupport.supportSet x d n S hn anchor w.B) :
    (core x d n S hS hAb anchor hn w pos hR D26 s a).val i z=0 := by
  have hRead := core_read x d n S hS hAb anchor hn w pos hR D26 a s i z
  have hZero := P043RotationIncomingCompactInverse.value_zero n x d S hS hAb anchor hn w.Q.D7.charts.beta
    QF (data s) a g (P043RotationIncomingInverseSupport.supportSet x d n S hn anchor w.B)
    (P043RotationIncomingInverseSupport.cutoff_zero x d n S hn anchor w.B a) z hz
  have hProof := hRead.trans hZero
  run_tac do
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent `hProof)))
    pure ()

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToIncoming

end
end SourceAssemblyPart11
end P043SourceLocalInverseAssemblyPart1

