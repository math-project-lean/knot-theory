import P043CapOutgoingFieldRead
import P043OriginalColumnScalarTransport

set_option linter.unusedSectionVars false
section P043SourceLocalInverseAssemblyPart4
set_option maxErrors 1

section SourceAssemblyPart1

/-! Exact linearity of the genuine C→A inverse column. Physical descent
uses fixed original representatives; full-axis equality follows from the
proved injectivity of original physical reconstruction. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToOriginal
open Geometry.GG02 Geometry.GG02.NormalizedFamily809
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open P037SameWitness P037PairedNative P026FullFamilyGroupoid P026FullBundle
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "Core" => P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29
local notation "betaEq" => w.Q.betaEq.trans (w.beta_eq.trans w.B.same_beta.symm)
local notation "FB" => P043RotationBetaTransport.family betaEq QF

theorem transportedData_add (s t : Core) (i : Normalized809Index x d n S) (z : E4) :
    (transportedData x d n S hS hAb anchor hn w pos hR (s+t)).value i z=
      (transportedData x d n S hS hAb anchor hn w pos hR s).value i z+
      (transportedData x d n S hS hAb anchor hn w pos hR t).value i z := by
  have hSum := P043RotationBetaTransport.ordered_read betaEq QF
    (fullData x d n S hS hAb anchor hn w pos hR (s+t)) i z
  have hLeft := P043RotationBetaTransport.ordered_read betaEq QF
    (fullData x d n S hS hAb anchor hn w pos hR s) i z
  have hRight := P043RotationBetaTransport.ordered_read betaEq QF
    (fullData x d n S hS hAb anchor hn w pos hR t) i z
  have hNative := fullData_add x d n S hS hAb anchor hn w pos hR s t i z
  have hInputs := congrArg₂ (fun a b => a+b) hLeft.symm hRight.symm
  exact hSum.trans (hNative.trans hInputs)

/- Match the exact original SelectedCore scalar action used by the qualified source supplier. -/
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedSource.instSMulRealSubtypeRawFamilyActualTwoCapAttachmentCompletionNativeNativeOrderedOfNatNatSelectedFibreMemSubmoduleCore_p043SourceInversePrefixAssembly01

theorem transportedData_smul (c : ℝ) (s : Core) (i : Normalized809Index x d n S) (z : E4) :
    (transportedData x d n S hS hAb anchor hn w pos hR (c•s)).value i z=
      c•(transportedData x d n S hS hAb anchor hn w pos hR s).value i z := by
  have hScaled := P043RotationBetaTransport.ordered_read betaEq QF
    (fullData x d n S hS hAb anchor hn w pos hR (c•s)) i z
  have hRead := P043RotationBetaTransport.ordered_read betaEq QF
    (fullData x d n S hS hAb anchor hn w pos hR s) i z
  have hNative := fullData_smul x d n S hS hAb anchor hn w pos hR c s i z
  have hInput := congrArg (fun a => c•a) hRead.symm
  exact hScaled.trans (hNative.trans hInput)

variable (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)

theorem core_add (s t : Core) :
    core x d n S hS hAb anchor hn w pos hR (s+t) R=
      core x d n S hS hAb anchor hn w pos hR s R+core x d n S hS hAb anchor hn w pos hR t R := by
  apply KnotHolonomy.P043RotationOriginalCoreExt.physicalTensor_injective S R
  have hLeft := core_physical x d n S hS hAb anchor hn w pos hR (s+t) R
  have hTensor := P043RotationTensorPhysical.tensor_add_of x d n S hn w.B.D.charts FB
    (transportedData x d n S hS hAb anchor hn w pos hR s)
    (transportedData x d n S hS hAb anchor hn w pos hR t)
    (transportedData x d n S hS hAb anchor hn w pos hR (s+t))
    (transportedData_add x d n S hS hAb anchor hn w pos hR s t)
  have hWeighted := congrArg
    (fun T : CovariantTensor S.bundle 1 => fun p : Complement S.completion =>
      (P043RotationPhysicalCutoff.fA x d n S hn anchor w.B p.val) • T p)
    hTensor
  have hDistribution := funext (fun p : Complement S.completion =>
    smul_add (P043RotationPhysicalCutoff.fA x d n S hn anchor w.B p.val)
      (P043RotationTensorPhysical.tensor x d n S hn w.B.D.charts FB
        (transportedData x d n S hS hAb anchor hn w pos hR s) p)
      (P043RotationTensorPhysical.tensor x d n S hn w.B.D.charts FB
        (transportedData x d n S hS hAb anchor hn w pos hR t) p))
  have hRead := congrArg₂ (fun a b : CovariantTensor S.bundle 1 => a+b)
    (core_physical x d n S hS hAb anchor hn w pos hR s R)
    (core_physical x d n S hS hAb anchor hn w pos hR t R)
  have hPhysical := (physicalTensorLinear S R).map_add
    (core x d n S hS hAb anchor hn w pos hR s R)
    (core x d n S hS hAb anchor hn w pos hR t R)
  exact hLeft.trans (hWeighted.trans (hDistribution.trans (hRead.symm.trans hPhysical.symm)))

theorem core_smul (c : ℝ) (s : Core) :
    core x d n S hS hAb anchor hn w pos hR (c•s) R=
      c•core x d n S hS hAb anchor hn w pos hR s R := by
  apply KnotHolonomy.P043RotationOriginalCoreExt.physicalTensor_injective S R
  have hLeft := core_physical x d n S hS hAb anchor hn w pos hR (c•s) R
  have hTensor := P043RotationTensorPhysical.tensor_smul_of x d n S hn w.B.D.charts FB
    (transportedData x d n S hS hAb anchor hn w pos hR s)
    (transportedData x d n S hS hAb anchor hn w pos hR (c•s)) c
    (transportedData_smul x d n S hS hAb anchor hn w pos hR c s)
  have hWeighted := congrArg
    (fun T : CovariantTensor S.bundle 1 => fun p : Complement S.completion =>
      (P043RotationPhysicalCutoff.fA x d n S hn anchor w.B p.val) • T p)
    hTensor
  have hCommutation :
      (fun p : Complement S.completion =>
        (P043RotationPhysicalCutoff.fA x d n S hn anchor w.B p.val) •
          (c • P043RotationTensorPhysical.tensor x d n S hn w.B.D.charts FB
            (transportedData x d n S hS hAb anchor hn w pos hR s) p)) =
      (fun p : Complement S.completion =>
        c • ((P043RotationPhysicalCutoff.fA x d n S hn anchor w.B p.val) •
          P043RotationTensorPhysical.tensor x d n S hn w.B.D.charts FB
            (transportedData x d n S hS hAb anchor hn w pos hR s) p)) := by
    funext p
    exact smul_comm _ _ _
  have hRead := congrArg (fun T : CovariantTensor S.bundle 1 => c•T)
    (core_physical x d n S hS hAb anchor hn w pos hR s R)
  have hPhysical := (physicalTensorLinear S R).map_smul c
    (core x d n S hS hAb anchor hn w pos hR s R)
  exact hLeft.trans (hWeighted.trans (hCommutation.trans (hRead.symm.trans hPhysical.symm)))

#print axioms transportedData_add
#print axioms transportedData_smul
#print axioms core_add
#print axioms core_smul
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToOriginal

end
end SourceAssemblyPart1
end P043SourceLocalInverseAssemblyPart4
