import P043SubmoduleLinearConstructor
import P043SourceCapsAssembly
import P043SourceLocalInverseOriginalTensorReadbacks
import P043SourceLocalInverseOriginalCompactCore
import P043SourceIncomingCanonicalReadPrefix

set_option linter.unusedSectionVars false
set_option maxErrors 1

/-! Review-only ordinary scalar transport theorem. The original core_smul
proposition is an explicit proof input, supplied by the unchanged original
theorem in the future consumer. No new physical assumption is introduced. -/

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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalColumnScalarTransport
open P043RotationCompactToOriginal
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

/- Preserve the exact original SelectedCore local scalar action before the theorem statement. -/
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedSource.instSMulRealSubtypeRawFamilyActualTwoCapAttachmentCompletionNativeNativeOrderedOfNatNatSelectedFibreMemSubmoduleCore_p043SourceInversePrefixAssembly01

variable (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)

p043_full_data_linearity_observe "column_scalar_transport_helper"
theorem scalarInput
    (hCoreSmul : ∀ (c : ℝ) (s : Core),
    core x d n S hS hAb anchor hn w pos hR (c•s) R=
      c•core x d n S hS hAb anchor hn w pos hR s R) :
    ∀ (c : ℝ) (s : Core),
      core x d n S hS hAb anchor hn w pos hR
        (@HSMul.hSMul ℝ Core Core
          (@instHSMul ℝ Core
            ((Submodule.module Core).toDistribMulAction.toMulAction.toSemigroupAction.toSMul))
          c s) R =
      @HSMul.hSMul ℝ (OriginalCore S 1 R) (OriginalCore S 1 R)
        (@instHSMul ℝ (OriginalCore S 1 R)
          ((fun {Scalar : Type _} {Ambient : Type _}
              [Semiring Scalar] [AddCommMonoid Ambient] [Module Scalar Ambient]
              (Q : Submodule Scalar Ambient) => (inferInstance : SMul Scalar Q))
            (OriginalCore S 1 R)))
        c (core x d n S hS hAb anchor hn w pos hR s R) := by
  intro c s
  have hOriginal := hCoreSmul c s
  have hInput :
      @HSMul.hSMul ℝ Core Core
        (@instHSMul ℝ Core
          ((Submodule.module Core).toDistribMulAction.toMulAction.toSemigroupAction.toSMul))
        c s = c • s := by
    apply Subtype.ext
    rfl
  have hOutput :
      c • core x d n S hS hAb anchor hn w pos hR s R =
      @HSMul.hSMul ℝ (OriginalCore S 1 R) (OriginalCore S 1 R)
        (@instHSMul ℝ (OriginalCore S 1 R)
          ((fun {Scalar : Type _} {Ambient : Type _}
              [Semiring Scalar] [AddCommMonoid Ambient] [Module Scalar Ambient]
              (Q : Submodule Scalar Ambient) => (inferInstance : SMul Scalar Q))
            (OriginalCore S 1 R)))
        c (core x d n S hS hAb anchor hn w pos hR s R) := by
    apply Subtype.ext
    rfl
  have hLeft := congrArg (fun input : Core =>
    core x d n S hS hAb anchor hn w pos hR input R) hInput
  have hCombined := hLeft.trans (hOriginal.trans hOutput)
  exact hCombined

#print axioms scalarInput

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalColumnScalarTransport
end
