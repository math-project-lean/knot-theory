import K036OriginalColumnActions
set_option linter.unusedSectionVars false

/-! The original local inverse column, its physical descent, and its retained-chart readbacks. -/

section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

universe uK uE uF

/-- Package a function between submodules using the scalar expression supplied
by the original scalar transport. This comparison only uses abstract carriers. -/
private def makeOriginalColumnLinear {K : Type uK} {E : Type uE} {F : Type uF}
    [Semiring K] [AddCommMonoid E] [AddCommMonoid F] [Module K E] [Module K F]
    (P : Submodule K E) (Q : Submodule K F)
    (f : P → Q)
    (hAdd : ∀ a b : P, f (a + b) = f a + f b)
    (hSmul : ∀ (c : K) (a : P),
      f (@HSMul.hSMul K P P
        (@instHSMul K P
          ((Submodule.module P).toDistribMulAction.toMulAction.toSemigroupAction.toSMul))
        c a) =
      @HSMul.hSMul K Q Q
        (@instHSMul K Q
          ((fun {Scalar : Type _} {Ambient : Type _}
              [Semiring Scalar] [AddCommMonoid Ambient] [Module Scalar Ambient]
              (Q : Submodule Scalar Ambient) => (inferInstance : SMul Scalar Q)) Q))
        c (f a)) :
    P →ₗ[K] Q :=
  P043SubmoduleLinearConstructor.make P Q f hAdd hSmul

end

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

attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedSource.instSMulRealSubtypeRawFamilyActualTwoCapAttachmentCompletionNativeNativeOrderedOfNatNatSelectedFibreMemSubmoduleCore_p043SourceInversePrefixAssembly01

variable (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)

set_option maxHeartbeats 4000000 in
/-- The original physical inverse column with its pointwise linearity proofs. -/
def linear : Core →ₗ[ℝ] OriginalCore S 1 R :=
  makeOriginalColumnLinear _ _
    (fun s => core x d n S hS hAb anchor hn w pos hR s R)
    (core_add x d n S hS hAb anchor hn w pos hR R)
    (P043OriginalColumnScalarTransport.scalarInput x d n S hS hAb anchor hn w pos hR R
      (core_smul x d n S hS hAb anchor hn w pos hR R))

#print axioms linear
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToOriginal

end
end SourceAssemblyPart1
end P043SourceLocalInverseAssemblyPart4
