import P053OriginalGlobalForms

/-! The ONE closed theta uses the exact original I13 source and genuine
target paired carriers, with Q.mu and the late-reduction selected original
connection. These are literal bindings of the fixed original producers. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option maxErrors 100
open Set Function MeasureTheory Filter
open scoped ContDiff Topology BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeTargetJets NativeSobolevCompletion NativeExteriorCompletion NativePositiveWeights NativePhysicalWeakAction

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29ClosedI13
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open ASDNormalConventions ASDCharacteristicNumbers P026OriginalContext GG28Construction P030ExactHodge

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
scoped instance originalTopology : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
scoped instance originalT2 : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
scoped instance originalMeasurable : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
scoped instance originalBorel : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "A" => Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "B" => (P).D28.native
local notation "R1" => (P).D29.tensor.ordered 1
local notation "R0" => (P).D29.tensor.ordered 0
local notation "Ra" => (P).D29.tensor.alternating 2
local notation "R2" => (P).D29.tensor.ordered 2
local notation "H" => originalSelectedHodge x d n S hS hAb anchor hn Q
local notation "C" => Analytic.W04.originalConnection x d n S hS hAb anchor hn Q
local notation "hC" => Analytic.W04.originalConnection_smooth x d n S hS hAb anchor hn Q
local notation "hΓ" => Analytic.W04.originalLC_smooth x d n S hS hAb anchor hn Q


local notation "hCov" => P053OriginalGlobal.originalFirstArrow x d n S hS hAb pos anchor hn Q hReduction
local notation "FS" => P053OriginalGlobal.sourceForm x d n S hS hAb pos anchor hn Q hReduction
local notation "FT" => P053OriginalGlobal.targetForm x d n S hS hAb pos anchor hn Q hReduction

variable (w : BaseWeight Q.D7.native)

abbrev SourceWeighted (m : ℕ) :=
  I13OriginalGlobalTransport.SourceWeightedSpace Q.D7.laws C Q.D8.metric hC hΓ hCov Q.mu R1 w m
abbrev TargetWeighted (m : ℕ) :=
  I13OriginalGlobalTransport.TargetWeightedSpace Q.D7.laws C Q.D8.metric hC hΓ hCov Q.mu R0 Ra R2 H w m

def sourceTransport (m : ℕ) :
    completedCore (P053OriginalGlobal.sourceForm x d n S hS hAb pos anchor hn Q hReduction m) ≃ₗᵢ[ℝ]
      SourceWeighted x d n S hS hAb pos anchor hn Q hReduction w m :=
  I13OriginalGlobalTransport.sourceTransport Q.D7.laws C Q.D8.metric hC hΓ hCov Q.mu R1 w m

def targetTransport (m : ℕ) :
    completedCore (FT m) ≃ₗᵢ[ℝ] TargetWeighted x d n S hS hAb pos anchor hn Q hReduction w m :=
  I13OriginalGlobalTransport.targetTransport Q.D7.laws C Q.D8.metric hC hΓ hCov Q.mu R0 Ra R2 H w m

/-- The second component uses the original physical L² pairing at order zero,
not the higher Sobolev inner product. The original Q.mu is unchanged. -/
theorem source_core_distribution (m : ℕ)
    (a b : P053OriginalGlobal.SourceCore x d n S hS hAb pos anchor hn Q hReduction) :
    (sourceTransport x d n S hS hAb pos anchor hn Q hReduction w m
      (coreInsertion (P053OriginalGlobal.sourceForm x d n S hS hAb pos anchor hn Q hReduction m) a)).val.2.val b =
    (P053OriginalGlobal.sourceForm x d n S hS hAb pos anchor hn Q hReduction 0).inner a
      (coreEquiv (R1).toNativeLinearTransport w b) := by
  exact I13OriginalGlobalTransport.sourceRealization_core Q.D7.laws C Q.D8.metric hC hΓ hCov Q.mu R1 m a
    (coreEquiv (R1).toNativeLinearTransport w b)

theorem target_core_distribution (m : ℕ)
    (a b : P053OriginalGlobal.TargetCore x d n S hS hAb pos anchor hn Q hReduction) :
    (targetTransport x d n S hS hAb pos anchor hn Q hReduction w m
      (coreInsertion (FT m) a)).val.2.val b =
      (FT 0).inner a (targetEquiv R0 Ra H w b) := by
  exact I13OriginalGlobalTransport.targetRealization_core Q.D7.laws C Q.D8.metric hC hΓ hCov Q.mu
    R0 Ra R2 H m a (targetEquiv R0 Ra H w b)

#print axioms sourceTransport
#print axioms targetTransport
#print axioms source_core_distribution
#print axioms target_core_distribution
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29ClosedI13
