import P030W04NativeCoreNormalization
import P030ExactHodgeFrameAndProjectors
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000
open scoped ContDiff Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open Set Function MeasureTheory
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction P030ExactHodge

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n)
local instance p030W04OriginalTopology : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance p030W04OriginalMeasurable : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance p030W04OriginalBorel : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance p030W04OriginalT2 : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "A" => Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "H" => originalSelectedHodge x d n S hS hAb anchor hn Q
local notation "B" => (P).D28.native


namespace Analytic.W04
open NativeFiniteJets NativeTargetJets NativeExteriorJets NativeSobolevCompletion
open P026Connection
local notation "R0" => (P).D29.tensor.ordered 0
local notation "Ra" => (P).D29.tensor.alternating 2
local notation "R2" => (P).D29.tensor.ordered 2

/-- W04's actual same-C0 full-native compact target. -/
abbrev OriginalCore := Core A F B R0 Ra H

/-- The actual normalization and its inverse on the original I01 core. -/
def originalCoreU : OriginalCore x d n S hS hAb pos anchor hn Q hReduction ≃ₗ[ℝ]
    OriginalCore x d n S hS hAb pos anchor hn Q hReduction :=
  coreU A F B R0 Ra H

/-- Actual GG37 is consumed on the original global native core values. -/
def originalGG37Value (s : OriginalCore x d n S hS hAb pos anchor hn Q hReduction)
    (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i) :
    P030PointwiseTarget.Exterior A F H Q.D8.metric B i z hz :=
  gg37Value A F B R0 Ra H Q.D8.metric
    (Geometry.GG37.originalBuild x d n S hS hAb pos anchor hn Q hReduction) s i z hz

theorem originalCoreU_realizes_GG37
    (s : OriginalCore x d n S hS hAb pos anchor hn Q hReduction)
    (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i) :
    exteriorRead A F B R0 Ra H Q.D8.metric
      (originalCoreU x d n S hS hAb pos anchor hn Q hReduction s) i z hz =
    originalGG37Value x d n S hS hAb pos anchor hn Q hReduction s i z hz :=
  coreU_gg37_readback A F B R0 Ra H Q.D8.metric
    (Geometry.GG37.originalBuild x d n S hS hAb pos anchor hn Q hReduction) s i z hz

/-- These are literally the reference and Levi-Civita coefficients used by
the already verified original D31, on all native points. -/
def originalConnection : LocalConnectionCoefficients A F where
  coefficient := selectedCoefficients x d S hS hAb anchor hn Q.D7
  christoffel := P026LC.nativeLC A Q.D8.metric

theorem originalConnection_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ ((originalConnection x d n S hS hAb anchor hn Q).coefficient i)
      ((A).domain i) :=
  selectedCoefficients_smooth x d S hS hAb anchor hn Q.D7 i

theorem originalLC_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ ((originalConnection x d n S hS hAb anchor hn Q).christoffel i)
      ((A).domain i) :=
  P026LC.nativeLC_smooth A Q.D8.metric i

local notation "C" => originalConnection x d n S hS hAb anchor hn Q
local notation "hC" => originalConnection_smooth x d n S hS hAb anchor hn Q
local notation "hL" => originalLC_smooth x d n S hS hAb anchor hn Q

/-- The analytic covariant operator is exactly original D31 in every true
tangent slot; all later iterated jets use this operator. -/
theorem original_covariant_is_D31 {r : ℕ} (i : (A).Chart)
    (s : E4 → NativeOrdered 4 r (F i)) (z : E4) :
    orderedCovariantTensor C i s z = (P).D31.ordered i s z := by
  ext b
  rw [orderedCovariantTensor_apply, (P).D31.ordered_all_slots,
    tangentSlotDifferential_apply]
  rfl

theorem original_scalar_every_jet
    (s : OriginalCore x d n S hS hAb pos anchor hn Q hReduction)
    (k : ℕ) (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i) :
    nativeJetAtLinear (Rq := R0) C hC hL k i z hz
      (originalCoreU x d n S hS hAb pos anchor hn Q hReduction s).1 =
      -nativeJetAtLinear (Rq := R0) C hC hL k i z hz s.1 :=
  scalar_every_jet A F B R0 Ra H C hC hL s k i z hz

theorem original_two_every_jet
    (s : OriginalCore x d n S hS hAb pos anchor hn Q hReduction)
    (k : ℕ) (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i) :
    nativeJetAtLinear (Rq := R2) C hC hL k i z hz
      (twoCoreInclusion A F B Ra R2 H
        (originalCoreU x d n S hS hAb pos anchor hn Q hReduction s).2) =
      Real.sqrt 2 • nativeJetAtLinear (Rq := R2) C hC hL k i z hz
        (twoCoreInclusion A F B Ra R2 H s.2) :=
  two_every_jet A F B R0 Ra R2 H C hC hL s k i z hz

#print axioms originalCoreU
#print axioms originalGG37Value
#print axioms originalCoreU_realizes_GG37
#print axioms original_covariant_is_D31
#print axioms original_scalar_every_jet
#print axioms original_two_every_jet
end Analytic.W04
end KnotHolonomy.ContractRevision20261117.SourceForward0306
