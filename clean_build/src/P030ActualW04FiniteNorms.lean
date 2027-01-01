import P030ActualW04GG37
import P030W04CompletionUnitary
import P030W04FiniteCompletion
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
local instance p030W04FiniteTopology : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance p030W04FiniteMeasurable : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance p030W04FiniteBorel : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance p030W04FiniteT2 : T2Space (ActualTwoCapAttachment x d S.completion) :=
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

local notation "C" => originalConnection x d n S hS hAb anchor hn Q
local notation "hC" => originalConnection_smooth x d n S hS hAb anchor hn Q
local notation "hL" => originalLC_smooth x d n S hS hAb anchor hn Q
local notation "e" => P026Hodge.selectedBasis x d n S hn Q.D7
local instance p030W04FiniteChartFintype : Fintype (A).Chart :=
  inferInstanceAs (Fintype (Fin Q.D7.charts.finite.size))

/-- The actual native metric volume density with the original isotropy
normalization; no independently chosen source metric or measure density. -/
def originalDensity (i : (A).Chart) (z : E4) : ℝ :=
  ((A).order i : ℝ)⁻¹ * Real.sqrt
    (SourcePositiveMetricGram.metricGram e (Q.D8.metric.tensor i z)).det

theorem originalDensity_continuous (i : (A).Chart) :
    ContinuousOn (originalDensity x d n S anchor hn Q i) ((A).domain i) :=
  continuousOn_const.mul
    (P030ExactHodge.originalMetricDensity_smooth x d n S anchor hn Q i).continuousOn

theorem originalDensity_nonnegative (i : (A).Chart) (z : E4) :
    0 ≤ originalDensity x d n S anchor hn Q i z :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)

variable (m : ℕ) (cutoff : Q.D7.native.Chart → E4 → ℝ)
  (hc : ∀ i, Continuous (cutoff i))
  (hcompact : ∀ i, HasCompactSupport (cutoff i))
  (hsub : ∀ i, tsupport (cutoff i) ⊆ Q.D7.native.domain i)
  (hcut : ∀ i z, 0 ≤ cutoff i z)
local notation "ρ" => originalDensity x d n S anchor hn Q
local notation "hρ" => originalDensity_continuous x d n S anchor hn Q
local notation "hρ0" => fun i z (_hz : z ∈ (A).domain i) =>
  originalDensity_nonnegative x d n S anchor hn Q i z

/-- I02's exact ordered finite-jet integral form on the actual original core.
The cutoff inputs are the analytic receiver's compact weights, not new
geometric compatibility or positivity conclusions. -/
def originalOrderedForm : PreInnerProductSpace.Core ℝ
    (OriginalCore x d n S hS hAb pos anchor hn Q hReduction) :=
  finiteNativeTargetPreInner R0 Ra R2 H C Q.D8.metric m id cutoff ρ
    (fun _ => volume) hC hL hc hcompact hsub hρ hcut hρ0

/-- I02Exterior's exact genuine half-weighted rank-two jet form. -/
def originalExteriorForm : PreInnerProductSpace.Core ℝ
    (OriginalCore x d n S hS hAb pos anchor hn Q hReduction) :=
  finiteNativeExteriorPreInner R0 Ra R2 H C Q.D8.metric m id cutoff ρ
    (fun _ => volume) hC hL hc hcompact hsub hρ hcut hρ0

local notation "FO" => originalOrderedForm x d n S hS hAb pos anchor hn Q hReduction
  m cutoff hc hcompact hsub hcut
local notation "FE" => originalExteriorForm x d n S hS hAb pos anchor hn Q hReduction
  m cutoff hc hcompact hsub hcut

/-- Actual W04 receiver: the completed same-metric, same-reference-connection
normalization.  Both carriers are the old I03 null quotient completions. -/
def originalCompletionU : completedCore FO ≃ₗᵢ[ℝ] completedCore FE :=
  finiteCompletionU A F B R0 Ra R2 H Q.D8.metric C hC hL m id cutoff ρ
    (fun _ => volume) hc hcompact hsub hρ hcut hρ0

/-- The completed map extends the actual global native core map whose
pointwise readback is the original GG37 output. -/
theorem originalCompletionU_core
    (s : OriginalCore x d n S hS hAb pos anchor hn Q hReduction) :
    originalCompletionU x d n S hS hAb pos anchor hn Q hReduction
      m cutoff hc hcompact hsub hcut (coreInsertion FO s) =
    coreInsertion FE (originalCoreU x d n S hS hAb pos anchor hn Q hReduction s) :=
  finiteCompletionU_core A F B R0 Ra R2 H Q.D8.metric C hC hL m id cutoff ρ
    (fun _ => volume) hc hcompact hsub hρ hcut hρ0 s

theorem originalCompletionU_inverse_core
    (s : OriginalCore x d n S hS hAb pos anchor hn Q hReduction) :
    (originalCompletionU x d n S hS hAb pos anchor hn Q hReduction
      m cutoff hc hcompact hsub hcut).symm (coreInsertion FE s) =
    coreInsertion FO ((originalCoreU x d n S hS hAb pos anchor hn Q hReduction).symm s) :=
  finiteCompletionU_inverse_core A F B R0 Ra R2 H Q.D8.metric C hC hL m id cutoff ρ
    (fun _ => volume) hc hcompact hsub hρ hcut hρ0 s

/-- Every completion element, not only dense core elements, has equal norm. -/
theorem originalCompletionU_norm (p : completedCore FO) :
    ‖originalCompletionU x d n S hS hAb pos anchor hn Q hReduction
      m cutoff hc hcompact hsub hcut p‖ = ‖p‖ :=
  (originalCompletionU x d n S hS hAb pos anchor hn Q hReduction
      m cutoff hc hcompact hsub hcut).norm_map p

/-- Actual commuting square: the full native core underlying the completed
output is exactly GG37 at each true point of every native chart. -/
theorem originalCompletionU_GG37_square
    (s : OriginalCore x d n S hS hAb pos anchor hn Q hReduction)
    (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i) :
    originalCompletionU x d n S hS hAb pos anchor hn Q hReduction
      m cutoff hc hcompact hsub hcut (coreInsertion FO s) =
      coreInsertion FE (originalCoreU x d n S hS hAb pos anchor hn Q hReduction s) ∧
    exteriorRead A F B R0 Ra H Q.D8.metric
      (originalCoreU x d n S hS hAb pos anchor hn Q hReduction s) i z hz =
      (Geometry.GG37.originalBuild x d n S hS hAb pos anchor hn Q hReduction).U
        i z hz (orderedRead A F B R0 Ra H Q.D8.metric s i z hz) :=
  ⟨originalCompletionU_core x d n S hS hAb pos anchor hn Q hReduction
      m cutoff hc hcompact hsub hcut s,
    originalCoreU_realizes_GG37 x d n S hS hAb pos anchor hn Q hReduction s i z hz⟩

#print axioms originalDensity
#print axioms originalOrderedForm
#print axioms originalCompletionU
#print axioms originalCompletionU_core
#print axioms originalCompletionU_inverse_core
#print axioms originalCompletionU_norm
#print axioms originalCompletionU_GG37_square
end Analytic.W04
end KnotHolonomy.ContractRevision20261117.SourceForward0306
