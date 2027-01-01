import P039DenseGraphLemmas
import D01OriginalConnectionArrow
import P053N12OriginalChannelSource
import P053N12OriginalClosedChannel
import P039OriginalChannelOperator

/-! Original W03 entry construction on the SAME compact C0 theta.
The actual weighted first differential is instantiated from D7/D8/D28/D29,
W04's same reference connection, the original measure and w_C. Its closed
full-core graph is constructed with a dense source domain using the original channel density theorem.
This is the W03 domain/core-conjugacy part; no whole bounded-extension or
W01/W02 multiplier theorem is asserted here. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 300000
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.W03
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open ASDNormalConventions ASDCharacteristicNumbers P026OriginalContext
open P030ExactHodge GG28Construction NativeFiniteJets NativePositiveWeights
open P036OriginalTargetDensity P039OriginalChannelOperator

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "A" => Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "C" => Analytic.W04.originalConnection x d n S hS hAb anchor hn Q


variable (wC : BaseWeight Q.D7.native)
local notation "hCovC" => D01Theta.originalConnection_first_arrow x d n S hS hAb pos anchor hn Q hReduction
local notation "CC" => originalN11CompactChannel x d n S hS hAb pos anchor hn Q hReduction hCovC wC
local notation "BL" => (P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction).D28.laws

/-- The constructed compact ordinary differential, on the original genuine
scalar/self-dual full-native core. -/
def originalCompactOrdinaryCore : (CC).SourceCore →ₗ[ℝ] (CC).TargetCore :=
  ordinaryCore CC BL

/-- The same compact ordinary operator conjugated only by its own w_C. -/
def originalCompactWeightedOrdinaryCore : (CC).SourceCore →ₗ[ℝ] (CC).TargetCore :=
  weightedOrdinaryCore CC BL

theorem originalCompactOrdinaryCore_weight_removal (s : (CC).SourceCore) :
    originalCompactWeightedOrdinaryCore x d n S hS hAb pos anchor hn Q hReduction wC s =
      (targetEquiv ((CC).ordered 0) (CC).alternating2 (CC).hodge wC).symm
        (originalCompactOrdinaryCore x d n S hS hAb pos anchor hn Q hReduction wC
          (coreEquiv ((CC).ordered 1).toNativeLinearTransport wC s)) :=
  ordinary_weight_removal CC BL s

/-- The actual conjugated and normalized compact first differential. -/
def originalCompactWeightedCore : (CC).SourceCore →ₗ[ℝ] (CC).TargetCore :=
  weightedNormalizedCore CC BL

/-- The original w_C conjugacy, before completion, keeps the same actual
reference connection and genuine two-form slot. -/
theorem originalCompactCore_weight_removal (s : (CC).SourceCore) :
    originalCompactWeightedCore x d n S hS hAb pos anchor hn Q hReduction wC s =
      (targetEquiv ((CC).ordered 0) (CC).alternating2 (CC).hodge wC).symm
        (normalizedCore CC BL
          (coreEquiv ((CC).ordered 1).toNativeLinearTransport wC s)) :=
  normalized_weight_removal CC BL s

/-- The actual compact differential graph on the original weighted H^m
source and genuine H^(m-1) target, together with its necessary dense-domain
certificate. Every core graph value is the derivative constructed above. -/
def originalCompactWeightedDifferentialGraph (m : ℕ) :
    {G : Set ((CC).SourceSpace m × (CC).TargetSpace (m-1)) //
      G = closedWeightedGraph CC BL m ∧ Dense (Prod.fst '' G)} := by
  refine ⟨closedWeightedGraph CC BL m, rfl, ?_⟩
  exact P039DenseGraphLemmas.graphClosure_fst_dense ((CC).sourceInsertion m)
    (fun s => (CC).targetInsertion (m-1) (weightedNormalizedCore CC BL s))
    (P039OriginalChannelDensity.sourceInsertion_denseRange CC m)

/-- Readback of the literal core pair inside the constructed same-C0 graph. -/
theorem originalCompactWeightedDifferentialGraph_core (m : ℕ) (s : (CC).SourceCore) :
    ((CC).sourceInsertion m s,
      (CC).targetInsertion (m-1)
        (originalCompactWeightedCore x d n S hS hAb pos anchor hn Q hReduction wC s)) ∈
      (originalCompactWeightedDifferentialGraph x d n S hS hAb pos anchor hn Q hReduction wC m).val :=
  core_mem_closedWeightedGraph CC BL m s

#print axioms originalCompactOrdinaryCore
#print axioms originalCompactOrdinaryCore_weight_removal
#print axioms originalCompactWeightedCore
#print axioms originalCompactCore_weight_removal
#print axioms originalCompactWeightedDifferentialGraph
#print axioms originalCompactWeightedDifferentialGraph_core
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.W03
