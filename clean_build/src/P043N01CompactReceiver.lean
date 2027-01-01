import P053N12OriginalCompactChannel

import P043CompactWeightSameQ
import P053N12OriginalChannelCoreInsertions
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.W03

/-! Actual N01 receiving inputs for original P048 W01/W02. The channel is
literally originalN11CompactChannel on the same Paired.Q and constructed
weight. Positive compact bounds and all prescribed finite native weight
and reciprocal jets accompany the original unweighted forms and exact
W03 graph-core/physical-test calls. These are receiving inputs, not a claim
that the downstream whole W01/W02 multiplier theorem follows merely from
I13's transported norm. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 160000
set_option synthInstance.maxHeartbeats 300000
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043N01CompactReceiver
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open ASDNormalConventions ASDCharacteristicNumbers P026OriginalContext
open P030ExactHodge GG28Construction NativeFiniteJets NativePositiveWeights
open P036OriginalTargetDensity P039OriginalChannelOperator
open NativeExteriorJets NativeExteriorCompletion NativeSobolevCompletion
open NativeTargetJets P037SameWitness P043CompactWeight

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) [NeZero n]
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
variable (w : Paired x d n S hn anchor)
  {reducible : Bool→Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible) (mu : Bool→ℝ)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)

local notation "wC" => pairedCompactWeight x d n S hn hS anchor w hphi mu
local notation "hCovC" => D01Theta.originalConnection_first_arrow x d n S hS hAb pos anchor hn w.Q hReduction

local notation "CC" => compactChannel x d n S hS hAb pos anchor hn w hphi mu hReduction

/-- Actual original unweighted ordered finite-jet form used by W01. -/
def sourceForm (m : ℕ) :=
  globalFiniteJetPreInner (R:=(CC).ordered 1) (CC).atlasLaws (CC).connection
    (CC).metric (CC).reference_smooth (CC).lc_smooth (CC).actual_first_covariant m (CC).measure

/-- Actual scalar plus half-exterior genuine-SD finite-jet form used by W02. -/
def targetForm (m : ℕ) :=
  globalExteriorFiniteJetPreInner (CC).atlasLaws (CC).connection (CC).metric
    (CC).reference_smooth (CC).lc_smooth (CC).actual_first_covariant m (CC).measure
    ((CC).ordered 0) (CC).alternating2 ((CC).ordered 2) (CC).hodge

/-- Physical distribution readback with the actual constructed w_C. -/
def W01_source_physical_call := P039OriginalChannelDensity.sourceInsertion_physical_weight CC

/-- Exact original W03 call, including its full source/target core operator. -/
def W01_W02_graph_core_call :=
  Analytic.W03.originalCompactWeightedDifferentialGraph_core
    x d n S hS hAb pos anchor hn w.Q hReduction wC

/-- The literal original target physical pairing call. -/
def W02_target_physical_call := OriginalNativeAnalyticChannel.targetTest_insertion CC

def W01_unweighted_product_norm (m : ℕ) (s : (CC).SourceCore) :=
  P039OriginalChannelDensity.sourceInsertion_norm_sq CC m
    (coreEquiv ((CC).ordered 1).toNativeLinearTransport wC s)

def W02_unweighted_product_norm (m : ℕ) (s : (CC).TargetCore) :=
  P043NativeChannelCores.targetInsertion_norm_sq CC m
    (targetEquiv ((CC).ordered 0) (CC).alternating2 (CC).hodge wC s)

/-- W01's actual receiving input. Inferred proof type preserves the full
literal original norm/graph while avoiding repeated expansion of I13. -/
def W01_actual_input (m : ℕ) (s : (CC).SourceCore)
    (i : w.Q.D7.native.Chart) (K : Set (NativeE w.Q.D7.native.dimension))
    (hK : IsCompact K) (hKi : K⊆w.Q.D7.native.domain i) :=
  And.intro (pairedCompactWeight_minmax x d n S hn hS anchor w hphi mu)
    (And.intro (pairedCompactWeight_finite_jets x d n S hn hS anchor w hphi mu i K hK hKi m)
      (And.intro
        (W01_unweighted_product_norm x d n S hS hAb pos anchor hn w hphi mu hReduction m s)
        (W01_W02_graph_core_call x d n S hS hAb pos anchor hn w hphi mu hReduction m s)))

/-- W02's genuine target norm and physical test at the same actual channel
consume exactly the same constructed compact finite derivative input. -/
def W02_actual_input (m : ℕ) (s t : (CC).TargetCore)
    (i : w.Q.D7.native.Chart) (K : Set (NativeE w.Q.D7.native.dimension))
    (hK : IsCompact K) (hKi : K⊆w.Q.D7.native.domain i) :=
  And.intro (pairedCompactWeight_minmax x d n S hn hS anchor w hphi mu)
    (And.intro (pairedCompactWeight_finite_jets x d n S hn hS anchor w hphi mu i K hK hKi m)
      (And.intro
        (W02_unweighted_product_norm x d n S hS hAb pos anchor hn w hphi mu hReduction m s)
        (W02_target_physical_call x d n S hS hAb pos anchor hn w hphi mu hReduction m s t)))

#print axioms W01_actual_input
#print axioms W02_actual_input
#print axioms W01_W02_graph_core_call
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043N01CompactReceiver
