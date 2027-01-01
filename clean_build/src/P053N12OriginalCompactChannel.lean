import P053N12CompactWeightSameQ
import P053N12OriginalClosedChannel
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
open P036OriginalTargetDensity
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
local notation "hCovC" => P053OriginalGlobal.originalFirstArrow x d n S hS hAb pos anchor hn w.Q hReduction

/-- The unchanged original compact channel constructor at the constructed
same-Q positive weight and proved original reference first-arrow law. -/
def compactChannel : OriginalNativeAnalyticChannel :=
  originalN11CompactChannel x d n S hS hAb pos anchor hn w.Q hReduction hCovC wC

local notation "CC" => compactChannel x d n S hS hAb pos anchor hn w hphi mu hReduction


theorem channel_weight : (CC).weight=wC := rfl

#print axioms compactChannel
#print axioms channel_weight
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043N01CompactReceiver
