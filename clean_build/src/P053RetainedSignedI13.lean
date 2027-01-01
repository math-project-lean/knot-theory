import P037DeferredProofConversion
import P053RetainedSignedCarriers
import P053RawNegativeDistribution
import P053RawSignedDistribution

/-! All signed I13 orders on the literal retained original geometry.
Positive carriers are the existing actual paired native distributions;
negative carriers are their reciprocal positive-weight strong duals, with
the same native compact-stage-continuous physical distribution. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4096
open Set Function MeasureTheory
open scoped ContDiff Topology ENNReal
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeSobolevCompletion NativePositiveWeights NativePhysicalWeakAction
namespace P053.RetainedSignedI13
open KnotHolonomy.P002I02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
universe u
variable {Knot : Representative} {d : ImmersedDisk Knot} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
attribute [local instance] originalAmbientMeasurableSpace originalAmbientBorelSpace
  originalComplementMeasurableSpace originalComplementBorelSpace
local notation "A" => originalNativeAtlas S
local notation "V" => OriginalNativeColour S
local notation "B" => originalNativeAdjoint S
local notation "C" => originalNativeConnection S hS
local notation "g" => originalNativeMetric S hS
local notation "hC" => originalNativeConnection_colour_smooth S hS
local notation "hΓ" => originalNativeConnection_tangent_smooth S hS
local notation "hCov" => originalNativeConnection_firstArrow S hS
local notation "Lift" => originalNativeAtlas_lift_complete S
local notation "mu" => originalFullMeasure S
local notation "R" => E29RetainedI13.ordered S
local notation "Ra" => E29RetainedI13.alternating S
local notation "H" => E29RetainedI13.hodge S hS
local notation "FS" => E29RetainedI13.orderedForm S hS 1
local notation "FT" => E29RetainedI13.targetForm S hS

variable (w : BaseWeight (originalNativeAtlas S))
def sourceNative (s : ℤ) (u : SourceCarrier S hS w s) : SourceNativeDistributions (R 1) := by
  letI := S.completion.ambientT2
  letI := originalFullMeasure_finiteOnCompacts S hS
  exact RawSignedDistribution.source Lift C g hC hΓ hCov mu 1 (R 1) w s u

def targetNative : (s : ℤ) → TargetCarrier S hS w s → TargetNativeDistributions (R 0) Ra (R 2) H
  | .ofNat _, u => u.val.2
  | .negSucc m, u => by
      letI := S.completion.ambientT2
      letI := originalFullMeasure_finiteOnCompacts S hS
      exact targetDistEquiv (R 0) Ra (R 2) H w (RawNegativeDistribution.target
        Lift C g hC hΓ hCov mu 1 (R 0) Ra (R 2) H (m+1)
        (u.comp (E29RetainedI13.targetTransport S hS (reciprocal w) (m+1)).toContinuousLinearEquiv.toContinuousLinearMap))

theorem source_unitary_native_read (s : ℤ) (u : PhysicalSigned.Carrier FS s)
    (a : E29RetainedI13.sourceCore S) :
    (sourceNative S hS w s (sourceUnitary S hS w s u)).val a =
      PhysicalSigned.distribution FS (sourceDown S hS) s u (coreEquiv (R 1).toNativeLinearTransport w a) := by
  letI := S.completion.ambientT2
  letI := originalFullMeasure_finiteOnCompacts S hS
  p037_exact_deferred (RawSignedDistribution.source_unitary_read Lift C g hC hΓ hCov mu 1 (R 1) w s u a)

theorem target_unitary_native_read (s : ℤ) (u : PhysicalSigned.Carrier FT s)
    (a : E29RetainedI13.targetCore S hS) :
    (targetNative S hS w s (targetUnitary S hS w s u)).val a =
      PhysicalSigned.distribution FT (targetDown S hS) s u (targetEquiv (R 0) Ra H w a) := by
  cases s with
  | ofNat m => rfl
  | negSucc m =>
      exact GlobalI13Signed.dualTransport_original_evaluation
        (E29RetainedI13.targetTransport S hS (reciprocal w) (m+1)) u
        (coreInsertion (FT (m+1)) (targetEquiv (R 0) Ra H w a))

#print axioms sourceDown_core
#print axioms targetDown_core
#print axioms sourceNative
#print axioms targetNative
#print axioms source_unitary_native_read
#print axioms target_unitary_native_read
end P053.RetainedSignedI13
