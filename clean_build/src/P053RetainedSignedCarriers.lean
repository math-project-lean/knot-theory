import P053E29RetainedI13
import P053RawGlobalI13Signed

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
set_option maxHeartbeats 400000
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
abbrev SourceCarrier : ℤ → Type _
  | .ofNat m => E29RetainedI13.SourceWeighted S hS w m
  | .negSucc m => StrongDual ℝ (E29RetainedI13.SourceWeighted S hS (reciprocal w) (m+1))
abbrev TargetCarrier : ℤ → Type _
  | .ofNat m => E29RetainedI13.TargetWeighted S hS w m
  | .negSucc m => StrongDual ℝ (E29RetainedI13.TargetWeighted S hS (reciprocal w) (m+1))

instance sourceNormed (s : ℤ) : NormedAddCommGroup (SourceCarrier S hS w s) := by
  cases s <;> dsimp [SourceCarrier] <;> infer_instance
instance sourceNormedSpace (s : ℤ) : NormedSpace ℝ (SourceCarrier S hS w s) := by
  cases s <;> dsimp [SourceCarrier] <;> infer_instance
instance targetNormed (s : ℤ) : NormedAddCommGroup (TargetCarrier S hS w s) := by
  cases s <;> dsimp [TargetCarrier] <;> infer_instance
instance targetNormedSpace (s : ℤ) : NormedSpace ℝ (TargetCarrier S hS w s) := by
  cases s <;> dsimp [TargetCarrier] <;> infer_instance

def sourceUnitary (s : ℤ) : PhysicalSigned.Carrier FS s ≃ₗᵢ[ℝ] SourceCarrier S hS w s := by
  cases s with
  | ofNat m => exact E29RetainedI13.sourceTransport S hS w m
  | negSucc m => exact GlobalI13Signed.dualTransport (E29RetainedI13.sourceTransport S hS (reciprocal w) (m+1))
def targetUnitary (s : ℤ) : PhysicalSigned.Carrier FT s ≃ₗᵢ[ℝ] TargetCarrier S hS w s := by
  cases s with
  | ofNat m => exact E29RetainedI13.targetTransport S hS w m
  | negSucc m => exact GlobalI13Signed.dualTransport (E29RetainedI13.targetTransport S hS (reciprocal w) (m+1))

omit w in
def sourceDown (m : ℕ) : completedCore (FS m) →L[ℝ] completedCore (FS 0) := by
  letI := S.completion.ambientT2
  letI := originalFullMeasure_finiteOnCompacts S hS
  exact RawGlobalI13.orderedOrderMap Lift C g hC hΓ hCov mu (R 1) 1 0 m (Nat.zero_le m)
omit w in
def targetDown (m : ℕ) : completedCore (FT m) →L[ℝ] completedCore (FT 0) := by
  letI := S.completion.ambientT2
  letI := originalFullMeasure_finiteOnCompacts S hS
  exact RawGlobalI13.targetOrderMap Lift C g hC hΓ hCov mu (R 0) Ra (R 2) H 1 0 m (Nat.zero_le m)

theorem sourceDown_core (m : ℕ) (a : E29RetainedI13.sourceCore S) :
    sourceDown S hS m (coreInsertion (FS m) a) = coreInsertion (FS 0) a := by
  letI := S.completion.ambientT2
  letI := originalFullMeasure_finiteOnCompacts S hS
  exact RawGlobalI13.orderedOrderMap_core Lift C g hC hΓ hCov mu (R 1) 1 0 m (Nat.zero_le m) a

theorem targetDown_core (m : ℕ) (a : E29RetainedI13.targetCore S hS) :
    targetDown S hS m (coreInsertion (FT m) a) = coreInsertion (FT 0) a := by
  letI := S.completion.ambientT2
  letI := originalFullMeasure_finiteOnCompacts S hS
  exact RawGlobalI13.targetOrderMap_core Lift C g hC hΓ hCov mu (R 0) Ra (R 2) H 1 0 m (Nat.zero_le m) a

#print axioms sourceUnitary
#print axioms targetUnitary
#print axioms sourceDown_core
#print axioms targetDown_core
end P053.RetainedSignedI13
