import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07OriginalDeckGeometry
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07ActualCochainMapsV2
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07PullbackComposition
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 270000
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceActualCapInteriorModel SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261114 ActualCapInteriorProductForms075
open SC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "Mc" => ActualCapInterior x d n hn
local notation "IF" => 𝓡∂ 4
local notation "IM" => 𝓘(ℝ,E4)
local notation "DF" => positiveDeckF x d n
local notation "DM" => positiveDeckM x d n hn

def filledDeckPullback (k : ℕ) : OmegaF x d n hn k →ₗ[ℂ] OmegaF x d n hn k := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact nativeSmoothPullback IF IF (positiveDeckF_smooth x d n hn) k

def ordinaryDeckNative (k : ℕ) :
    ordinaryNativeSubmodule x d n hn k →ₗ[ℂ] ordinaryNativeSubmodule x d n hn k := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  exact nativeSmoothPullback IM IM (positiveDeckM_smooth x d n hn) k

def ordinaryDeckPullback (k : ℕ) : OmegaO x d n hn k →ₗ[ℂ] OmegaO x d n hn k :=
  (toRetainedOrdinary x d n hn k).comp ((ordinaryDeckNative x d n hn k).comp
    (fromRetainedOrdinary x d n hn k))

theorem originalDeck_commutes_restriction (k : ℕ) :
    (restrictionA x d n hn k).comp (filledDeckPullback x d n hn k) =
      (ordinaryDeckPullback x d n hn k).comp (restrictionA x d n hn k) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  let i : Mc → Fc := Subtype.val
  have hi : MDifferentiable IM IF i := (capInterior_inclusion_smooth x d n hn).mdifferentiable (by simp)
  have hF : MDifferentiable IF IF DF := (positiveDeckF_smooth x d n hn).mdifferentiable (by simp)
  have hM : MDifferentiable IM IM DM := (positiveDeckM_smooth x d n hn).mdifferentiable (by simp)
  have hEq : DF ∘ i = i ∘ DM := funext (positiveDeck_restrict x d n hn)
  ext a : 1
  apply Subtype.ext
  change ((rawPullback IF IM i k).comp (rawPullback IF IF DF k)) a.val =
    ((rawPullback IM IM DM k).comp (rawPullback IF IM i k)) a.val
  rw [rawPullback_comp IF IF IM hF hi k,rawPullback_comp IF IM IM hi hM k,hEq]

#print axioms originalDeck_commutes_restriction
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
