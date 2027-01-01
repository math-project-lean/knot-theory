import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07OriginalDeckRestrictionV2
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


theorem filledDeck_chain (k : ℕ) :
    (dFilled x d n hn k).comp (filledDeckPullback x d n hn k) =
    (filledDeckPullback x d n hn (k+1)).comp (dFilled x d n hn k) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact nativeD_pullback IF IF (positiveDeckF_smooth x d n hn) k

theorem ordinaryDeckNative_chain (k : ℕ) :
    (dOrdinaryNative x d n hn k).comp (ordinaryDeckNative x d n hn k) =
      (ordinaryDeckNative x d n hn (k+1)).comp (dOrdinaryNative x d n hn k) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  exact nativeD_pullback IM IM (positiveDeckM_smooth x d n hn) k

theorem ordinaryDeck_chain (k : ℕ) :
    (dOrdinary x d n hn k).comp (ordinaryDeckPullback x d n hn k) =
      (ordinaryDeckPullback x d n hn (k+1)).comp (dOrdinary x d n hn k) := by
  ext a : 1
  have hF := LinearMap.congr_fun (fromRetained_chain x d n hn k) a
  have hT := LinearMap.congr_fun (dOrdinaryNative_eq_retained x d n hn k)
    (ordinaryDeckNative x d n hn k (fromRetainedOrdinary x d n hn k a))
  have hN := LinearMap.congr_fun (ordinaryDeckNative_chain x d n hn k)
    (fromRetainedOrdinary x d n hn k a)
  simp only [LinearMap.comp_apply] at hF hT hN
  simpa only [ordinaryDeckPullback,LinearMap.comp_apply, hN,hF] using hT

#print axioms filledDeck_chain
#print axioms ordinaryDeck_chain
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
