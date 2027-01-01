import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01OrdinaryChartIdentity
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01ActualTangential
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261114 ActualCapInteriorProductForms075
open SC02 SC03

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "MI" => ActualCapInterior x d n hn
local notation "I4" => 𝓘(ℝ,E4)
local notation "IF" => 𝓡∂ 4
local notation "C" => sc02Chart x d n hn

def toRetainedOrdinary (k : ℕ) :
    ordinaryNativeSubmodule x d n hn k →ₗ[ℂ] OmegaO x d n hn k :=
  ((ordinaryNativeSubmodule x d n hn k).subtype).codRestrict (OmegaO x d n hn k) (fun a => by
    rw [← ordinaryNativeSubmodule_eq x d n hn k]
    exact a.property)

def dOrdinaryNative (k : ℕ) :
    ordinaryNativeSubmodule x d n hn k →ₗ[ℂ] ordinaryNativeSubmodule x d n hn (k+1) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  exact nativeD (M := MI) I4 k

theorem dOrdinaryNative_eq_retained (k : ℕ) :
    (dOrdinary x d n hn k).comp (toRetainedOrdinary x d n hn k) =
      (toRetainedOrdinary x d n hn (k+1)).comp (dOrdinaryNative x d n hn k) := by
  ext a : 1
  apply Subtype.ext
  funext p
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  let z := (extChartAt I4 p) p
  have hz : z ∈ (extChartAt I4 p).target := (extChartAt I4 p).map_source (mem_extChartAt_source p)
  have hzc : z ∈ (C p).target := ordinaryNativeTarget x d n hn p ▸ hz
  let b := toRetainedOrdinary x d n hn k a
  apply nativeCoordinate_center_injective I4 _ p
  change nativeCoordinate I4 (k+1) (dOrdinary x d n hn k b).val p z =
    nativeCoordinate I4 (k+1) (dOrdinaryNative x d n hn k a).val p z
  rw [show nativeCoordinate I4 (k+1) (dOrdinaryNative x d n hn k a).val p z =
      extDerivWithin (nativeCoordinate I4 k a.val p) (extChartAt I4 p).target z from
      nativeCoordinate_nativeRawD I4 k a p z hz]
  rw [ordinaryNativeCoordinate x d n hn (k+1) _ p]
  change retainedCoordinate x d n hn (k+1) (dOrdinary x d n hn k b) p z = _
  rw [retainedD_coordinate x d n hn k b p z hzc, ordinaryNativeTarget x d n hn p,
    ordinaryNativeCoordinate x d n hn k a.val p]
  rfl

def filledInteriorSmoothPullback (k : ℕ) :
    OmegaF x d n hn k →ₗ[ℂ] ordinaryNativeSubmodule x d n hn k := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  exact nativeSmoothPullback IF I4 (capInterior_inclusion_smooth x d n hn) k

def filledInteriorRestriction (k : ℕ) : OmegaF x d n hn k →ₗ[ℂ] OmegaO x d n hn k :=
  (toRetainedOrdinary x d n hn k).comp (filledInteriorSmoothPullback x d n hn k)

theorem filledInteriorSmoothPullback_chain (k : ℕ) :
    (dOrdinaryNative x d n hn k).comp (filledInteriorSmoothPullback x d n hn k) =
      (filledInteriorSmoothPullback x d n hn (k+1)).comp (dFilled x d n hn k) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  exact nativeD_pullback IF I4 (capInterior_inclusion_smooth x d n hn) k

theorem filledInteriorRestriction_chain (k : ℕ) :
    (dOrdinary x d n hn k).comp (filledInteriorRestriction x d n hn k) =
      (filledInteriorRestriction x d n hn (k+1)).comp (dFilled x d n hn k) := by
  unfold filledInteriorRestriction
  rw [← LinearMap.comp_assoc, dOrdinaryNative_eq_retained,
    LinearMap.comp_assoc, filledInteriorSmoothPullback_chain, ← LinearMap.comp_assoc]

#print axioms dOrdinaryNative_eq_retained
#print axioms filledInteriorRestriction_chain
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
