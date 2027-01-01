import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01NativeCarrier
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01Ordinary
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114 ActualCapInteriorProductForms075 ActualCapComplexLinearDifferential030
open SC02 SC03

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "MI" => ActualCapInterior x d n hn
local notation "I4" => 𝓘(ℝ,E4)
local notation "C" => sc02Chart x d n hn

theorem ordinaryNativeTarget (p : MI) :
    letI := capInteriorEuclideanChartedSpace x d n hn
    (extChartAt I4 p).target = (C p).target := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  simp [sc02Chart, extChartAt]

abbrev OrdinaryPointForms (k : ℕ) :=
  letI := capInteriorEuclideanChartedSpace x d n hn
  PointForms (M := MI) I4 k

def ordinaryNativeSubmodule (k : ℕ) : Submodule ℂ (OrdinaryPointForms x d n hn k) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  exact NativeSmooth (M := MI) I4 k

theorem ordinaryNativeCoordinate (k : ℕ)
    (a : OrdinaryPointForms x d n hn k) (p : MI) :
    letI := capInteriorEuclideanChartedSpace x d n hn
    nativeCoordinate I4 k a p = fun z =>
      (a ((C p).symm z)).compContinuousLinearMap
        (mfderiv I4 I4 (C p).symm z ∘SL
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  funext z
  unfold nativeCoordinate
  dsimp only
  rw [show range I4 = univ by simp, mfderivWithin_univ]
  rfl

/-- The extension to genuine native halfspace/ordinary forms does not
change the retained ordinary module: it is the same smoothness test. -/
theorem ordinaryNativeSubmodule_eq (k : ℕ) :
    ordinaryNativeSubmodule x d n hn k = OmegaO x d n hn k := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  ext a
  change (∀ p : MI, ContDiffOn ℝ ∞ (nativeCoordinate I4 k a p) (extChartAt I4 p).target) ↔
    (∀ p : MI, ContDiffOn ℝ ∞ (fun z =>
      (a ((C p).symm z)).compContinuousLinearMap (mfderiv I4 I4 (C p).symm z ∘SL
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)) (C p).target)
  constructor <;> intro h p
  · simpa only [ordinaryNativeCoordinate x d n hn k a p, ordinaryNativeTarget x d n hn p] using h p
  · rw [ordinaryNativeCoordinate x d n hn k a p, ordinaryNativeTarget x d n hn p]
    exact h p

#print axioms ordinaryNativeSubmodule_eq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
