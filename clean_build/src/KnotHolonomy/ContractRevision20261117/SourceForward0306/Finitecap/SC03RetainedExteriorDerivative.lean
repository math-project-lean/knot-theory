import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03LocalNativeDConsumesSC02
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114
open ActualCapInteriorProductForms075 ActualCapComplexGlobalD029 ActualCapComplexLinearDifferential030
open SC02

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualCapInterior x d n hn
local notation "I4" => 𝓘(ℝ,E4)
local notation "Forms" => capComplexSmoothSubmodule x d n hn
local notation "C" => sc02Chart x d n hn

def retainedCoordinate (k : ℕ) (a : Forms k) (p : M) (z : E4) :
    E4 [⋀^Fin k]→L[ℝ] ℂ := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  let c := chartAt E4 p
  exact (a.val (c.symm z)).compContinuousLinearMap
    (mfderiv I4 I4 c.symm z ∘SL (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)

theorem retainedCoordinate_smooth (k : ℕ) (a : Forms k) (p : M) :
    ContDiffOn ℝ ∞ (retainedCoordinate x d n hn k a p) (C p).target := a.property p

theorem retainedD_coordinate (k : ℕ) (a : Forms k) (p : M) (z : E4)
    (hz : z ∈ (C p).target) :
    retainedCoordinate x d n hn (k+1) (capComplexDLinear x d n hn k a) p z =
      extDerivWithin (retainedCoordinate x d n hn k a p) (C p).target z :=
  complexAssembledD_coordinate x d n hn k a.val a.property p z hz

def retainedSupport (k : ℕ) (a : Forms k) : Set M := closure {p | a.val p ≠ 0}

theorem retainedSupport_isClosed (k : ℕ) (a : Forms k) :
    IsClosed (retainedSupport x d n hn k a) := isClosed_closure

theorem retainedCoordinate_eq_zero (k : ℕ) (a : Forms k) (p : M) (z : E4)
    (h : a.val ((C p).symm z) = 0) : retainedCoordinate x d n hn k a p z = 0 := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  let c := chartAt E4 p
  change (a.val (c.symm z)).compContinuousLinearMap
    (mfderiv I4 I4 c.symm z ∘SL (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap) = 0
  change a.val (c.symm z) = 0 at h
  rw [h]
  rfl

theorem retainedTopCoefficient_eq_eval (a : Forms 4) (p : M) (z : E4) :
    originalTopCoefficient x d n hn a p z =
      retainedCoordinate x d n hn 4 a p z (fun j : Fin 4 => EuclideanSpace.single j (1 : ℝ)) := by
  unfold originalTopCoefficient
  have h : (fun j : Fin 4 => EuclideanSpace.single j (1 : ℝ)) =
      (fun j : Fin 4 => EuclideanSpace.basisFun (Fin 4) ℝ j) := by
    funext j
    exact (EuclideanSpace.basisFun_apply (𝕜 := ℝ) (ι := Fin 4) j).symm
  rw [h]
  rfl

#print axioms retainedD_coordinate
#print axioms retainedTopCoefficient_eq_eval
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
