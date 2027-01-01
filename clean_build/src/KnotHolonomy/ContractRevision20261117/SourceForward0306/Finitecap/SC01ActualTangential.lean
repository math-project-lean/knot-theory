import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01NativePullback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01RelativeKernel
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01FiniteDegree
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open GC01

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "F" => Filled x d n
local notation "B" => Boundary x d n hn
local notation "IF" => 𝓡∂ 4
local notation "IB" => 𝓘(ℝ,Fin 3 → ℝ)

def dFilled (k : ℕ) : OmegaF x d n hn k →ₗ[ℂ] OmegaF x d n hn (k+1) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact nativeD (M := F) IF k

def dBoundary (k : ℕ) : OmegaB x d n hn k →ₗ[ℂ] OmegaB x d n hn (k+1) := by
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  exact nativeD (M := B) IB k

def tangentialTrace (k : ℕ) : OmegaF x d n hn k →ₗ[ℂ] OmegaB x d n hn k := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  exact nativeSmoothPullback IF IB (actualBoundary_inclusion_smooth x d n hn) k

theorem trace_val (k : ℕ) (a : OmegaF x d n hn k) :
    (tangentialTrace x d n hn k a).val = rawTangentialTrace x d n hn k a.val := rfl

theorem trace_chain (k : ℕ) :
    (dBoundary x d n hn k).comp (tangentialTrace x d n hn k) =
      (tangentialTrace x d n hn (k+1)).comp (dFilled x d n hn k) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  exact nativeD_pullback IF IB (actualBoundary_inclusion_smooth x d n hn) k

theorem dFilled_sq (k : ℕ) :
    (dFilled x d n hn (k+1)).comp (dFilled x d n hn k) = 0 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact nativeD_sq (M := F) IF k

theorem dBoundary_sq (k : ℕ) :
    (dBoundary x d n hn (k+1)).comp (dBoundary x d n hn k) = 0 := by
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  exact nativeD_sq (M := B) IB k

theorem filledOutOfRange (k : ℕ) (hk : 4 < k) (a : OmegaF x d n hn k) : a = 0 := by
  apply Subtype.ext
  funext p
  exact finiteForm_degree_vanish (E := E4) (by simpa [E4, finrank_euclideanSpace_fin] using hk) (a.val p)

theorem boundaryOutOfRange (k : ℕ) (hk : 3 < k) (a : OmegaB x d n hn k) : a = 0 := by
  apply Subtype.ext
  funext p
  exact finiteForm_degree_vanish (E := Fin 3 → ℝ) (by simpa using hk) (a.val p)

#print axioms dFilled_sq
#print axioms trace_chain
#print axioms trace_val
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
