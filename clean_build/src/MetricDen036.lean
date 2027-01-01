import Mathlib.Geometry.Manifold.MFDeriv.Basic
import KnotHolonomy.ContractRevision20261109.SourceMetricDensityPullback
import LocalPair
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000
namespace Knot036.Tail
open scoped Manifold
open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart


universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M] {k : ℕ}
local notation "eu" => 𝓘(ℝ,Plane)

variable [IsManifold (eu) ∞ M]
local notation "PS" => (Plane × ℝ)
local notation "euS" => 𝓘(ℝ,Plane × ℝ)
local notation "piH" => (eu).prod 𝓘(ℝ,ℝ)
local notation "PSC" n:arg => ((Plane × ℝ) [⋀^Fin n]→L[ℝ] ℂ)

open KnotHolonomy.ContractRevision20261109 SourceMetricDensityPullback SourcePositiveMetricGram
abbrev Metric4 := Plane →L[ℝ] Plane →L[ℝ] ℝ
local notation "bb" => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

def density4 (G : Metric4) : ℝ := metricDensity bb G

theorem density4_cont : Continuous density4 := by
  unfold density4 metricDensity
  apply Continuous.sqrt
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  change Continuous (fun G : Metric4 => G _ _)
  exact (continuous_id.clm_apply continuous_const).clm_apply continuous_const

theorem density4_pos (G : Metric4) (hs : ∀ v w, G v w = G w v)
    (hp : ∀ v, v ≠ 0 → 0 < G v v) : 0 < density4 G :=
  metricDensity_pos bb G hs hp

theorem density4_pull (L : Plane →L[ℝ] Plane) (G H : Metric4)
    (h : ∀ v w, H (L v) (L w) = G v w) :
    density4 G = |L.det| * density4 H := by
  have he : G = metricLinearPullback L H := by
    ext v w
    exact (h v w).symm
  rw [he,density4,metricDensity_linearPullback]
  have he' : (metricBasisMatrix bb L).det = L.det := by
    have hM : metricBasisMatrix bb L = LinearMap.toMatrix bb bb L.toLinearMap := by
      ext i j
      rw [LinearMap.toMatrix_apply]; rfl
    rw [hM,LinearMap.det_toMatrix]
  rw [he']
  rfl

#print axioms density4
#print axioms density4_cont
#print axioms density4_pos
#print axioms density4_pull
end Knot036.Tail
end
