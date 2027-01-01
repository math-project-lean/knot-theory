import MetricDen036
import TopLocal036
import MetricCover036
import CapFrames036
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
open Set
open Filter
open Function
open MeasureTheory
open Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart
open Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace
open KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets
open NativeInvariantSmoothing
open P038Geometry


open SC01
open Manifold
open scoped Manifold
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M] {k : ℕ}
local notation "eu" => 𝓘(ℝ,Plane)

variable [IsManifold (eu) ∞ M]
local notation "PS" => (Plane × ℝ)
local notation "euS" => 𝓘(ℝ,Plane × ℝ)
local notation "piH" => (eu).prod 𝓘(ℝ,ℝ)
local notation "PSC" n:arg => ((Plane × ℝ) [⋀^Fin n]→L[ℝ] ℂ)

open KnotHolonomy.ContractRevision20261109
open SourcePositiveMetricGram
open SourceMetricDensityPullback
local notation "bb" => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
theorem frame_volume (G : Metric4) (R : Frame4)
    (hd : 0 < ((bb).toMatrix (frameVector R)).det)
    (hg : ∀ i j, G (frameVector R i) (frameVector R j) = if i = j then 1 else 0) :
    0 < R.toContinuousLinearMap.det ∧ density4 G * R.toContinuousLinearMap.det = 1 := by
  let L : Plane →L[ℝ] Plane := R.toContinuousLinearMap
  have he : LinearMap.toMatrix bb bb L.toLinearMap = (bb).toMatrix (frameVector R) := by
    ext i j
    simp only [LinearMap.toMatrix_apply,Module.Basis.toMatrix_apply,frameVector,unit,
      OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]; rfl
  have hp : 0 < L.det := by
    rw [← he,LinearMap.det_toMatrix] at hd
    exact hd
  refine ⟨hp,?_⟩
  have h : SourcePositiveMetricGram.metricGram bb (metricLinearPullback L G) = 1 := by
    ext i j
    rw [Matrix.one_apply]
    change G (R (bb i)) (R (bb j)) = _
    simp only [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
    exact hg i j
  have hh : density4 (metricLinearPullback L G) = 1 := by
    unfold density4 metricDensity
    rw [h,Matrix.det_one,Real.sqrt_one]
  rw [density4_pull L _ G (fun _ _ => rfl),abs_of_pos hp,mul_comm] at hh
  exact hh

#print axioms frame_volume
end Knot036.Tail
end
