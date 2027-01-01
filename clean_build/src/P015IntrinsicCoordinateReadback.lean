import P015NativeIsometrySmoothing

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceActualCapInteriorModel
open KnotHolonomy.Dots.SharedGeometry
open GG02 GC03

section Generic
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The real intrinsic distance is exactly the infimum of the original path
cost set, including the empty-path case. -/
theorem original_ambientIntrinsic_toReal
    (g : ∀ q : M, TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (U : Set M) (a b : M) :
    (ambientIntrinsic I g U a b).toReal = sInf {l : ℝ | ambientPathLength I g U a b l} := by
  unfold ambientIntrinsic
  rw [ENNReal.toReal_iInf (fun _ => ENNReal.ofReal_ne_top)]
  simp_rw [ENNReal.toReal_ofReal (ambientPathLength_nonneg I (Subtype.property _))]
  change sInf (range (fun l : {l : ℝ | ambientPathLength I g U a b l} => l.val)) = _
  congr 1
  exact Subtype.range_coe
end Generic

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
variable (B : GG41OriginalSelection x d n S hn anchor)

/-- The GC05 metric distance is the real readout of the SAME original native
cap intrinsic distance in the genuine original chart. -/
theorem outgoingSameCapMetricCoeff_distance
    (r : capInteriorOpen x d n hn) (O : Set (Coord 4))
    (hO : O ⊆ (outgoing877CoordinateChart x d n hn r original891TargetFrame).source)
    (a b : Coord 4) (ha : a∈O) (hb : b∈O) :
    letI := capFilledChartedSpace x d n hn
    let j := outgoing877CoordinateChart x d n hn r original891TargetFrame
    (ambientIntrinsic (modelWithCornersEuclideanHalfSpace 4) B.g (j '' O) (j a) (j b)).toReal =
      GC06.intrinsicBoxDistance (outgoingSameCapMetricCoeff x d n S hn anchor B r) O a b := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro j
  rw [original_ambientIntrinsic_toReal]
  unfold GC06.intrinsicBoxDistance
  congr 1
  ext l
  exact (outgoing877_chart_all_costs x d n hn r original891TargetFrame B.g O hO a b ha hb l).symm.trans
    GC06.piecewise_iff_unit866.symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
