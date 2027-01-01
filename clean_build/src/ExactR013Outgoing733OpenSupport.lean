import Halfspace733OpenVolume
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff
open scoped ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (hn : 0<n) (k : Circle)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
variable (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (sigma : Measure (CapFilledCarrier x d n)) (nu : Measure ClosedBall4)
    (W : TopologicalSpace.Opens (CapFilledCarrier x d n)) (V : TopologicalSpace.Opens ClosedBall4)
    (tuple : ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V)

open SourceCornerChartMeasure SourceChartMetricDensity SourceCornerChartImageMeasure SourceCornerChartNullMeasure
include tuple
theorem exactR013Outgoing733_sigma_open_pos
    (U : Set (CapFilledCarrier x d n)) (hU : IsOpen U) (hne : U.Nonempty) :
    0 < sigma U := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  obtain ⟨p,hp⟩ := hne
  let e := chartAt (EuclideanHalfSpace 4) p
  let O := e '' (e.source ∩ U)
  have ho : IsOpen O := e.isOpen_image_source_inter hU
  have hnO : O.Nonempty := ⟨e p,p,⟨mem_chart_source _ p,hp⟩,rfl⟩
  have positive := halfspace733_open_image_volume_pos O ho hnO
  have sub : (𝓡∂ 4) '' O ⊆ (cornerChartPoint (𝓡∂ 4) p) ⁻¹' U ∩
      cornerChartTarget (𝓡∂ 4) p := by
    rintro _ ⟨z,⟨q,⟨hqs,hqu⟩,rfl⟩,rfl⟩
    constructor
    · change e.symm ((𝓡∂ 4).symm ((𝓡∂ 4) (e q))) ∈ U
      rw [ModelWithCorners.left_inv,e.left_inv hqs]
      exact hqu
    · exact ⟨e q,e.map_source hqs,rfl⟩
  apply bot_lt_iff_ne_bot.mpr
  intro zero
  have localzero : sigma (U ∩ e.source)=0 := measure_mono_null inter_subset_left zero
  have z := (exactR013Outgoing725_chart_null_iff x d n S hn k g sigma nu W V tuple p U hU.measurableSet).mp localzero
  exact (ne_of_gt positive) (measure_mono_null sub z)
#print axioms exactR013Outgoing733_sigma_open_pos
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
