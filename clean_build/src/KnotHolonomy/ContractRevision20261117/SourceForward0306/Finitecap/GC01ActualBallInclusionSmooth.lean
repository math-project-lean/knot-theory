import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualBallAmbientTangent
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109.SourceActualBallSmoothAtlas

/-- Actual canonical ambient inclusion is C-infinity through the ORIGINAL
closed ball boundary, by its genuine ambient inverse-chart expression. -/
theorem actualBall_inclusion_smooth :
    ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersSelf ℝ E4) ∞
      (Subtype.val : ClosedBall4 → E4) := by
  let I := modelWithCornersEuclideanHalfSpace 4
  let J := modelWithCornersSelf ℝ E4
  intro p
  let e := (actualBallAmbientChart p).ambient
  let S := (chartAt (EuclideanHalfSpace 4) p).source
  have hp : p ∈ S := mem_chart_source _ p
  have hext : ContMDiffOn I J ∞ (extChartAt I p) S := contMDiffOn_extChartAt
  have hinv : ContMDiffOn J J ∞ e.symm e.target := (actualBallAmbientChart p).smooth_symm.contMDiffOn
  have hm : MapsTo (extChartAt I p) S e.target := by
    intro q hq
    have hv : extChartAt I p q = e q.val := actualBall_chart_value p q hq
    rw [hv]
    have hqs : q.val ∈ e.source := by
      change q ∈ (chartAt (EuclideanHalfSpace 4) p).source at hq
      rwa [actualBall_chart_source] at hq
    exact e.map_source hqs
  have hc := hinv.comp hext hm
  have hlocal : ContMDiffOn I J ∞ (Subtype.val : ClosedBall4 → E4) S := hc.congr (by
    intro q hq
    have hv : extChartAt I p q = e q.val := actualBall_chart_value p q hq
    change q.val = e.symm (extChartAt I p q)
    rw [hv]
    have hqs : q.val ∈ e.source := by
      change q ∈ (chartAt (EuclideanHalfSpace 4) p).source at hq
      rwa [actualBall_chart_source] at hq
    exact (e.left_inv hqs).symm)
  exact (hlocal p hp).contMDiffAt ((chartAt (EuclideanHalfSpace 4) p).open_source.mem_nhds hp)

#print axioms actualBall_inclusion_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
