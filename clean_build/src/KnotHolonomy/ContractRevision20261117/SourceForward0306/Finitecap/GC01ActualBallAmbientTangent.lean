import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualBallOrientation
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

/-- The canonical ambient inclusion of the ORIGINAL closed ball has a
bijective four-dimensional tangent map, including its boundary. Its local
expression is the actual smooth ambient inverse chart, not a new assumption. -/
theorem actualBall_inclusion_tangent_bijective (p : ClosedBall4) :
    Bijective (mfderiv (modelWithCornersEuclideanHalfSpace 4)
      (modelWithCornersSelf ℝ E4) (Subtype.val : ClosedBall4 → E4) p) := by
  let I := modelWithCornersEuclideanHalfSpace 4
  let J := modelWithCornersSelf ℝ E4
  let e := (actualBallAmbientChart p).ambient
  have hp : p ∈ (chartAt (EuclideanHalfSpace 4) p).source := mem_chart_source _ p
  have hep : p.val ∈ e.source := actualBallAmbientChart_source p
  have hext : p ∈ (extChartAt I p).source := by
    simpa only [extChartAt,OpenPartialHomeomorph.extend_source] using hp
  have hinv := isInvertible_mfderiv_extChartAt (I := I) hext
  have hd := (mdifferentiableOn_extChartAt (I := I) (x := p) p hp).mdifferentiableAt
    ((chartAt (EuclideanHalfSpace 4) p).open_source.mem_nhds hp)
  have hvalue : extChartAt I p p = e p.val := actualBall_chart_value p p hp
  have htarget : extChartAt I p p ∈ e.target := hvalue.symm ▸ e.map_source hep
  have hdi : HasFDerivAt e.symm (fderiv ℝ e.symm (extChartAt I p p)) (extChartAt I p p) :=
    ((((actualBallAmbientChart p).smooth_symm _ htarget).contDiffAt
      (e.open_target.mem_nhds htarget)).differentiableAt (by norm_num)).hasFDerivAt
  have hc := hdi.hasMFDerivAt.comp p hd.hasMFDerivAt
  have heq : (Subtype.val : ClosedBall4 → E4) =ᶠ[𝓝 p]
      (fun q => e.symm (extChartAt I p q)) := by
    filter_upwards [(chartAt (EuclideanHalfSpace 4) p).open_source.mem_nhds hp] with q hq
    have h : extChartAt I p q = e q.val := actualBall_chart_value p q hq
    rw [h]
    have hqs : q.val ∈ e.source := by rwa [actualBall_chart_source] at hq
    exact (e.left_inv hqs).symm
  have he : mfderiv I J (Subtype.val : ClosedBall4 → E4) p =
      (fderiv ℝ e.symm (extChartAt I p p)).comp (mfderiv I J (extChartAt I p) p) :=
    (hc.congr_of_eventuallyEq heq).mfderiv
  rw [he]
  have hi : Injective (fderiv ℝ e.symm (extChartAt I p p)) :=
    smoothLocalChart_differential_injective e.symm
      (actualBallAmbientChart p).smooth_symm (actualBallAmbientChart p).smooth _ htarget
  have hs : Surjective (fderiv ℝ e.symm (extChartAt I p p)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi
  exact ⟨hi.comp hinv.injective,hs.comp hinv.surjective⟩

#print axioms actualBall_inclusion_tangent_bijective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
