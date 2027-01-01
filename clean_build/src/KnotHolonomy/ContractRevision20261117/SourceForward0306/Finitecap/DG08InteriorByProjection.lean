import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08ActualInteriorBranchMouth
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Metric CategoryTheory
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapBranchedCarrier SourceActualCapInteriorModel GC01
open SourceActualBallSmoothAtlas SourceCapCoverChartReadback SourceActualCapCyclicCover
open SourceCapFilledChartedSpace


private theorem ambientHeightPos (p : ClosedBall4) (hp : ‖p.val‖ < 1) :
    0 < ((actualBallAmbientChart p).ambient p.val).ofLp 0 := by
  let e := (actualBallAmbientChart p).ambient
  let U := e.source ∩ ball (0:E4) 1
  let V := e '' U
  have hU : IsOpen U := e.open_source.inter isOpen_ball
  have hV : IsOpen V := e.isOpen_image_of_subset_source hU inter_subset_left
  have hpU : p.val ∈ U := ⟨actualBallAmbientChart_source p,by simpa only [mem_ball,dist_zero_right] using hp⟩
  have hs : V ⊆ range (modelWithCornersEuclideanHalfSpace 4) := by
    rintro z ⟨b,hb,rfl⟩
    have hb' : ‖b‖ < 1 := by simpa only [mem_ball,dist_zero_right] using hb.2
    let q : ClosedBall4 := ⟨b,by simpa only [mem_closedBall,dist_zero_right] using hb'.le⟩
    have hq : q ∈ (chartAt (EuclideanHalfSpace 4) p).source := by
      rw [actualBall_chart_source]
      exact hb.1
    exact ⟨chartAt (EuclideanHalfSpace 4) p q,actualBall_chart_value p q hq⟩
  have hm : e p.val ∈ interior (range (modelWithCornersEuclideanHalfSpace 4)) :=
    by
      apply interior_mono hs
      rw [hV.interior_eq]
      exact ⟨p.val,hpU,rfl⟩
  rw [interior_range_modelWithCornersEuclideanHalfSpace] at hm
  exact hm

/-- Strict physical projection interior is sufficient on *both* kinds of the
current filled-cap chart, including the literal branch axis. -/
theorem actualInterior_of_projection_norm_lt_one
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (z : CapFilledCarrier x d n)
    (hz : ‖(capBranchedProjection x d n z).val‖ < 1) :
    z ∉ actualBoundary x d n hn := by
  cases z with
  | inl a =>
    letI := capFilledChartedSpace x d n hn
    let z := capCoverInclusion x d n a
    let p := capCoverBallProjection x d n a
    change ‖p.val‖ < 1 at hz
    change z ∈ (actualBoundary x d n hn)ᶜ
    have hs : z ∈ (capFilledCoverChart x d n a).source :=
      capFilledCoverChart_mem_source x d n a
    apply (actualChart_interior_iff_normal_positive x d n hn z z hs).mpr
    change 0 < ((modelWithCornersEuclideanHalfSpace 4)
        (capFilledCoverChart x d n a z)).ofLp 0
    rw [capFilledCoverChart_projection_value x d n a z hs]
    change 0 < ((modelWithCornersEuclideanHalfSpace 4)
        (chartAt (EuclideanHalfSpace 4) p p)).ofLp 0
    change 0 < (((chartAt (EuclideanHalfSpace 4) p) p).val).ofLp 0
    rw [actualBall_chart_value p p (mem_chart_source _ _)]
    exact ambientHeightPos p hz
  | inr a =>
    have h : ‖(sourceCap x d).map a‖ < 1 := by
      change ‖(capBranchedProjection x d n (capBranchInclusion x d n a)).val‖ < 1 at hz
      rwa [capBranchedProjection_axis] at hz
    exact actualBranchMouth_mem_interior x d n hn ⟨a,h⟩

/-- Every continuous sphere or radial sheet with its physical projection in the
open original ball therefore factors through the literal current cap interior. -/
def factorThroughActualInteriorByProjection {M : Type} [TopologicalSpace M]
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (f : C(M,CapFilledCarrier x d n))
    (hf : ∀ a, ‖(capBranchedProjection x d n (f a)).val‖ < 1) :
    C(M,ActualCapInterior x d n hn) :=
  interiorEndpoint f (fun a => actualInterior_of_projection_norm_lt_one x d n hn _ (hf a))

theorem factorThroughActualInteriorByProjection_value {M : Type} [TopologicalSpace M]
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (f : C(M,CapFilledCarrier x d n))
    (hf : ∀ a, ‖(capBranchedProjection x d n (f a)).val‖ < 1) (a : M) :
    (factorThroughActualInteriorByProjection x d n hn f hf a).val = f a := rfl

/-- Apply the native criterion to a whole compact source whose projection
is pointwise a radial multiple of the original strictly interior surface.
There is no requirement for the image to fit in a single chart. -/
theorem compactActualInterior_of_radial_projection {M : Type}
    [TopologicalSpace M] [CompactSpace M]
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (f : C(M,CapFilledCarrier x d n))
    (hf : ∀ a, ∃ (p : ActualInteriorMouthSource x d) (r : unitInterval),
      (capBranchedProjection x d n (f a)).val = (r.val : ℝ) • (sourceCap x d).map p.val) :
    ∃ g : C(M,ActualCapInterior x d n hn),
      (∀ a, (g a).val = f a) ∧ IsCompact (range g) := by
  have hnorm (a : M) : ‖(capBranchedProjection x d n (f a)).val‖ < 1 := by
    obtain ⟨p,r,hr⟩ := hf a
    rw [hr,norm_smul,Real.norm_eq_abs,abs_of_nonneg r.property.1]
    refine (mul_le_of_le_one_left (norm_nonneg _) r.property.2).trans_lt ?_
    exact p.property
  let g := factorThroughActualInteriorByProjection x d n hn f hnorm
  exact ⟨g,fun _ => rfl,isCompact_range g.continuous⟩

#print axioms factorThroughActualInteriorByProjection
#print axioms compactActualInterior_of_radial_projection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
