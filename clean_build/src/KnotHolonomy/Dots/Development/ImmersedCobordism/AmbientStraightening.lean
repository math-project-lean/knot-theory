import KnotHolonomy.Dots.Development.ImmersedCobordism.AmbientCoordinates

/-!
# Constructed orientation-positive local ambient straightening

A completed derivative determines an actual smooth map on E4. The inverse
function theorem supplies its local smooth inverse. No straightening or positive
Jacobian conclusion is inserted as an assumption about the supplied disk.
-/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

/-- The first two literal Euclidean coordinates. -/
def sourceProjection : E4 →L[ℝ] E2 :=
  (ContinuousLinearMap.fst ℝ E2 E2).comp splitFour.toContinuousLinearMap

@[simp] theorem sourceProjection_sourcePlane (u : E2) : sourceProjection (sourcePlane u) = u := by
  change (splitFour (sourcePlane u)).1 = u
  rw [splitFour_sourcePlane]

/-- The actual nonlinear extension of the disk patch in the selected normal directions. -/
def ambientExtension (d : ImmersedDisk K) (p : E2) (T : E4 ≃L[ℝ] E4) (v : E4) : E4 :=
  d.map (p + sourceProjection v) + T (v - sourcePlane (sourceProjection v))

@[simp] theorem ambientExtension_zero (d : ImmersedDisk K) (p : E2) (T : E4 ≃L[ℝ] E4) :
    ambientExtension d p T 0 = d.map p := by simp [ambientExtension]

@[simp] theorem ambientExtension_sourcePlane (d : ImmersedDisk K) (p : E2)
    (T : E4 ≃L[ℝ] E4) (u : E2) :
    ambientExtension d p T (sourcePlane u) = d.map (p + u) := by
  simp [ambientExtension]

theorem ambientExtension_smooth (d : ImmersedDisk K) (p : E2) (T : E4 ≃L[ℝ] E4) :
    ContDiff ℝ ∞ (ambientExtension d p T) := by
  exact (d.smooth.comp (contDiff_const.add sourceProjection.contDiff)).add
    (T.contDiff.comp (contDiff_id.sub (sourcePlane.contDiff.comp sourceProjection.contDiff)))

/-- The derivative really is the chosen completion, by its proved source-plane agreement. -/
theorem ambientExtension_hasFDerivAt (d : ImmersedDisk K) (p : E2) (T : E4 ≃L[ℝ] E4)
    (hT : ∀ u, T (sourcePlane u) = fderiv ℝ d.map p u) :
    HasFDerivAt (ambientExtension d p T) T.toContinuousLinearMap 0 := by
  have hfirst : HasFDerivAt (fun v : E4 => d.map (p + sourceProjection v))
      ((fderiv ℝ d.map p).comp sourceProjection) 0 := by
    have hD : HasFDerivAt d.map (fderiv ℝ d.map p) (p + sourceProjection 0) := by
      simpa using (d.smooth.differentiable (by simp) p).hasFDerivAt
    exact HasFDerivAt.comp (f := fun v : E4 => p + sourceProjection v)
      (g := d.map) 0 hD (sourceProjection.hasFDerivAt.const_add p)
  have hnormal : HasFDerivAt (fun v : E4 => T (v - sourcePlane (sourceProjection v)))
      (T.toContinuousLinearMap.comp
        (ContinuousLinearMap.id ℝ E4 - sourcePlane.comp sourceProjection)) 0 :=
    T.hasFDerivAt.comp 0
      ((hasFDerivAt_id 0).sub (sourcePlane.hasFDerivAt.comp 0 sourceProjection.hasFDerivAt))
  have hsum : (fderiv ℝ d.map p).comp sourceProjection +
      T.toContinuousLinearMap.comp (ContinuousLinearMap.id ℝ E4 - sourcePlane.comp sourceProjection) =
      T.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    change fderiv ℝ d.map p (sourceProjection v) + T (v - sourcePlane (sourceProjection v)) = T v
    rw [map_sub, hT]
    abel
  have hderiv := hfirst.add hnormal
  rw [hsum] at hderiv
  exact hderiv

/-- A smooth positively oriented actual ambient chart, agreeing with the literal disk
on the standard source plane and taking its whole target into the open unit four-ball. -/
theorem exists_positive_ambient_chart (d : ImmersedDisk K) {p : E2} (hp : p ∈ interiorD2) :
    ∃ (T : E4 ≃L[ℝ] E4) (e : OpenPartialHomeomorph E4 E4),
      (∀ v, e v = ambientExtension d p T v) ∧
      0 ∈ e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ v ∈ e.source, 0 < LinearMap.det (fderiv ℝ e v).toLinearMap) ∧
      e.target ⊆ Metric.ball (0 : E4) 1 ∧
      (∀ u, e (sourcePlane u) = d.map (p + u)) := by
  obtain ⟨T, hT, hpos⟩ := exists_positive_completion (fderiv ℝ d.map p)
    (d.regular p (interiorD2_subset_closedD2 hp))
  let F := ambientExtension d p T
  have hF := ambientExtension_smooth d p T
  have hFderiv := ambientExtension_hasFDerivAt d p T hT
  obtain ⟨e₀, he₀, hzero, hs, ht⟩ :=
    KnotHolonomy.Unknotting.DiagramEquivalence.exists_smooth_inverse_chart hF T hFderiv
  let U : Set E4 := {v | 0 < LinearMap.det (fderiv ℝ F v).toLinearMap} ∩
    F ⁻¹' Metric.ball (0 : E4) 1
  have hU : IsOpen U := by
    apply IsOpen.inter
    · exact isOpen_lt continuous_const
        (ContinuousLinearMap.continuous_det.comp (hF.continuous_fderiv (by simp)))
    · exact Metric.isOpen_ball.preimage hF.continuous
  have hzeroU : (0 : E4) ∈ U := by
    refine ⟨?_, ?_⟩
    · change 0 < LinearMap.det (fderiv ℝ (ambientExtension d p T) 0).toLinearMap
      rw [hFderiv.fderiv]
      exact hpos
    · simpa [F, dist_zero_right] using d.interior_mem p hp
  let e := e₀.restrOpen U hU
  have he : ∀ v, e v = F v := he₀
  refine ⟨T, e, he, ⟨hzero, hzeroU⟩, hs.mono inter_subset_left,
    ht.mono (fun _ h => h.1), ?_, ?_, ?_⟩
  · intro v hv
    have hfe : (e : E4 → E4) = F := funext he
    rw [hfe]
    exact hv.2.1
  · intro y hy
    have h := (e.map_target hy).2.2
    change F (e.symm y) ∈ Metric.ball (0 : E4) 1 at h
    rw [← he, e.right_inv hy] at h
    exact h
  · intro u
    rw [he]
    exact ambientExtension_sourcePlane d p T u

end KnotHolonomy.Dots.Development.ImmersedCobordism
