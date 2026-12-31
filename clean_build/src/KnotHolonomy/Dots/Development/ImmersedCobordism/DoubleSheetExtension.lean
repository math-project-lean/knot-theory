import KnotHolonomy.Dots.Development.ImmersedCobordism.DoublePointCoordinates

/-! # A genuine ambient inverse chart simultaneously straightening the two actual sheets -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

/-- The literal nonlinear extension determined by both actual sheets. -/
def doubleSheetExtension (d : ImmersedDisk K) (p q : E2) (v : E4) : E4 :=
  d.map (p + sourceProjection v) + d.map (q + secondProjection v) - d.map p

theorem doubleSheetExtension_smooth (d : ImmersedDisk K) (p q : E2) :
    ContDiff ℝ ∞ (doubleSheetExtension d p q) :=
  ((d.smooth.comp (contDiff_const.add sourceProjection.contDiff)).add
    (d.smooth.comp (contDiff_const.add secondProjection.contDiff))).sub contDiff_const

@[simp] theorem doubleSheetExtension_zero (d : ImmersedDisk K) (p q : E2) :
    doubleSheetExtension d p q 0 = d.map q := by simp [doubleSheetExtension]

theorem doubleSheetExtension_first (d : ImmersedDisk K) {p q : E2}
    (hpq : d.map p = d.map q) (u : E2) :
    doubleSheetExtension d p q (sourcePlane u) = d.map (p + u) := by
  simp only [doubleSheetExtension, sourceProjection_sourcePlane, secondProjection_sourcePlane, add_zero]
  rw [← hpq]
  abel

theorem doubleSheetExtension_second (d : ImmersedDisk K) (p q : E2) (u : E2) :
    doubleSheetExtension d p q (secondPlane u) = d.map (q + u) := by
  simp only [doubleSheetExtension, sourceProjection_secondPlane, secondProjection_secondPlane, add_zero]
  abel

/-- The actual derivative is the fixed ordered sum of the two sheet differentials. -/
theorem doubleSheetExtension_hasFDerivAt (d : ImmersedDisk K) (p q : E2) :
    HasFDerivAt (doubleSheetExtension d p q) (doubleSheetDifferential d.map p q) 0 := by
  have hp : HasFDerivAt (fun v : E4 => d.map (p + sourceProjection v))
      ((fderiv ℝ d.map p).comp sourceProjection) 0 := by
    have hD : HasFDerivAt d.map (fderiv ℝ d.map p) (p + sourceProjection 0) := by
      simpa using (d.smooth.differentiable (by simp) p).hasFDerivAt
    exact HasFDerivAt.comp (f := fun v : E4 => p + sourceProjection v) (g := d.map)
      0 hD (sourceProjection.hasFDerivAt.const_add p)
  have hq : HasFDerivAt (fun v : E4 => d.map (q + secondProjection v))
      ((fderiv ℝ d.map q).comp secondProjection) 0 := by
    have hD : HasFDerivAt d.map (fderiv ℝ d.map q) (q + secondProjection 0) := by
      simpa using (d.smooth.differentiable (by simp) q).hasFDerivAt
    exact HasFDerivAt.comp (f := fun v : E4 => q + secondProjection v) (g := d.map)
      0 hD (secondProjection.hasFDerivAt.const_add q)
  exact (hp.add hq).sub_const (d.map p)

theorem doubleSheetExtension_jacobian_zero (d : ImmersedDisk K) (p q : E2) :
    LinearMap.det (fderiv ℝ (doubleSheetExtension d p q) 0).toLinearMap =
      doublePointDeterminant d.map p q := by
  rw [(doubleSheetExtension_hasFDerivAt d p q).fderiv, doubleSheetDifferential_det]

/-- Actual transversality supplies the inverse chart. Its coordinate order keeps
both sheet orientations unchanged, so its Jacobian has the frozen determinant's
sign, whether positive or negative. No preferred sign is assumed. -/
theorem exists_double_sheet_chart (d : ImmersedDisk K) {p q : E2}
    (hp : p ∈ interiorD2) (hq : q ∈ interiorD2) (hne : p ≠ q) (hpq : d.map p = d.map q) :
    ∃ e : OpenPartialHomeomorph E4 E4,
      (∀ v, e v = doubleSheetExtension d p q v) ∧
      (0 : E4) ∈ e.source ∧ ContDiff ℝ ∞ e ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      e.target ⊆ Metric.ball (0 : E4) 1 ∧
      (∀ u, e (sourcePlane u) = d.map (p + u)) ∧
      (∀ u, e (secondPlane u) = d.map (q + u)) ∧
      (∀ v ∈ e.source,
        0 < doublePointDeterminant d.map p q * LinearMap.det (fderiv ℝ e v).toLinearMap) := by
  have hdet := d.transverse p hp q hq hne hpq
  let F := doubleSheetExtension d p q
  let L : E4 ≃L[ℝ] E4 :=
    (LinearEquiv.ofBijective (doubleSheetDifferential d.map p q).toLinearMap
      (doubleSheetDifferential_bijective d.map p q hdet)).toContinuousLinearEquiv
  have hF : ContDiff ℝ ∞ F := doubleSheetExtension_smooth d p q
  obtain ⟨e₀, he₀, h0, hes, hei⟩ :=
    KnotHolonomy.Unknotting.DiagramEquivalence.exists_smooth_inverse_chart hF L
      (doubleSheetExtension_hasFDerivAt d p q)
  have he₀eq : (e₀ : E4 → E4) = F := funext he₀
  let U : Set E4 := {v | 0 < doublePointDeterminant d.map p q * LinearMap.det (fderiv ℝ F v).toLinearMap} ∩
    F ⁻¹' Metric.ball (0 : E4) 1
  have hU : IsOpen U := by
    exact (isOpen_lt continuous_const
      (continuous_const.mul (ContinuousLinearMap.continuous_det.comp (hF.continuous_fderiv (by simp))))).inter
      (Metric.isOpen_ball.preimage hF.continuous)
  have h0U : (0 : E4) ∈ U := by
    constructor
    · change 0 < doublePointDeterminant d.map p q *
        LinearMap.det (fderiv ℝ (doubleSheetExtension d p q) 0).toLinearMap
      rw [doubleSheetExtension_jacobian_zero]
      exact mul_self_pos.mpr hdet
    · change doubleSheetExtension d p q 0 ∈ Metric.ball (0 : E4) 1
      rw [doubleSheetExtension_zero]
      simpa only [Metric.mem_ball, dist_zero_right] using d.interior_mem q hq
  let e := e₀.restrOpen U hU
  have he : ∀ v, e v = F v := he₀
  have heq : (e : E4 → E4) = F := funext he
  refine ⟨e, he, ⟨h0, h0U⟩, by rwa [heq], hei.mono inter_subset_left, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have hh := (e.map_target hy).2.2
    change F (e.symm y) ∈ Metric.ball (0 : E4) 1 at hh
    rw [← he, e.right_inv hy] at hh
    exact hh
  · intro u
    rw [he]
    exact doubleSheetExtension_first d hpq u
  · intro u
    rw [he]
    exact doubleSheetExtension_second d p q u
  · intro v hv
    rw [heq]
    exact hv.2.1

end KnotHolonomy.Dots.Development.ImmersedCobordism
