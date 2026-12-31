import KnotHolonomy.Dots.Development.ImmersedCobordism.SourceSheetComplexCharts

/-! # Smooth original-source coordinates and their actual positive orientation -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem sourceSheetComplexChart_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (sourceSheetComplexChart d y b) :=
  (siteSheetCoordinate_smooth _ b).comp (puncturedSource_inclusion_smooth d)

theorem sourceSheetComplexChart_inverse_value_eventuallyEq (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (b : Bool) {u : ℂ}
    (hu : u ∈ (sourceSheetComplexChart d y b).target) :
    (fun v => ((sourceSheetComplexChart d y b).symm v : E2)) =ᶠ[𝓝 u]
      siteSheetParameter (disjointDoublePointSites d y) b := by
  filter_upwards [(sourceSheetComplexChart d y b).open_target.mem_nhds hu] with v hv
  change v ∈ Metric.ball 0 (disjointDoublePointSites d y).radius at hv
  exact sourceSheetComplexInverse_val d y b (by simpa only [Metric.mem_ball, dist_zero_right] using hv)

theorem sourceSheetComplexChart_inverse_smoothAt (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (b : Bool) {u : ℂ}
    (hu : u ∈ (sourceSheetComplexChart d y b).target) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (sourceSheetComplexChart d y b).symm u := by
  rw [ContMDiffAt.iff_comp_isImmersionAtOfComplement
    (puncturedSource_inclusion_immersion d ((sourceSheetComplexChart d y b).symm u))]
  refine ⟨(sourceSheetComplexChart d y b).continuousOn_symm.continuousAt
    ((sourceSheetComplexChart d y b).open_target.mem_nhds hu), ?_⟩
  have hs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞
      (siteSheetParameter (disjointDoublePointSites d y) b) :=
    contMDiff_const.add Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff.contMDiff
  exact (hs u).congr_of_eventuallyEq
    (sourceSheetComplexChart_inverse_value_eventuallyEq d y b hu)

theorem sourceSheetComplexChart_inverse_smoothOn (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (b : Bool) :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (sourceSheetComplexChart d y b).symm
      (sourceSheetComplexChart d y b).target :=
  fun _ hu => (sourceSheetComplexChart_inverse_smoothAt d y b hu).contMDiffWithinAt

/-- Derivative of the actual inverse chart after the unchanged source inclusion. -/
theorem sourceSheetComplexChart_inverse_fderiv_zero (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (b : Bool) :
    fderiv ℝ (fun v => ((sourceSheetComplexChart d y b).symm v : E2)) 0 =
      Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.toContinuousLinearMap := by
  have hu : (0 : ℂ) ∈ (sourceSheetComplexChart d y b).target := by
    change (0 : ℂ) ∈ Metric.ball 0 (disjointDoublePointSites d y).radius
    exact Metric.mem_ball_self (disjointDoublePointSites d y).radius_pos
  rw [(sourceSheetComplexChart_inverse_value_eventuallyEq d y b hu).fderiv_eq]
  exact (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.hasFDerivAt.const_add _).fderiv

theorem sourceSheetComplexChart_inverse_frame_det (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (b : Bool) :
    Matrix.det (fun i j : Fin 2 =>
      (![ (fderiv ℝ (fun v => ((sourceSheetComplexChart d y b).symm v : E2)) 0) 1,
        (fderiv ℝ (fun v => ((sourceSheetComplexChart d y b).symm v : E2)) 0) Complex.I ] j) i) = 1 := by
  rw [sourceSheetComplexChart_inverse_fderiv_zero]
  norm_num [Matrix.det_fin_two, Complex.orthonormalBasisOneI_repr_apply]

end KnotHolonomy.Dots.Development.ImmersedCobordism
