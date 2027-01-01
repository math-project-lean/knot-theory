import SC25ChartCubeChain
import SC25CalibrationCoefficient

/-! Exact dilation/translation change of variables from the actual unit
cube coordinates to SC09's Euclidean volume and frame. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set MeasureTheory Manifold
open scoped Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SC01 SC09

/-- The Pi-to-Euclidean map preserves exactly the original Lebesgue
volume. Positive dilation contributes its fourth power once. -/
theorem affine_integral (b : E4) (r : ℝ) (hr : 0 < r) (f : E4 → ℂ) :
    (∫ y : IF01.Coordinates 4, r ^ 4 • f (b + r • coordinatesToE4 y)) = ∫ z, f z := by
  rw [integral_smul]
  have h := (PiLp.volume_preserving_toLp (Fin 4)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).measurableEmbedding
    (fun z : E4 => f (b + r • z))
  change (∫ y : IF01.Coordinates 4, f (b + r • coordinatesToE4 y)) = _ at h
  rw [h]
  have hd := MeasureTheory.Measure.integral_comp_smul volume (fun z : E4 => f (b + z)) r
  change (∫ z : E4, f (b + r • z)) = _ at hd
  rw [hd, integral_add_left_eq_self, smul_smul]
  have hdim : Module.finrank ℝ E4 = 4 := by simp [E4,finrank_euclideanSpace_fin]
  rw [hdim, abs_of_pos (inv_pos.mpr (pow_pos hr 4))]
  rw [mul_inv_cancel₀ (pow_ne_zero 4 hr.ne'), one_smul]

theorem affine_unitCube_integral (b : E4) (r : ℝ) (hr : 0 < r) (f : E4 → ℂ)
    (hf : ∀ y : IF01.Coordinates 4, y ∉ Icc 0 1 → f (b + r • coordinatesToE4 y) = 0) :
    (∫ y : IF01.Coordinates 4 in Icc 0 1, r ^ 4 • f (b + r • coordinatesToE4 y)) =
      ∫ z, f z := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun y hy => by rw [hf y hy, smul_zero])]
  exact affine_integral b r hr f

theorem coordinatesToE4_basis (i : Fin 4) :
    coordinatesToE4 ((Pi.basisFun ℝ (Fin 4)) i) = filledFrame i := by
  ext j
  simp [coordinatesToE4,coordinatesToE4Linear,Pi.basisFun_apply,filledFrame,
    EuclideanSpace.single_apply]

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem chartCubePullback_dilation (p : SC01.Filled x d n) (b : E4) (r : ℝ)
    (a : OmegaF x d n hn 4) (y : IF01.Coordinates 4) :
    letI := capFilledChartedSpace x d n hn
    chartCubePullback x d n hn p b (r • coordinatesToE4) a y (Pi.basisFun ℝ (Fin 4)) =
      r ^ 4 • (nativeCoordinate (𝓡∂4) 4 a.val p (b + r • coordinatesToE4 y)) filledFrame := by
  letI := capFilledChartedSpace x d n hn
  change (nativeCoordinate (𝓡∂4) 4 a.val p (b + r • coordinatesToE4 y))
    (fun i => r • coordinatesToE4 ((Pi.basisFun ℝ (Fin 4)) i)) = _
  simp_rw [coordinatesToE4_basis]
  rw [ContinuousAlternatingMap.map_smul_univ]
  simp

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
