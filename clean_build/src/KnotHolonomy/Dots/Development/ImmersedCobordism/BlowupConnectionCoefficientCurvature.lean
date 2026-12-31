import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupConnectionCoefficientDerivative

/-! # The complete signed derivative of the actual connection coefficient -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

theorem blowupBaseConnection_antisymmetric (v h k : ℂ × ℂ) :
    tautologicalLocalConnectionDifferential v.1 h.1 k.1 -
      tautologicalLocalConnectionDifferential v.1 k.1 h.1 =
        (2 * Real.pi) * exceptionalSphereAreaChart northSphere v.1 ![h.1,k.1] := by
  rw [exceptionalSphereAreaChart_north_curvature, tautologicalLocalCurvatureValue,
    tautologicalLocalConnectionForm_fderiv]
  field_simp [Real.pi_ne_zero]

theorem blowupChartConnectionForm_antisymmetric_offzero (b : ℝ)
    (φ : (ℂ × ℂ) → LocalBlowup) (v h k : ℂ × ℂ)
    (hφ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ φ)
    (hη : ContDiffAt ℝ ∞ (localBlowupAngularChart φ) v)
    (hbase : tautologicalLocalConnectionDifferential v.1 h.1 k.1 -
      tautologicalLocalConnectionDifferential v.1 k.1 h.1 =
        (2 * Real.pi) * localBlowupTwoFormChart localBlowupBaseAreaForm φ v ![h,k])
    (hangular : fderiv ℝ (fun w => localBlowupAngularChart φ w k) v h -
      fderiv ℝ (fun w => localBlowupAngularChart φ w h) v k =
        localBlowupTwoFormChart localBlowupBaseAreaForm φ v ![h,k]) :
    fderiv ℝ (fun w => blowupChartConnectionForm b φ w k) v h -
      fderiv ℝ (fun w => blowupChartConnectionForm b φ w h) v k =
        -(2 * Real.pi) * localBlowupTwoFormChart (localBlowupCompactTwoForm b) φ v ![h,k] := by
  rw [blowupChartConnectionForm_evaluation_fderiv b φ v k h hφ hη,
    blowupChartConnectionForm_evaluation_fderiv b φ v h k hφ hη,
    localBlowupCompactTwoForm_chart b φ v ((hφ v).mdifferentiableAt (by simp))]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    realCovectorWedge_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination hbase - (2 * Real.pi * (localBlowupCutoff b (φ v) + 1)) * hangular

theorem blowupChartConnectionForm_antisymmetric_near (b : ℝ) (hb : 0 < b)
    (φ : (ℂ × ℂ) → LocalBlowup) (v h k : ℂ × ℂ) (hφ : Continuous φ)
    (hv : blowupPhysicalRadiusSq (φ v) < b / 2)
    (hbase : tautologicalLocalConnectionDifferential v.1 h.1 k.1 -
      tautologicalLocalConnectionDifferential v.1 k.1 h.1 =
        (2 * Real.pi) * localBlowupTwoFormChart localBlowupBaseAreaForm φ v ![h,k]) :
    fderiv ℝ (fun w => blowupChartConnectionForm b φ w k) v h -
      fderiv ℝ (fun w => blowupChartConnectionForm b φ w h) v k =
        -(2 * Real.pi) * localBlowupTwoFormChart (localBlowupCompactTwoForm b) φ v ![h,k] := by
  have he (u : ℂ × ℂ) : (fun w => blowupChartConnectionForm b φ w u) =ᶠ[𝓝 v]
      (fun w => blowupBaseConnectionCovector w u) := by
    filter_upwards [(isOpen_lt (blowupPhysicalRadiusSq_smooth.continuous.comp hφ)
      continuous_const).mem_nhds hv] with w hw
    change blowupBaseConnectionCovector w u -
      blowupLineCorrection b (φ w) (localBlowupChartTangent φ w u) = _
    rw [blowupLineCorrection_near b hb _ hw.le]
    simp
  rw [(he k).fderiv_eq, (he h).fderiv_eq,
    blowupBaseConnectionCovector_evaluation_fderiv, blowupBaseConnectionCovector_evaluation_fderiv]
  have hτ : localBlowupTwoFormChart (localBlowupCompactTwoForm b) φ v =
      -localBlowupTwoFormChart localBlowupBaseAreaForm φ v := by
    unfold localBlowupTwoFormChart
    rw [localBlowupCompactTwoForm_near_exceptional b hb _ hv]
    rfl
  rw [hτ]
  simpa only [ContinuousAlternatingMap.neg_apply, neg_mul_neg] using hbase

theorem blowupChartConnectionForm_north_antisymmetric (b : ℝ) (hb : 0 < b) (v h k : ℂ × ℂ) :
    fderiv ℝ (fun w => blowupChartConnectionForm b northBlowupFrom w k) v h -
      fderiv ℝ (fun w => blowupChartConnectionForm b northBlowupFrom w h) v k =
        -(2 * Real.pi) * localBlowupTwoFormChart (localBlowupCompactTwoForm b) northBlowupFrom v ![h,k] := by
  have hbase : tautologicalLocalConnectionDifferential v.1 h.1 k.1 -
      tautologicalLocalConnectionDifferential v.1 k.1 h.1 =
        (2 * Real.pi) * localBlowupTwoFormChart localBlowupBaseAreaForm northBlowupFrom v ![h,k] := by
    rw [localBlowupBaseAreaChart_north]
    exact blowupBaseConnection_antisymmetric v h k
  by_cases hu : v.2 = 0
  · apply blowupChartConnectionForm_antisymmetric_near b hb northBlowupFrom v h k
      northBlowupFrom_smooth.continuous _ hbase
    rw [blowupPhysicalRadiusSq_eq, northBlowupFrom_physical_radius_sq, hu]
    simp only [map_zero, mul_zero]
    linarith
  · apply blowupChartConnectionForm_antisymmetric_offzero b northBlowupFrom v h k
      northBlowupFrom_smooth (localBlowupAngularChart_north_smoothAt v hu) hbase
    rw [blowupAngularChart_evaluation_fderiv_north v k h hu,
      blowupAngularChart_evaluation_fderiv_north v h k hu,
      blowupAngularCoordinate_antisymmetric v h k hu, localBlowupBaseAreaChart_north]
    rfl

theorem blowupChartConnectionForm_south_antisymmetric (b : ℝ) (hb : 0 < b) (v h k : ℂ × ℂ) :
    fderiv ℝ (fun w => blowupChartConnectionForm b southBlowupFrom w k) v h -
      fderiv ℝ (fun w => blowupChartConnectionForm b southBlowupFrom w h) v k =
        -(2 * Real.pi) * localBlowupTwoFormChart (localBlowupCompactTwoForm b) southBlowupFrom v ![h,k] := by
  have hbase : tautologicalLocalConnectionDifferential v.1 h.1 k.1 -
      tautologicalLocalConnectionDifferential v.1 k.1 h.1 =
        (2 * Real.pi) * localBlowupTwoFormChart localBlowupBaseAreaForm southBlowupFrom v ![h,k] := by
    rw [localBlowupBaseAreaChart_south, exceptionalSphereAreaChart_south]
    rw [blowupBaseConnection_antisymmetric, exceptionalSphereAreaChart_north]
    rfl
  by_cases hu : v.2 = 0
  · apply blowupChartConnectionForm_antisymmetric_near b hb southBlowupFrom v h k
      southBlowupFrom_smooth.continuous _ hbase
    rw [blowupPhysicalRadiusSq_eq, southBlowupFrom_physical_radius_sq, hu]
    simp only [map_zero, mul_zero]
    linarith
  · apply blowupChartConnectionForm_antisymmetric_offzero b southBlowupFrom v h k
      southBlowupFrom_smooth (localBlowupAngularChart_south_smoothAt v hu) hbase
    rw [blowupAngularChart_evaluation_fderiv_south v k h hu,
      blowupAngularChart_evaluation_fderiv_south v h k hu,
      blowupAngularCoordinate_antisymmetric v h k hu, localBlowupBaseAreaChart_south,
      exceptionalSphereAreaChart_north, exceptionalSphereAreaChart_south]
    rfl

end KnotHolonomy.Dots.Development.ImmersedCobordism
