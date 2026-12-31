import KnotHolonomy.ProofExecution20261113.OriginalAngularCutoffHasItsActualUnitNormalDiskPeriod

noncomputable section
open Set MeasureTheory Bundle Manifold
open KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ProofExecution20261113.OriginalRawAngularFormReadsItsActualUnitFiberDisk

universe u

def ExpectedActualNormalAngularRead : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega),
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    S.GeometryConditions →
    ∀ (s : Completion.Surface disk) (z : Model 4),
      let C := S.metricData.normalCharts s
      ∀ (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) (w : ℂ),
        let e := EuclideanSpace.basisFun (Fin 4) ℝ
        let b := (z 2 : ℂ) + (z 3 : ℂ) * Complex.I
        let v := w.re • e 2 + w.im • e 3
        S.angularForm (ASDGeometry.normalChartPoint G C z hz hn)
          (ASDGeometry.normalChartVector G C z hz hn v) =
          S.cutoff ‖b‖ * ((b.re * w.im - b.im * w.re) / ‖b‖ ^ 2)

def ExpectedSameRawChartAngularDiskPeriod : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega),
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    S.GeometryConditions →
    ∀ (s : Completion.Surface disk) (x : Model 2) (R : ℝ), 0 < R → S.cutoff R = 0 →
      let e := EuclideanSpace.basisFun (Fin 4) ℝ
      let z := fun w : ℂ => x 0 • e 0 + x 1 • e 1 + (w.re • e 2 + w.im • e 3)
      let C := S.metricData.normalCharts s
      (∀ w ∈ Metric.closedBall (0 : ℂ) R, z w ∈ C.chart.source) →
      ∃ a0 a1 : ℂ → ℝ,
        (∀ w ∈ Metric.closedBall (0 : ℂ) R, ∀ _hw : w ≠ 0,
          ∃ (hz : z w ∈ C.chart.source) (hn : ¬ ((z w) 2 = 0 ∧ (z w) 3 = 0)),
            a0 w = S.angularForm (ASDGeometry.normalChartPoint G C (z w) hz hn)
              (ASDGeometry.normalChartVector G C (z w) hz hn (e 2)) ∧
            a1 w = S.angularForm (ASDGeometry.normalChartPoint G C (z w) hz hn)
              (ASDGeometry.normalChartVector G C (z w) hz hn (e 3))) ∧
        (∫ w in Metric.closedBall (0 : ℂ) 1,
          -(R ^ 2 * (fderiv ℝ a1 ((R : ℂ) * w) (1 : ℂ) -
            fderiv ℝ a0 ((R : ℂ) * w) Complex.I)) / (2 * Real.pi)) = 1


private theorem normalBasisCoordinate (i j : Fin 4) :
    (EuclideanSpace.basisFun (Fin 4) ℝ i) j = if j = i then 1 else 0 := by
  rw [EuclideanSpace.basisFun_apply]
  exact PiLp.single_apply (p := 2) (ι := Fin 4) (𝕜 := ℝ) i 1 j

/-- Evaluation of the same angular form on the positive ordered normal coordinates. -/
theorem the_same_raw_angular_form_has_its_actual_vertical_read :
    ExpectedActualNormalAngularRead.{u} := by
  intro K disk nu omega S G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro hGeometry s z C hz hn w e b v
  have hBase : ASDGeometry.baseCoordinates v = 0 := by
    change v 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      v 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1 = 0
    norm_num [v, e, normalBasisCoordinate]
  have hV2 : v 2 = w.re := by norm_num [v, e, normalBasisCoordinate]
  have hV3 : v 3 = w.im := by norm_num [v, e, normalBasisCoordinate]
  have hRe : b.re = z 2 := by simp [b, Complex.mul_re]
  have hIm : b.im = z 3 := by simp [b, Complex.mul_im]
  have hRadius : ASDGeometry.normalRadius z = ‖b‖ :=
    (Complex.norm_add_mul_I (z 2) (z 3)).symm
  have hSq : ‖b‖ ^ 2 = (z 2) ^ 2 + (z 3) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hRe, hIm, pow_two, pow_two]
  have hAngular := hGeometry.angular.2.2.2.2.2 s z hz hn v
  calc
    _ = S.cutoff (ASDGeometry.normalRadius z) *
        (ASDGeometry.angularCoefficient z v +
          S.metricData.normalConnections s (ASDGeometry.baseCoordinates z)
            (ASDGeometry.baseCoordinates v)) := hAngular
    _ = _ := by
      rw [hBase, map_zero, add_zero, hRadius]
      change S.cutoff ‖b‖ * ((z 2 * v 3 - z 3 * v 2) / ((z 2) ^ 2 + (z 3) ^ 2)) = _
      rw [hV2, hV3, hRe, hIm, hSq]

private theorem assembleSameRawChartDiskPeriod
    (verticalRead : ExpectedActualNormalAngularRead.{u})
    (unitPeriod : OriginalAngularCutoffHasItsActualUnitNormalDiskPeriod.ExpectedSameRawAngularCutoffDiskPeriod.{u}) :
    ExpectedSameRawChartAngularDiskPeriod.{u} := by
  intro K disk nu omega S G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro hGeometry s x R hR hCutoff e z C hSource
  let a0 : ℂ → ℝ := fun w => S.cutoff ‖w‖ * (-w.im / ‖w‖ ^ 2)
  let a1 : ℂ → ℝ := fun w => S.cutoff ‖w‖ * (w.re / ‖w‖ ^ 2)
  refine ⟨a0, a1, ?_, unitPeriod S hGeometry R hR hCutoff⟩
  intro w hwDisk hw
  have hz := hSource w hwDisk
  have hZ2 : (z w) 2 = w.re := by norm_num [z, e, normalBasisCoordinate]
  have hZ3 : (z w) 3 = w.im := by norm_num [z, e, normalBasisCoordinate]
  have hComplex : (((z w) 2 : ℂ) + ((z w) 3 : ℂ) * Complex.I) = w := by
    rw [hZ2, hZ3]
    exact Complex.re_add_im w
  have hn : ¬ ((z w) 2 = 0 ∧ (z w) 3 = 0) := by
    intro hAxis
    apply hw
    rw [← hComplex, hAxis.1, hAxis.2]
    simp
  refine ⟨hz, hn, ?_, ?_⟩
  · symm
    simpa [a0, G, C, e, EuclideanSpace.basisFun_apply, hComplex] using verticalRead S hGeometry s (z w) hz hn (1 : ℂ)
  · symm
    simpa [a1, G, C, e, EuclideanSpace.basisFun_apply, hComplex] using verticalRead S hGeometry s (z w) hz hn Complex.I

/-- The unit-disk integral uses the two vertical readings of the same original angular form. -/
theorem the_same_raw_normal_chart_cutoff_has_its_actual_unit_disk_period :
    ExpectedSameRawChartAngularDiskPeriod.{u} :=
  assembleSameRawChartDiskPeriod the_same_raw_angular_form_has_its_actual_vertical_read
    OriginalAngularCutoffHasItsActualUnitNormalDiskPeriod.the_same_raw_angular_cutoff_has_its_actual_unit_normal_disk_period

end KnotHolonomy.ProofExecution20261113.OriginalRawAngularFormReadsItsActualUnitFiberDisk
