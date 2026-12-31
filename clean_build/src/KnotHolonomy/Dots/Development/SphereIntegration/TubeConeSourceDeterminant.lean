import KnotHolonomy.Dots.Development.SphereIntegration.TubeSourceMetricGram

/-! Exact Gram determinant of the true-speed product-cone source metric in
the actual angular/Cartesian basis. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Module Manifold
open scoped InnerProductSpace Manifold ContDiff Matrix

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalTwoFrame KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Dots.Development.SingularAnalysis

def tubeConeSourceGram (K : Representative) (nu : ℝ) (x : Source) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => tubeProductConeTensor K nu x (tubeSourceBasis x i) (tubeSourceBasis x j)

theorem tubeConeSourceGram_eq (K : Representative) (nu : ℝ) (x : Source) :
    tubeConeSourceGram K nu x = Matrix.of ![![tubeLongitudinalSpeed K x.1 ^ 2, 0, 0],
      ![0, NormalCone.metricMatrix nu x.2 0 0, NormalCone.metricMatrix nu x.2 0 1],
      ![0, NormalCone.metricMatrix nu x.2 1 0, NormalCone.metricMatrix nu x.2 1 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tubeConeSourceGram, tubeSourceBasis, tubeProductConeTensor_apply,
      tubeLongitudeForm_angularDirection, NormalCone.metricMatrix, NormalCone.metric]

/-- Literal speed squared times inverse-cone-parameter squared. No arclength
normalization, frame-connection cancellation assumption, or volume assignment. -/
theorem tubeConeSourceGram_det (K : Representative) (nu : ℝ) (x : Source) (hx : x.2 ≠ 0) :
    (tubeConeSourceGram K nu x).det = tubeLongitudinalSpeed K x.1 ^ 2 * nu⁻¹ ^ 2 := by
  have hn := NormalCone.metricMatrix_det nu hx
  rw [Matrix.det_fin_two] at hn
  rw [tubeConeSourceGram_eq, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, sub_zero, add_zero]
  calc
    _ = tubeLongitudinalSpeed K x.1 ^ 2 *
        (NormalCone.metricMatrix nu x.2 0 0 * NormalCone.metricMatrix nu x.2 1 1 -
          NormalCone.metricMatrix nu x.2 0 1 * NormalCone.metricMatrix nu x.2 1 0) := by ring
    _ = _ := by rw [hn]

end KnotHolonomy.Dots.Development.SphereIntegration
