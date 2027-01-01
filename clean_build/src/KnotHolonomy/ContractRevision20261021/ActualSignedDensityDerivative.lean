import KnotHolonomy.ContractRevision20261020.NativeHodgeSignedDensity
import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Instances.Matrix

/-!
SOURCE CANDIDATE. The first derivative of the SAME original signed metric
density in a fixed actual complement chart. The determinant differential
is proved from its continuous multilinear row formula; metric compatibility
then supplies its contraction with the literal Christoffel coefficients.
The original orientation coefficient is nonzero and continuous, so its sign
has derivative zero. No parallel-Hodge or Sobolev-core conclusion is assumed
or asserted here, and no derivative of the new Borel-selected frame is used.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261021.ActualSignedDensityDerivative
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates

section Determinant
variable {n : ℕ}

private def determinantRows :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => Fin n → ℝ) ℝ :=
  { Matrix.detRowAlternating.toMultilinearMap with
    cont := continuous_id.matrix_det }

private def determinantDifferential (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ := determinantRows.linearDeriv A

private theorem determinantDifferential_apply (A D : Matrix (Fin n) (Fin n) ℝ) :
    determinantDifferential A D = ∑ k : Fin n, (A.updateRow k (D k)).det := by
  exact determinantRows.linearDeriv_apply (fun i j => A i j) (fun i j => D i j)

private theorem determinant_hasFDerivAt (A : Matrix (Fin n) (Fin n) ℝ) :
    HasFDerivAt (fun B : Matrix (Fin n) (Fin n) ℝ => B.det)
      (determinantDifferential A) A := determinantRows.hasFDerivAt A

/-- Row multilinearity gives the trace identity without an invertibility
assumption. This is ordinary finite-dimensional matrix algebra. -/
private theorem determinantDifferential_mul_left
    (A X : Matrix (Fin n) (Fin n) ℝ) :
    determinantDifferential A (X * A) = A.det * Matrix.trace X := by
  rw [determinantDifferential_apply]
  calc
    (∑ k : Fin n, (A.updateRow k ((X * A) k)).det) =
        ∑ k : Fin n, X k k * A.det := by
      apply Finset.sum_congr rfl
      intro k hk
      have hrow : (X * A) k = ∑ l : Fin n, X k l • A l := by
        ext j
        simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hrow, Matrix.det_updateRow_sum, smul_eq_mul]
    _ = A.det * Matrix.trace X := by
      change (∑ k : Fin n, X k k * A.det) = A.det * ∑ k : Fin n, X k k
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring

private theorem determinantDifferential_eq_trace
    (A D : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det) :
    determinantDifferential A D = A.det * Matrix.trace (D * A⁻¹) := by
  have hfactor : (D * A⁻¹) * A = D := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA, Matrix.mul_one]
  calc
    determinantDifferential A D =
        determinantDifferential A ((D * A⁻¹) * A) := congrArg _ hfactor.symm
    _ = A.det * Matrix.trace (D * A⁻¹) := determinantDifferential_mul_left A _

end Determinant

section Metric
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] (g : SmoothMetric (n := n) M)

/-- The determinant derivative of the actual chart metric follows from
the already verified compatibility of its literal Christoffel formula. -/
theorem actualChartMetricDet_directionalDerivative (a : M) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) a).target) (direction : Fin n) :
    fderiv ℝ (fun w => (chartMetric g a w).det) z
      (EuclideanSpace.basisFun (Fin n) ℝ direction) =
      2 * (chartMetric g a z).det * ∑ k : Fin n, christoffel g a z k direction k := by
  -- These are the same iterated Pi structures used by determinantRows and dB.
  letI : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℝ) := Matrix.normedAddCommGroup
  letI : NormedSpace ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.normedSpace
  let B : Matrix (Fin n) (Fin n) ℝ := chartMetric g a z
  let C : Matrix (Fin n) (Fin n) ℝ := fun r s => christoffel g a z r direction s
  let A : Matrix (Fin n) (Fin n) ℝ := fun r s =>
    fderiv ℝ (fun w => chartMetric g a w r s) z
      (EuclideanSpace.basisFun (Fin n) ℝ direction)
  let dB : Model n →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    ContinuousLinearMap.pi (fun r => ContinuousLinearMap.pi
      (fun s => fderiv ℝ (fun w => chartMetric g a w r s) z))
  have hg (r s : Fin n) : DifferentiableAt ℝ (fun w => chartMetric g a w r s) z :=
    ((g.coefficients_smooth a r s).contDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hz)).differentiableAt (by simp)
  have hB : HasFDerivAt (fun w => chartMetric g a w) dB z := by
    apply hasFDerivAt_pi.mpr
    intro r
    apply hasFDerivAt_pi.mpr
    intro s
    exact (hg r s).hasFDerivAt
  have hdet : HasFDerivAt (fun w : Model n => (chartMetric g a w).det)
      ((determinantDifferential B).comp dB) z := by
    exact HasFDerivAt.comp
      (f := fun w : Model n => chartMetric g a w) (f' := dB)
      (g := fun A : Matrix (Fin n) (Fin n) ℝ => A.det)
      (g' := determinantDifferential B) z (determinant_hasFDerivAt B) hB
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr (actualChartMetric_det_pos g a z hz).ne'
  have hA : A = Cᵀ * B + B * C := by
    ext r s
    change fderiv ℝ (fun w => chartMetric g a w r s) z
      (EuclideanSpace.basisFun (Fin n) ℝ direction) = _
    rw [← nativeChristoffel_metricCompatibility g a z hz direction r s]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, B, C]
    refine congrArg₂ (fun x y : ℝ => x + y) ?_ ?_
    · apply Finset.sum_congr rfl
      intro k hk
      rw [chartMetric_symmetric g a z k s]
      ring
    · rfl
  have htrace : Matrix.trace ((Cᵀ * B + B * C) * B⁻¹) = 2 * Matrix.trace C := by
    have hleft : Cᵀ * B * B⁻¹ = Cᵀ := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv B hu, Matrix.mul_one]
    have hright : Matrix.trace (B * C * B⁻¹) = Matrix.trace C := by
      rw [Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul B hu, Matrix.one_mul]
    rw [Matrix.add_mul, Matrix.trace_add, hleft, hright, Matrix.trace_transpose]
    ring
  calc
    _ = determinantDifferential B A := by
      rw [hdet.fderiv]
      rfl
    _ = B.det * Matrix.trace (A * B⁻¹) := determinantDifferential_eq_trace B A hu
    _ = B.det * (2 * Matrix.trace C) := by rw [hA, htrace]
    _ = 2 * (chartMetric g a z).det *
        ∑ k : Fin n, christoffel g a z k direction k := by
      change B.det * (2 * Matrix.trace C) = 2 * B.det * Matrix.trace C
      ring

/-- The positive metric density has precisely the usual trace-Christoffel
derivative, derived here in the SAME actual fixed chart. -/
theorem actualChartDensity_directionalDerivative (a : M) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) a).target) (direction : Fin n) :
    fderiv ℝ (fun w => Real.sqrt (chartMetric g a w).det) z
      (EuclideanSpace.basisFun (Fin n) ℝ direction) =
      Real.sqrt (chartMetric g a z).det *
        ∑ k : Fin n, christoffel g a z k direction k := by
  have hpos : 0 < (chartMetric g a z).det := actualChartMetric_det_pos g a z hz
  have hd : DifferentiableAt ℝ (fun w => (chartMetric g a w).det) z :=
    ((nativeChartMetricDet_contDiffOn g a).contDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hz)).differentiableAt (by simp)
  rw [fderiv_sqrt hd hpos.ne', ContinuousLinearMap.smul_apply, smul_eq_mul,
    actualChartMetricDet_directionalDerivative g a z hz direction]
  let r : ℝ := Real.sqrt (chartMetric g a z).det
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : (chartMetric g a z).det = r ^ 2 := (Real.sq_sqrt hpos.le).symm
  change (1 / (2 * r)) *
      (2 * (chartMetric g a z).det * ∑ k : Fin n, christoffel g a z k direction k) =
    r * ∑ k : Fin n, christoffel g a z k direction k
  rw [hsq]
  field_simp [hr] <;> ring

end Metric

section ActualOrientation
variable {K : Representative} {d : ImmersedDisk K}
  (G : Completion.Geometry d) (g : ASDGeometry.Metric G)

/-- This differentiates the sign of the original smooth, nonzero ambient
orientation coefficient in a fixed chart. No measurable selector is
differentiated and no orientability condition is added. -/
theorem actualChartOrientationSign_fderiv_eq_zero
    (a : ASDGeometry.Complement G) (z : Model 4)
    (hz : z ∈ (extChartAt (𝓡 4) a).target) :
    fderiv ℝ (fun w => nativeScalarOrientationSign
      (nativeComplementOrientationCoefficient G a w)) z = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hc : ContinuousAt (nativeComplementOrientationCoefficient G a) z :=
    ((nativeComplementOrientationCoefficient_contDiffOn G a).contDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hz)).continuousAt
  have hn := nativeComplementOrientationCoefficient_ne_zero G a z hz
  by_cases hp : 0 < nativeComplementOrientationCoefficient G a z
  · have he : (fun w => nativeScalarOrientationSign
        (nativeComplementOrientationCoefficient G a w)) =ᶠ[𝓝 z]
        (fun _ => (1 : ℝ)) := by
      filter_upwards [hc.preimage_mem_nhds (Ioi_mem_nhds hp)] with w hw
      change 0 < nativeComplementOrientationCoefficient G a w at hw
      simp only [nativeScalarOrientationSign, if_pos hw]
    rw [he.fderiv_eq]
    simp
  · have hm : nativeComplementOrientationCoefficient G a z < 0 :=
      lt_of_le_of_ne (le_of_not_gt hp) hn
    have he : (fun w => nativeScalarOrientationSign
        (nativeComplementOrientationCoefficient G a w)) =ᶠ[𝓝 z]
        (fun _ => (-1 : ℝ)) := by
      filter_upwards [hc.preimage_mem_nhds (Iio_mem_nhds hm)] with w hw
      change nativeComplementOrientationCoefficient G a w < 0 at hw
      simp only [nativeScalarOrientationSign, if_neg (not_lt.mpr hw.le)]
    rw [he.fderiv_eq]
    simp

/-- The literal original signed density satisfies its derivative identity
with the literal original Levi-Civita coefficients. This is only the density
supplier required before an actual Hodge-commutation proof. -/
theorem actualChartSignedDensity_directionalDerivative
    (a : ASDGeometry.Complement G) (z : Model 4)
    (hz : z ∈ (extChartAt (𝓡 4) a).target) (direction : Fin 4) :
    fderiv ℝ (nativeChartSignedDensity G g a) z
      (EuclideanSpace.basisFun (Fin 4) ℝ direction) =
      nativeChartSignedDensity G g a z *
        ∑ k : Fin 4, christoffel g a z k direction k := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hs : DifferentiableAt ℝ (fun w => nativeScalarOrientationSign
      (nativeComplementOrientationCoefficient G a w)) z :=
    ((nativeComplementOrientationSign_contDiffOn G a).contDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hz)).differentiableAt (by simp)
  have hd : DifferentiableAt ℝ (fun w => Real.sqrt (chartMetric g a w).det) z :=
    ((nativeChartDensity_contDiffOn G g a).contDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hz)).differentiableAt (by simp)
  unfold nativeChartSignedDensity
  rw [fderiv_fun_mul hs hd, actualChartOrientationSign_fderiv_eq_zero G a z hz]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.zero_apply, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add]
  rw [actualChartDensity_directionalDerivative g a z hz direction]
  ring

end ActualOrientation

#print axioms actualChartMetricDet_directionalDerivative
#print axioms actualChartDensity_directionalDerivative
#print axioms actualChartOrientationSign_fderiv_eq_zero
#print axioms actualChartSignedDensity_directionalDerivative

end KnotHolonomy.ContractRevision20261021.ActualSignedDensityDerivative
