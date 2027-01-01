import KnotHolonomy.P002I02.OriginalPhysicalMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
Exact Cartesian density algebra for the original cone normal form. This
module works toward full-axis local finiteness and does not postulate it.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Function MeasureTheory Manifold
open scoped Topology Manifold Matrix BigOperators

namespace KnotHolonomy.P002I02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

/-- The Cartesian Gram matrix of the original smooth surface metric. -/
def surfaceCartesianGram (b : SmoothMetric (n := 2) (Model 2)) (z : Model 4) :
    Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
  b.tensor (ASDGeometry.baseCoordinates z)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (ASDGeometry.baseCoordinates z)).symm
      (EuclideanSpace.basisFun (Fin 2) ℝ i))
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (ASDGeometry.baseCoordinates z)).symm
      (EuclideanSpace.basisFun (Fin 2) ℝ j))

def coneBaseBlock (B : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![B 0 0, B 0 1, 0, 0;
     B 1 0, B 1 1, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

theorem coneBaseBlock_det (B : Matrix (Fin 2) (Fin 2) ℝ) :
    (coneBaseBlock B).det = B.det := by
  simp [coneBaseBlock, Matrix.det_succ_row_zero,
    Fin.sum_univ_succ, Matrix.submatrix_apply, Fin.succAbove]

/-- The original radial and angular covectors, including the ORIGINAL
normal connection term. The last row is r/nu times dtheta+a. -/
def coneCartesianCoframe (nu : ℕ) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (z : Model 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := ASDGeometry.normalRadius z
  let R := (z 2) ^ 2 + (z 3) ^ 2
  let a0 := a (ASDGeometry.baseCoordinates z) (EuclideanSpace.basisFun (Fin 2) ℝ 0)
  let a1 := a (ASDGeometry.baseCoordinates z) (EuclideanSpace.basisFun (Fin 2) ℝ 1)
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, z 2 / r, z 3 / r;
     r / (nu : ℝ) * a0, r / (nu : ℝ) * a1,
       r / (nu : ℝ) * (-z 3 / R), r / (nu : ℝ) * (z 2 / R)]

theorem normalRadius_pos_of_off_axis (z : Model 4)
    (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) : 0 < ASDGeometry.normalRadius z := by
  apply Real.sqrt_pos.mpr
  by_cases hx : z 2 = 0
  · have hy : z 3 ≠ 0 := fun hy => hz ⟨hx, hy⟩
    simpa [hx] using sq_pos_of_ne_zero hy
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)

theorem coneCartesianCoframe_det (nu : ℕ) (hnu : (nu : ℝ) ≠ 0)
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4)
    (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    (coneCartesianCoframe nu a z).det = (nu : ℝ)⁻¹ := by
  have hr : ASDGeometry.normalRadius z ≠ 0 := (normalRadius_pos_of_off_axis z hz).ne'
  have hR : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 := by
    intro he
    apply hr
    simp [ASDGeometry.normalRadius, he]
  simp [coneCartesianCoframe, Matrix.det_succ_row_zero,
    Fin.sum_univ_succ, Matrix.submatrix_apply]
  field_simp

/-- The Gram matrix of exactly the cone tensor used in ConeNormalForm. -/
def originalConeCartesianGram (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => ASDGeometry.coneTensor nu b a z
    (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j)

private theorem surfaceTensor_zero_right (b : SmoothMetric (n := 2) (Model 2))
    (p v : Model 2) :
    b.tensor p ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm v)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm 0) = 0 := by
  change b.tensor p _ 0 = 0
  exact map_zero _

private theorem surfaceTensor_zero_left (b : SmoothMetric (n := 2) (Model 2))
    (p v : Model 2) :
    b.tensor p ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm 0)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm v) = 0 := by
  change b.tensor p 0 _ = 0
  rw [map_zero]
  rfl

theorem originalConeCartesianGram_factor (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) :
    originalConeCartesianGram nu b a z =
      (coneCartesianCoframe nu a z).transpose * coneBaseBlock (surfaceCartesianGram b z) *
        coneCartesianCoframe nu a z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [originalConeCartesianGram, coneCartesianCoframe, coneBaseBlock, surfaceCartesianGram,
      ASDGeometry.coneTensor, ASDGeometry.baseCoordinates, ASDGeometry.radialCoefficient,
      ASDGeometry.angularCoefficient, EuclideanSpace.basisFun_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ,
      surfaceTensor_zero_right, surfaceTensor_zero_left] <;> ring

theorem originalConeCartesianGram_det (nu : ℕ) (hnu : (nu : ℝ) ≠ 0)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (z : Model 4) (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    (originalConeCartesianGram nu b a z).det = (surfaceCartesianGram b z).det / (nu : ℝ) ^ 2 := by
  rw [originalConeCartesianGram_factor, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, coneBaseBlock_det, coneCartesianCoframe_det nu hnu a z hz]
  ring

theorem surfaceCartesianCoefficient_continuous
    (b : SmoothMetric (n := 2) (Model 2)) (i j : Fin 2) :
    Continuous (fun p : Model 2 => b.tensor p
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (EuclideanSpace.basisFun (Fin 2) ℝ i))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (EuclideanSpace.basisFun (Fin 2) ℝ j))) := by
  have h := (b.coefficients_smooth (0 : Model 2) i j).continuousOn
  simpa [chartFrame, extChartAt_model_space_eq_id, mfderiv_id] using h

theorem originalBaseCoordinates_continuous : Continuous ASDGeometry.baseCoordinates := by
  exact ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0).smul continuous_const).add
    ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 1).smul continuous_const)

theorem surfaceCartesianGram_continuous (b : SmoothMetric (n := 2) (Model 2)) :
    Continuous (surfaceCartesianGram b) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (surfaceCartesianCoefficient_continuous b i j).comp originalBaseCoordinates_continuous

/-- Continuous extension of the original cone's volume density across its axis.
This is a function from the ORIGINAL surface metric; no replacement measure is introduced. -/
def originalConeDensityExtension (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (z : Model 4) : ℝ := Real.sqrt (surfaceCartesianGram b z).det / (nu : ℝ)

theorem originalConeDensityExtension_continuous (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2)) :
    Continuous (originalConeDensityExtension nu b) := by
  exact (Real.continuous_sqrt.comp (surfaceCartesianGram_continuous b).matrix_det).div_const _

theorem originalConeDensity_eq_extension (nu : ℕ) (hnu : (nu : ℝ) ≠ 0)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (z : Model 4) (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    Real.sqrt (originalConeCartesianGram nu b a z).det =
      originalConeDensityExtension nu b z := by
  rw [originalConeCartesianGram_det nu hnu b a z hz]
  simp [originalConeDensityExtension, Real.sqrt_sq (Nat.cast_nonneg nu)]

theorem originalConeDensityExtension_integrableOn_compact (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2)) (k : Set (Model 4)) (hk : IsCompact k) :
    IntegrableOn (originalConeDensityExtension nu b) k := by
  exact (originalConeDensityExtension_continuous nu b).continuousOn.integrableOn_compact hk

/-- The coordinate axis has zero ordinary Euclidean volume. -/
theorem originalCoordinateAxis_volume_zero :
    volume {z : Model 4 | z 2 = 0 ∧ z 3 = 0} = 0 := by
  let L : Model 4 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) 2
  have hproper : L.toLinearMap.ker ≠ ⊤ := by
    intro he
    have hm : EuclideanSpace.basisFun (Fin 4) ℝ 2 ∈ L.toLinearMap.ker := by
      rw [he]
      trivial
    simp [L, LinearMap.mem_ker, EuclideanSpace.basisFun_apply] at hm
  apply measure_mono_null (t := (L.toLinearMap.ker : Set (Model 4)))
  · intro z hz
    exact hz.1
  · exact Measure.addHaar_submodule volume L.toLinearMap.ker hproper

theorem originalConeDensity_ae_extension (nu : ℕ) (hnu : (nu : ℝ) ≠ 0)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ) :
    (fun z => Real.sqrt (originalConeCartesianGram nu b a z).det) =ᵐ[volume]
      originalConeDensityExtension nu b := by
  have hoff : ∀ᵐ z : Model 4 ∂volume, ¬ (z 2 = 0 ∧ z 3 = 0) := by
    exact ae_iff.mpr (by simpa only [not_not] using originalCoordinateAxis_volume_zero)
  filter_upwards [hoff] with z hz
  exact originalConeDensity_eq_extension nu hnu b a z hz

/-- Even the literal cone determinant, with its original total definition on
the axis, has finite integral on every Euclidean compact set. -/
theorem originalConeDensity_integrableOn_compact (nu : ℕ) (hnu : (nu : ℝ) ≠ 0)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (k : Set (Model 4)) (hk : IsCompact k) :
    IntegrableOn (fun z => Real.sqrt (originalConeCartesianGram nu b a z).det) k := by
  apply (originalConeDensityExtension_integrableOn_compact nu b k hk).congr
  filter_upwards [ae_restrict_of_ae (originalConeDensity_ae_extension nu hnu b a)] with z hz
  exact hz.symm

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

/-- The actual metric evaluated on the ORIGINAL adapted normal-chart derivatives. -/
def originalNormalChartGram (s : Completion.Surface d) (z : Model 4)
    (hz : z ∈ (S.metricData.normalCharts s).chart.source)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => S.metricData.metric.tensor
    (ASDGeometry.normalChartPoint S.completion (S.metricData.normalCharts s) z hz hn)
    (ASDGeometry.normalChartVector S.completion (S.metricData.normalCharts s) z hz hn
      (EuclideanSpace.basisFun (Fin 4) ℝ i))
    (ASDGeometry.normalChartVector S.completion (S.metricData.normalCharts s) z hz hn
      (EuclideanSpace.basisFun (Fin 4) ℝ j))

theorem originalNormalChartGram_eq_cone (hS : S.GeometryConditions)
    (s : Completion.Surface d) (z : Model 4)
    (hz : z ∈ (S.metricData.normalCharts s).chart.source)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    originalNormalChartGram S s z hz hn = originalConeCartesianGram nu
      (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z := by
  ext i j
  exact hS.metric.2.1.2.2 s z hz hn _ _

theorem originalNormalChartGram_det (hS : S.GeometryConditions)
    (s : Completion.Surface d) (z : Model 4)
    (hz : z ∈ (S.metricData.normalCharts s).chart.source)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    (originalNormalChartGram S s z hz hn).det =
      (surfaceCartesianGram (S.metricData.surfaceMetrics s) z).det / (nu : ℝ) ^ 2 := by
  rw [originalNormalChartGram_eq_cone S hS s z hz hn]
  exact originalConeCartesianGram_det nu (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hS.metric.1))
    _ _ z hn

theorem originalNormalChartDensity_eq_extension (hS : S.GeometryConditions)
    (s : Completion.Surface d) (z : Model 4)
    (hz : z ∈ (S.metricData.normalCharts s).chart.source)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    Real.sqrt (originalNormalChartGram S s z hz hn).det =
      originalConeDensityExtension nu (S.metricData.surfaceMetrics s) z := by
  rw [originalNormalChartGram_eq_cone S hS s z hz hn]
  exact originalConeDensity_eq_extension nu (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hS.metric.1))
    _ _ z hn

#print axioms originalConeCartesianGram_factor
#print axioms originalConeCartesianGram_det
#print axioms originalConeDensity_eq_extension
#print axioms originalConeDensityExtension_integrableOn_compact
#print axioms originalCoordinateAxis_volume_zero
#print axioms originalConeDensity_integrableOn_compact
#print axioms originalNormalChartDensity_eq_extension

end KnotHolonomy.P002I02
