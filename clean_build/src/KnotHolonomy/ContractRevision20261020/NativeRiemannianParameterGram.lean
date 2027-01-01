import KnotHolonomy.ContractRevision20261020.NativeRiemannianParameterMeasure
import KnotHolonomy.ContractRevision20261020.NativeGlobalChartFields

/-! The actual metric Gram determinant under a genuine smooth
parametrization. All changes of tangent coordinates are the actual
manifold differentials in the SAME original preferred chart. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeRiemannianParameterGram
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 NativeCovariantCalculus NativeGlobalChartFields
open NativeRiemannianParameterMeasure

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

def actualParameterTangent (f : Model 4 → ASDGeometry.Complement G) (z : Model 4) :
    Model 4 →L[ℝ] TangentSpace (𝓡 4) (f z) :=
  (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) f z).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap

def actualParameterGram (g : ASDGeometry.Metric G)
    (f : Model 4 → ASDGeometry.Complement G) (z : Model 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => g.tensor (f z)
    (actualParameterTangent G f z (EuclideanSpace.basisFun (Fin 4) ℝ i))
    (actualParameterTangent G f z (EuclideanSpace.basisFun (Fin 4) ℝ j))

def actualParameterCoordinateMatrix (a : ASDGeometry.Complement G)
    (f : Model 4 → ASDGeometry.Complement G) (z : Model 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (fderiv ℝ ((extChartAt (𝓡 4) a) ∘ f) z).toLinearMap

theorem actualParameterCoordinateMatrix_apply (a : ASDGeometry.Complement G)
    (f : Model 4 → ASDGeometry.Complement G) (z : Model 4) (i j : Fin 4) :
    actualParameterCoordinateMatrix G a f z i j =
      fderiv ℝ ((extChartAt (𝓡 4) a) ∘ f) z (EuclideanSpace.basisFun (Fin 4) ℝ j) i := by
  simp only [actualParameterCoordinateMatrix, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_repr]
  rfl

theorem actualParameterTangent_coordinate_sum (a : ASDGeometry.Complement G)
    (f : Model 4 → ASDGeometry.Complement G) (z : Model 4)
    (hf : MDifferentiableAt 𝓘(ℝ,Model 4) (𝓡 4) f z)
    (hz : f z ∈ (extChartAt (𝓡 4) a).source) (v : Model 4) :
    actualParameterTangent G f z v = ∑ i : Fin 4,
      (fderiv ℝ ((extChartAt (𝓡 4) a) ∘ f) z v) i • nativeFixedChartField a i (f z) := by
  have hchart : MDifferentiableAt (𝓡 4) 𝓘(ℝ,Model 4) (extChartAt (𝓡 4) a) (f z) :=
    (contMDiffAt_extChartAt' (n := ∞) (by simpa only [extChartAt_source] using hz)).mdifferentiableAt
      (by simp)
  have h := mvfderiv_comp_apply z hchart hf
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
  rw [mvfderiv_eq_fderiv] at h
  have hc : fderiv ℝ ((extChartAt (𝓡 4) a) ∘ f) z v =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt (𝓡 4) a (f z)))
        (mfderiv (𝓡 4) 𝓘(ℝ,Model 4) (extChartAt (𝓡 4) a) (f z)
          (actualParameterTangent G f z v)) := by
    simpa only [mvfderiv, actualParameterTangent, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using h
  rw [hc]
  exact tangent_eq_sum_fixedChartFields a (f z) hz _

theorem actualFixedChartField_metric (g : ASDGeometry.Metric G)
    (a q : ASDGeometry.Complement G) (hq : q ∈ (extChartAt (𝓡 4) a).source) (i j : Fin 4) :
    g.tensor q (nativeFixedChartField a i q) (nativeFixedChartField a j q) =
      ASDGeometry.chartMetricGram G g a (extChartAt (𝓡 4) a q) i j := by
  have hz := (extChartAt (𝓡 4) a).map_source hq
  have h := congrArg
    (fun p => g.tensor p (nativeFixedChartField a i p) (nativeFixedChartField a j p))
    ((extChartAt (𝓡 4) a).left_inv hq)
  rw [nativeFixedChartField_on_chart a _ hz i, nativeFixedChartField_on_chart a _ hz j] at h
  exact h.symm

theorem actualParameterGram_congruence (g : ASDGeometry.Metric G)
    (a : ASDGeometry.Complement G) (f : Model 4 → ASDGeometry.Complement G) (z : Model 4)
    (hf : MDifferentiableAt 𝓘(ℝ,Model 4) (𝓡 4) f z)
    (hz : f z ∈ (extChartAt (𝓡 4) a).source) :
    actualParameterGram G g f z =
      (actualParameterCoordinateMatrix G a f z).transpose *
        ASDGeometry.chartMetricGram G g a (extChartAt (𝓡 4) a (f z)) *
          actualParameterCoordinateMatrix G a f z := by
  ext i j
  calc
    _ = ∑ k : Fin 4, ∑ l : Fin 4,
        ASDGeometry.chartMetricGram G g a (extChartAt (𝓡 4) a (f z)) k l *
          actualParameterCoordinateMatrix G a f z k i *
          actualParameterCoordinateMatrix G a f z l j := by
      change g.tensor (f z) (actualParameterTangent G f z _) (actualParameterTangent G f z _) = _
      rw [actualParameterTangent_coordinate_sum G a f z hf hz,
        actualParameterTangent_coordinate_sum G a f z hf hz]
      simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      rw [actualFixedChartField_metric G g a (f z) hz k l]
      simp only [actualParameterCoordinateMatrix_apply]
      ring
    _ = _ := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro k _
      ring

theorem actualParameterDensity_eq (g : ASDGeometry.Metric G)
    (a : ASDGeometry.Complement G) (f : Model 4 → ASDGeometry.Complement G) (z : Model 4)
    (hf : MDifferentiableAt 𝓘(ℝ,Model 4) (𝓡 4) f z)
    (hz : f z ∈ (extChartAt (𝓡 4) a).source) :
    Real.sqrt (actualParameterGram G g f z).det =
      |(fderiv ℝ ((extChartAt (𝓡 4) a) ∘ f) z).det| *
        Real.sqrt (ASDGeometry.chartMetricGram G g a (extChartAt (𝓡 4) a (f z))).det := by
  rw [actualParameterGram_congruence G g a f z hf hz, actualGram_pullback_sqrt_det]
  have he : (actualParameterCoordinateMatrix G a f z).det =
      (fderiv ℝ ((extChartAt (𝓡 4) a) ∘ f) z).det :=
    LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis _
  rw [he]

local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

/-- The original volume of the parameter image is exactly the integral
of its genuine metric Gram density, derived without an extra volume law. -/
theorem actualParameter_measure_image_gram (g : ASDGeometry.Metric G)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    (a : ASDGeometry.Complement G) (f : Model 4 → ASDGeometry.Complement G)
    (S : Set (Model 4)) (hS : MeasurableSet S)
    (hsource : ∀ z ∈ S, f z ∈ (extChartAt (𝓡 4) a).source)
    (hinj : InjOn f S)
    (hf : ∀ z ∈ S, ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ f z) :
    μ (f '' S) = ∫⁻ z in S, ENNReal.ofReal (Real.sqrt (actualParameterGram G g f z).det) := by
  have hdiff (z : Model 4) (hz : z ∈ S) :
      HasFDerivWithinAt ((extChartAt (𝓡 4) a) ∘ f)
        (fderiv ℝ ((extChartAt (𝓡 4) a) ∘ f) z) S z := by
    have hchart : ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4) ∞ (extChartAt (𝓡 4) a) (f z) :=
      contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hsource z hz)
    exact ((hchart.comp z (hf z hz)).contDiffAt.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  rw [actualParameter_measure_image G g μ hμ a f S hS hsource hinj hdiff]
  apply setLIntegral_congr_fun hS
  intro z hz
  change ENNReal.ofReal |(fderiv ℝ ((extChartAt (𝓡 4) a) ∘ f) z).det| *
    ENNReal.ofReal (Real.sqrt (ASDGeometry.chartMetricGram G g a (extChartAt (𝓡 4) a (f z))).det) = _
  rw [← ENNReal.ofReal_mul (abs_nonneg _),
    ← actualParameterDensity_eq G g a f z ((hf z hz).mdifferentiableAt (by simp)) (hsource z hz)]

#print axioms actualParameterGram_congruence
#print axioms actualParameter_measure_image_gram

end KnotHolonomy.ContractRevision20261020.NativeRiemannianParameterGram
