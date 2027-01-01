import KnotHolonomy.ContractRevision20261020.NativeChartMeasureTransfer
import Mathlib.MeasureTheory.Function.Jacobian

/-! Actual image measures for smooth coordinate parametrizations. The
measure is precisely the original μ with its original MetricVolumeCondition;
the first step uses the actual preferred chart law, and the second is
genuine Euclidean change of variables in the same chart. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeRiemannianParameterMeasure
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 NativeMetricVolume

theorem actualGram_pullback_sqrt_det (H A : Matrix (Fin 4) (Fin 4) ℝ) :
    Real.sqrt (A.transpose * H * A).det = |A.det| * Real.sqrt H.det := by
  calc
    _ = Real.sqrt (H.det * A.det ^ 2) := by
      congr 1
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      ring
    _ = Real.sqrt H.det * |A.det| := by
      rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq_eq_abs]
    _ = _ := mul_comm _ _

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

/-- The original chart law evaluated on an arbitrary measurable subset
of the actual chart target. -/
theorem actualInverseChart_measure_image
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) (q : ASDGeometry.Complement G)
    (S : Set (Model 4)) (hS : MeasurableSet S)
    (hsub : S ⊆ (extChartAt (𝓡 4) q).target) :
    μ ((extChartAt (𝓡 4) q).symm '' S) =
      ∫⁻ z in S, ENNReal.ofReal (Real.sqrt (ASDGeometry.chartMetricGram G g q z).det) := by
  have h := congrArg (fun η : Measure (Model 4) => η S) (hμ q)
  rw [Measure.map_apply_of_aemeasurable (actualChart_aemeasurable G μ q) hS,
    Measure.restrict_apply' (isOpen_extChartAt_source (I := 𝓡 4) q).measurableSet,
    Measure.restrict_apply hS, Set.inter_eq_left.mpr hsub,
    withDensity_apply _ hS] at h
  have he : (extChartAt (𝓡 4) q).symm '' S =
      (extChartAt (𝓡 4) q) ⁻¹' S ∩ (extChartAt (𝓡 4) q).source :=
    ((extChartAt (𝓡 4) q).symm_image_eq_source_inter_preimage hsub).trans (inter_comm _ _)
  rw [he]
  exact h

/-- Coordinate-image integration for any genuine injective smooth
parametrization whose image stays in one original preferred chart.
Its derivatives are the actual derivatives of that chart composed with f. -/
theorem actualParameter_measure_image
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) (q : ASDGeometry.Complement G)
    (f : Model 4 → ASDGeometry.Complement G) (S : Set (Model 4)) (hS : MeasurableSet S)
    (hsource : ∀ z ∈ S, f z ∈ (extChartAt (𝓡 4) q).source)
    (hinj : InjOn f S)
    (hdiff : ∀ z ∈ S,
      HasFDerivWithinAt ((extChartAt (𝓡 4) q) ∘ f)
        (fderiv ℝ ((extChartAt (𝓡 4) q) ∘ f) z) S z) :
    μ (f '' S) = ∫⁻ z in S,
      ENNReal.ofReal |(fderiv ℝ ((extChartAt (𝓡 4) q) ∘ f) z).det| *
        ENNReal.ofReal (Real.sqrt (ASDGeometry.chartMetricGram G g q
          ((extChartAt (𝓡 4) q) (f z))).det) := by
  let F : Model 4 → Model 4 := (extChartAt (𝓡 4) q) ∘ f
  have hFi : InjOn F S := by
    intro x hx y hy hxy
    apply hinj hx hy
    exact (extChartAt (𝓡 4) q).injOn (hsource x hx) (hsource y hy) hxy
  have hFmeas : MeasurableSet (F '' S) :=
    measurable_image_of_fderivWithin hS hdiff hFi
  have hFsub : F '' S ⊆ (extChartAt (𝓡 4) q).target := by
    rintro _ ⟨z,hz,rfl⟩
    exact (extChartAt (𝓡 4) q).map_source (hsource z hz)
  have hImage : f '' S = (extChartAt (𝓡 4) q).symm '' (F '' S) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨F z,⟨z,hz,rfl⟩,(extChartAt (𝓡 4) q).left_inv (hsource z hz)⟩
    · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨z,hz,((extChartAt (𝓡 4) q).left_inv (hsource z hz)).symm⟩
  rw [hImage, actualInverseChart_measure_image G g μ hμ q (F '' S) hFmeas hFsub]
  exact lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS hdiff hFi
    (fun y => ENNReal.ofReal (Real.sqrt (ASDGeometry.chartMetricGram G g q y).det))

#print axioms actualParameter_measure_image

end KnotHolonomy.ContractRevision20261020.NativeRiemannianParameterMeasure
