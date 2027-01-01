import KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Instances.Matrix
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import KnotHolonomy.ContractRevision20261025.NativeGivenGeometryAdaptedCharts
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import KnotHolonomy.FullContracts20261013.ASDNormalConventions
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import KnotHolonomy.ContractRevision20261025.NativeNormalMetricConstructionBundle
import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.LinearAlgebra.Alternating.Curry
import KnotHolonomy.ContractRevision20261025.NativeAdaptedChartNormalInverse
import KnotHolonomy.ContractRevision20261025.NativeCanonicalEndChart
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
Seven exact, unowned mathematical bodies on the same original geometry.
The four-body base has SOURCE-only validation. Three appended consumers
address actual surface coefficients, positive adapted charts, and actual
normal-quotient coordinates. Existing namespaces and all body bytes are kept.
Only imports, absence guards and anonymous isolation/EOF closures are added.
This physical source and the three appended bodies are unexecuted.
No normal connection, SO(2) atlas, joint tubular/cone/product metric, Raw
construction, full03.06 completion or original6-10 closure is claimed.
-/

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeOrientationPullbackDensity.orientationPullbackDensity,
    `KnotHolonomy.ContractRevision20261025.NativeOrientationPullbackDensity.alternating_top_form_coordinate_expansion,
    `KnotHolonomy.ContractRevision20261025.NativeOrientationPullbackDensity.coordinate_determinant_continuous,
    `KnotHolonomy.ContractRevision20261025.NativeOrientationPullbackDensity.orientationPullbackDensity_eq_chart,
    `KnotHolonomy.ContractRevision20261025.NativeOrientationPullbackDensity.orientationPullbackDensity_continuousOn,
    `KnotHolonomy.ContractRevision20261025.NativeOrientationPullbackDensity.orientationPullbackDensity_ne_zero,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.surfaceCoordinates,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.surfaceCoordinates_domain_isOpen,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.surfaceCoordinates_smoothOn,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.surfaceCoordinates_smoothAt,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.surfaceCoordinates_normal_zero,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.surfaceCoordinates_normal_eventually_zero,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.surfaceCoordinateDerivative,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.surfaceCoordinates_mfderiv_injective,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.surfaceCoordinateDerivative_injective,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.surfaceCoordinateDerivative_normal_zero,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.surfaceBaseDerivative,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.surfaceBaseDerivative_injective,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.surfaceBaseDerivative_bijective,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.coordinateSplit_first_basis,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.chartDifferentialEquiv,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.chartDifferentialEquiv_apply,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.chartDifferentialEquiv_surface,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.surfaceBaseEquiv,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.surfaceCoordinateBasis,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.surfaceCoordinateDerivative_basis,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.chartAmbientBasis,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.chartAmbientBasis_surface,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.chartAmbientBasis_normal,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.chartAmbientBasis_frame,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.surfaceTangentRange_eq_span_chartAmbientBasis_first,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.surfaceCoordinateBasis_topForm_ne_zero,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.chartAmbientFrame_topForm_ne_zero,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric.tangentCovector,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric.restrictedTangentCovector_injective,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric.restrictedTangentCovectorEquiv,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric.metricTangentialProjection,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric.metricTangentialProjection_subtype,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric.ker_metricTangentialProjection,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric.positive_isCompl_orthogonal,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric.quotientOrthogonalRepresentative,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric.quotientOrthogonalRepresentative_injective,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric.quotientOrthogonalRepresentative_mem,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric.quotientOrthogonalRepresentative_class,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric.quotientPositiveBilin,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric.quotientPositiveBilin_apply,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric.quotientPositiveBilin_symmetric,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric.quotientPositiveBilin_positive,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric.actualSurfaceTangentRange,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric.ActualNormalQuotient,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric.actualSurfaceTangentRange_finrank,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric.actualNormalQuotient_finrank,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric.actualAmbientMetricBilin,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric.actualAmbientMetricBilin_apply,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric.actualAmbientMetricBilin_symmetric,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric.actualAmbientMetricBilin_positive,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric.actualNormalQuotientRepresentative,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric.actualNormalQuotientRepresentative_class,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric.actualNormalQuotientRepresentative_orthogonal_surface,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric.actualNormalQuotientMetric,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric.actualNormalQuotientMetric_symmetric,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric.actualNormalQuotientMetric_positive,
    `KnotHolonomy.ContractRevision20261025.NativeAdaptedChartOrientationOperations.normalReflection_fixed,
    `KnotHolonomy.ContractRevision20261025.NativeAdaptedChartOrientationOperations.normalReflection_second_basis,
    `KnotHolonomy.ContractRevision20261025.NativeAdaptedChartOrientationOperations.normalReflection_third_basis,
    `KnotHolonomy.ContractRevision20261025.NativeAdaptedChartOrientationOperations.reflectedNormalChart,
    `KnotHolonomy.ContractRevision20261025.NativeAdaptedChartOrientationOperations.reflectedNormalChart_target,
    `KnotHolonomy.ContractRevision20261025.NativeAdaptedChartOrientationOperations.chart_inverse_normal_zero,
    `KnotHolonomy.ContractRevision20261025.NativeAdaptedChartOrientationOperations.reflectedNormalChart_inverse_surface,
    `KnotHolonomy.ContractRevision20261025.NativeAdaptedChartOrientationOperations.reflectedNormalChart_derivative,
    `KnotHolonomy.ContractRevision20261025.NativeAdaptedChartOrientationOperations.reflectedNormalChart_first_frame,
    `KnotHolonomy.ContractRevision20261025.NativeAdaptedChartOrientationOperations.reflectedNormalChart_second_frame,
    `KnotHolonomy.ContractRevision20261025.NativeAdaptedChartOrientationOperations.restrictNormalChart,
    `KnotHolonomy.ContractRevision20261025.NativeAdaptedChartOrientationOperations.restrictNormalChart_target,
    `KnotHolonomy.ContractRevision20261025.NativeAdaptedChartOrientationOperations.restrictNormalChart_frame,
    `KnotHolonomy.ContractRevision20261025.NativeAdaptedChartOrientationOperations.restrictNormalChart_cover,
    `KnotHolonomy.ContractRevision20261025.NativeAdaptedChartOrientationOperations.restrictNormalChart_positive,
    `KnotHolonomy.ContractRevision20261025.NativeAdaptedChartOrientationOperations.alternating_four_block_swap,
    `KnotHolonomy.ContractRevision20261025.NativeAdaptedChartOrientationOperations.alternating_four_last_neg,
    `KnotHolonomy.ContractRevision20261025.NativeAdaptedChartOrientationOperations.twoForm_ratio_formula,
    `KnotHolonomy.ContractRevision20261025.NativeAdaptedChartOrientationOperations.twoForm_positive_of_ratio,
    `KnotHolonomy.ContractRevision20261025.NativeAdaptedChartOrientationOperations.normalOrientationForm,
    `KnotHolonomy.ContractRevision20261025.NativeAdaptedChartOrientationOperations.normalOrientationForm_apply,
    `KnotHolonomy.ContractRevision20261025.NativeAdaptedChartOrientationOperations.normalOrientationForm_reflected,
    `KnotHolonomy.ContractRevision20261025.NativeAdaptedChartOrientationOperations.normalOrientationForm_restricted,
    `KnotHolonomy.ContractRevision20261025.NativeAdaptedChartOrientationOperations.positiveNormalChartCondition_iff,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.fixedSurfaceChart,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.fixedSurfaceDomain,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.fixedSurfaceDomain_isOpen,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.fixedSurfaceInverse_smoothAt,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.fixedSurfaceParamDerivative,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.fixedSurfaceParamDerivative_bijective,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.fixedSurfaceBaseMap,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.fixedSurfaceBaseMap_contDiffAt,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.fixedSurfaceBaseDerivative_eq,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.fixedSurfaceBaseDerivative_bijective,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.fixedSurfaceBaseJacobian,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.fixedSurfaceBaseJacobian_continuousOn,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.fixedSurfaceBaseJacobian_ne_zero,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.orientationDensity_eq_surfaceBasis_mul_jacobian,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.fixedChartSurfaceCoefficient,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.fixedChartSurfaceCoefficient_eq,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.fixedChartSurfaceCoefficient_continuousOn,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.fixedChartSurfaceCoefficient_ne_zero,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.surfaceBasisCoefficient,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.surfaceBasisCoefficient_continuous,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.surfaceBasisCoefficient_ne_zero,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryPositiveCharts.ambientBasisCoefficient,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryPositiveCharts.ambientBasisCoefficient_eq,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryPositiveCharts.ambientBasisCoefficient_continuous,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryPositiveCharts.ambientBasisCoefficient_ne_zero,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryPositiveCharts.relativeNormalCoefficient,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryPositiveCharts.relativeNormalCoefficient_continuous,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryPositiveCharts.relativeNormalCoefficient_ne_zero,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryPositiveCharts.normalOrientationForm_eq_ratio,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryPositiveCharts.exists_positive_restriction,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryPositiveCharts.exists_given_positive_normal_chart,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryPositiveCharts.givenPositiveNormalCharts,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryPositiveCharts.givenPositiveNormalCharts_cover,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryPositiveCharts.givenPositiveNormalCharts_positive,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.normalProjection_eq_coordinateSplit_snd,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartNormalLinearMap,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartNormalLinearMap_basis,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartNormalQuotientMap,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartNormalQuotientMap_apply,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartNormalQuotientMap_injective,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartNormalQuotientMap_bijective,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartNormalQuotientEquiv,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartNormalQuotientBasis,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartNormalQuotientBasis_eq_original,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartNormalCoordinate,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartNormalCoordinate_surface_zero,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.quotientNormalCoordinates,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.quotientNormalCoordinates_mkQ,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.quotientNormalCoordinates_map,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.quotientNormalCoordinates_eq_equiv_symm,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartNormalQuotientEquiv_symm_mkQ,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartNormalQuotientMetric,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartNormalQuotientMetric_symmetric,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartNormalQuotientMetric_positive,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartNormalQuotientChange,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartNormalQuotientMetric_change,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.surfaceCoordinates_axis_base,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartDifferentialEquiv_transition,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartNormalQuotientChange_eq_original,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartNormalQuotientMetric_original_transition] do
    if env.contains name then
      throwError "Actual normal geometry declaration {name} already has an owner"

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativeOrientationPullbackDensity -/
section

/-!
Actual pullback densities of the original smooth nowhere-vanishing top form in
arbitrary finite dimension. This generalizes the already-qualified dimension-two
calculation used on the actual surface ends, so the actual ambient dimension-four
orientation can be treated without assuming a desired normal-chart sign.

No orientation positivity, normal compatibility, tubular construction, cone
metric or joint Raw construction is asserted by these helper declarations.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

namespace KnotHolonomy.ContractRevision20261025.NativeOrientationPullbackDensity

section ActualTopForm
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

/-- Evaluation on the actual differential columns, in the original
ordered Euclidean source coordinates. -/
def orientationPullbackDensity (O : SmoothOrientation (n := n) M)
    (f : Model n → M) (z : Model n) : ℝ :=
  O.topForm (f z) (fun i => mfderiv 𝓘(ℝ, Model n) (𝓡 n) f z
    (EuclideanSpace.basisFun (Fin n) ℝ i))

theorem alternating_top_form_coordinate_expansion
    (A : ContinuousAlternatingMap ℝ (Model n) ℝ (Fin n))
    (v : Fin n → Model n) :
    A v = A (EuclideanSpace.basisFun (Fin n) ℝ) *
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det v := by
  have h := congrArg (fun B : (Model n) [⋀^Fin n]→ₗ[ℝ] ℝ => B v)
    (A.toAlternatingMap.eq_smul_basis_det
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
  simpa only [AlternatingMap.smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.coe_toAlternatingMap, OrthonormalBasis.coe_toBasis] using h

theorem coordinate_determinant_continuous :
    Continuous (fun L : Model n →L[ℝ] Model n =>
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det
        (fun i => L (EuclideanSpace.basisFun (Fin n) ℝ i))) := by
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hc : Continuous (fun L : Model n →L[ℝ] Model n => fun i : Fin n => L (e i)) :=
    continuous_pi (fun i => (ContinuousLinearMap.apply ℝ (Model n) (e i)).continuous)
  simpa only [e, Module.Basis.det_apply, Function.comp_def, OrthonormalBasis.coe_toBasis]
    using (e.continuous_toMatrix.comp hc).matrix_det

/-- The coordinate formula uses the actual inverse-chart derivative, and
the same original top form at the same point. -/
theorem orientationPullbackDensity_eq_chart
    (O : SmoothOrientation (n := n) M) (f : Model n → M)
    (a : M) (z : Model n)
    (hz : f z ∈ (extChartAt (𝓡 n) a).source)
    (hf : MDifferentiableAt 𝓘(ℝ, Model n) (𝓡 n) f z) :
    orientationPullbackDensity O f z =
      O.topForm ((extChartAt (𝓡 n) a).symm (extChartAt (𝓡 n) a (f z)))
        (chartFrame a (extChartAt (𝓡 n) a (f z))) *
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det
        (fun i => fderiv ℝ ((extChartAt (𝓡 n) a) ∘ f) z
          (EuclideanSpace.basisFun (Fin n) ℝ i)) := by
  let e := extChartAt (𝓡 n) a
  let D := mfderiv 𝓘(ℝ, Model n) (𝓡 n) f z
  let J := fderiv ℝ (e ∘ f) z
  let L := mfderiv 𝓘(ℝ, Model n) (𝓡 n) e.symm (e (f z))
  have hleft : L.comp (mfderiv (𝓡 n) 𝓘(ℝ, Model n) e (f z)) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 n) (f z)) := by
    simpa only [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] using
      (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
        (I := 𝓡 n) hz)
  have hJ : fderiv ℝ (e ∘ f) z =
      (mfderiv (𝓡 n) 𝓘(ℝ, Model n) e (f z)).comp D := by
    calc
      fderiv ℝ (e ∘ f) z = mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) (e ∘ f) z := by
        apply ContinuousLinearMap.ext
        intro u
        rw [mfderiv_eq_fderiv]
        rfl
      _ = _ := mfderiv_comp z
        (mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using hz)) hf
  have hcomp : L.comp J = D := by
    apply ContinuousLinearMap.ext
    intro u
    change L (fderiv ℝ (e ∘ f) z u) = D u
    rw [hJ]
    exact congrArg (fun H : TangentSpace (𝓡 n) (f z) →L[ℝ]
      TangentSpace (𝓡 n) (f z) => H (D u)) hleft
  let A : ContinuousAlternatingMap ℝ (Model n) ℝ (Fin n) :=
    (O.topForm (e.symm (e (f z)))).compContinuousLinearMap L
  have heval : orientationPullbackDensity O f z =
      A (fun i => J (EuclideanSpace.basisFun (Fin n) ℝ i)) := by
    change O.topForm (f z) (fun i => D (EuclideanSpace.basisFun (Fin n) ℝ i)) =
      O.topForm (e.symm (e (f z)))
        (fun i => L (J (EuclideanSpace.basisFun (Fin n) ℝ i)))
    rw [e.left_inv hz]
    congr 1
    funext i
    exact (congrArg (fun H : Model n →L[ℝ] TangentSpace (𝓡 n) (f z) =>
      H (EuclideanSpace.basisFun (Fin n) ℝ i)) hcomp).symm
  have hA : A (EuclideanSpace.basisFun (Fin n) ℝ) =
      O.topForm (e.symm (e (f z))) (chartFrame a (e (f z))) := rfl
  rw [heval, alternating_top_form_coordinate_expansion, hA]

/-- Smoothness of the supplied orientation coefficients is enough for
continuity of the actual pullback density.  The map is fixed throughout. -/
theorem orientationPullbackDensity_continuousOn
    (O : SmoothOrientation (n := n) M) (f : Model n → M)
    (U : Set (Model n)) (hU : IsOpen U)
    (hf : ∀ z ∈ U, ContMDiffAt 𝓘(ℝ, Model n) (𝓡 n) ∞ f z) :
    ContinuousOn (orientationPullbackDensity O f) U := by
  intro x hx
  let a := f x
  let e := extChartAt (𝓡 n) a
  let q : Model n → Model n := e ∘ f
  let c : Model n → ℝ := fun y => O.topForm (e.symm y) (chartFrame a y)
  let det : (Model n →L[ℝ] Model n) → ℝ := fun L =>
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det
      (fun i => L (EuclideanSpace.basisFun (Fin n) ℝ i))
  have hq : ContDiffAt ℝ ∞ q x :=
    ((contMDiffAt_extChartAt (I := 𝓡 n) (x := a)).comp x (hf x hx)).contDiffAt
  have ht : q x ∈ e.target := e.map_source (mem_extChartAt_source (I := 𝓡 n) a)
  have hc : ContinuousAt c (q x) :=
    ((O.coefficients_smooth a).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) a).mem_nhds ht)).continuousAt
  have hJ : ContinuousAt (fderiv ℝ q) x :=
    (hq.fderiv_right (m := ∞) (by simp)).continuousAt
  have hcalc : ContinuousAt (fun y => c (q y) * det (fderiv ℝ q y)) x :=
    (hc.comp hq.continuousAt).mul
      (coordinate_determinant_continuous.continuousAt.comp hJ)
  have he : orientationPullbackDensity O f =ᶠ[𝓝 x]
      (fun y => c (q y) * det (fderiv ℝ q y)) := by
    filter_upwards [hU.mem_nhds hx,
      (hf x hx).continuousAt.eventually (extChartAt_source_mem_nhds (I := 𝓡 n) a)]
      with y hy hychart
    exact orientationPullbackDensity_eq_chart O f a y hychart
      ((hf y hy).mdifferentiableAt (by simp))
  exact (hcalc.congr_of_eventuallyEq he).continuousWithinAt

/-- An actual injective differential between these equal-dimensional tangent
spaces transports a basis.  The supplied nonzero top form cannot vanish on it. -/
theorem orientationPullbackDensity_ne_zero
    (O : SmoothOrientation (n := n) M) (f : Model n → M) (z : Model n)
    (hf : Injective (mfderiv 𝓘(ℝ, Model n) (𝓡 n) f z)) :
    orientationPullbackDensity O f z ≠ 0 := by
  let D := mfderiv 𝓘(ℝ, Model n) (𝓡 n) f z
  have hdim : Module.finrank ℝ (Model n) =
      Module.finrank ℝ (TangentSpace (𝓡 n) (f z)) := rfl
  have hs : Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := D.toLinearMap)).mp hf
  let B := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map
    (LinearEquiv.ofBijective D.toLinearMap ⟨hf, hs⟩)
  have hnon : (O.topForm (f z)).toAlternatingMap ≠ 0 := by
    intro h
    apply O.nonvanishing (f z)
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    exact h
  have hb := (AlternatingMap.map_basis_ne_zero_iff B
    (O.topForm (f z)).toAlternatingMap).mpr hnon
  change O.topForm (f z) (fun i => D (EuclideanSpace.basisFun (Fin n) ℝ i)) ≠ 0 at hb
  exact hb

end ActualTopForm

end KnotHolonomy.ContractRevision20261025.NativeOrientationPullbackDensity

end -- close original EOF noncomputable section
end -- close isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativeOrientationPullbackDensity -/

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative -/
section

/-!
The actual surface map in an original adapted normal chart of the SAME given
completion. The inverse chart is smooth on its genuine target. Its last two
coordinates vanish on the open preimage of that target by the original
whole-surface equation. Differentiating this genuine zero germ proves that
the normal component of the actual differential vanishes.

The whole coordinate differential is injective: composing it with the forward
chart recovers the differential of the given surface embedding. Its base
component is therefore injective and, between the actual two-dimensional
tangent/model spaces, bijective. No orientation, metric, frame, normal
connection, desired transition law or substitute surface is an input.

The Euclidean target tangent is identified using NormedSpace.fromTangentSpace.
No norm is imposed on a manifold tangent space. This file is a fresh candidate;
native qualification and all-owned-name/axiom audit have not been run here.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261025.NativeGivenGeometryAdaptedCharts

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.surfaceCoordinates,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.surfaceCoordinates_domain_isOpen,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.surfaceCoordinates_smoothOn,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.surfaceCoordinates_smoothAt,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.surfaceCoordinates_normal_zero,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.surfaceCoordinates_normal_eventually_zero,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.surfaceCoordinateDerivative,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.surfaceCoordinates_mfderiv_injective,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.surfaceCoordinateDerivative_injective,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.surfaceCoordinateDerivative_normal_zero,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.surfaceBaseDerivative,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.surfaceBaseDerivative_injective,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.surfaceBaseDerivative_bijective
  ] do
    if env.contains name then
      throwError "Actual surface-coordinate declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative

variable {K : Representative} {d : ImmersedDisk K}

/-- The actual inverse chart applied to the original completed surface map. -/
def surfaceCoordinates (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) : Completion.Surface d → Model 4 :=
  fun p ↦ C.chart.symm (Completion.surfaceMap d p)

theorem surfaceCoordinates_domain_isOpen (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) :
    IsOpen ((Completion.surfaceMap d) ⁻¹' C.chart.target) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact C.chart.open_target.preimage G.surfaceEmbedding.isImmersion.contMDiff.continuous

/-- Smoothness is asserted on the actual open preimage of the chart target. -/
theorem surfaceCoordinates_smoothOn (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiffOn (𝓡 2) 𝓘(ℝ, Model 4) ∞ (surfaceCoordinates G C)
      ((Completion.surfaceMap d) ⁻¹' C.chart.target) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  change ContMDiffOn (𝓡 2) 𝓘(ℝ, Model 4) ∞
    (C.chart.symm ∘ Completion.surfaceMap d) _
  exact C.smooth_inverse.comp
    G.surfaceEmbedding.isImmersion.contMDiff.contMDiffOn (fun _ hp ↦ hp)

theorem surfaceCoordinates_smoothAt (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiffAt (𝓡 2) 𝓘(ℝ, Model 4) ∞ (surfaceCoordinates G C) p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact (surfaceCoordinates_smoothOn G C).contMDiffAt
    ((surfaceCoordinates_domain_isOpen G C).mem_nhds hp)

/-- The whole-surface equation, with the same point and actual chart inverse. -/
theorem surfaceCoordinates_normal_zero (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    (coordinateSplit (surfaceCoordinates G C p)).2 = 0 := by
  apply (coordinateSplit_normal_zero_iff _).mpr
  apply (C.surface_iff _ (C.chart.map_target hp)).mp
  change C.chart (C.chart.symm (Completion.surfaceMap d p)) ∈
    Set.range (Completion.surfaceMap d)
  rw [C.chart.right_inv hp]
  exact ⟨p, rfl⟩

theorem surfaceCoordinates_normal_eventually_zero (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    (fun q ↦ (coordinateSplit (surfaceCoordinates G C q)).2)
      =ᶠ[𝓝 p] (fun _ ↦ (0 : Model 2)) := by
  filter_upwards [(surfaceCoordinates_domain_isOpen G C).mem_nhds hp] with q hq
  exact surfaceCoordinates_normal_zero G C q hq

/-- The genuine manifold derivative with only its Euclidean target tangent
canonically identified. The source is the original surface tangent at p. -/
def surfaceCoordinateDerivative (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (p : Completion.Surface d) :
    letI := G.surfaceCharts
    TangentSpace (𝓡 2) p →L[ℝ] Model 4 := by
  letI := G.surfaceCharts
  exact (NormedSpace.fromTangentSpace (𝕜 := ℝ)
      (surfaceCoordinates G C p)).toContinuousLinearMap.comp
    (mfderiv (𝓡 2) 𝓘(ℝ, Model 4) (surfaceCoordinates G C) p)

/-- Compose with the original forward chart on a true neighborhood. This
recovers the actual given embedding differential, rather than assuming a
compatibility statement for the desired coordinate differential. -/
theorem surfaceCoordinates_mfderiv_injective (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    Function.Injective
      (mfderiv (𝓡 2) 𝓘(ℝ, Model 4) (surfaceCoordinates G C) p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hF := surfaceCoordinates_smoothAt G C p hp
  have hC := C.smooth.contMDiffAt
    (C.chart.open_source.mem_nhds (C.chart.map_target hp))
  have he : (C.chart ∘ surfaceCoordinates G C)
      =ᶠ[𝓝 p] Completion.surfaceMap d := by
    filter_upwards [(surfaceCoordinates_domain_isOpen G C).mem_nhds hp] with q hq
    exact C.chart.right_inv hq
  have hcomp (v : TangentSpace (𝓡 2) p) :
      mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p v =
        mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart (surfaceCoordinates G C p)
          (mfderiv (𝓡 2) 𝓘(ℝ, Model 4) (surfaceCoordinates G C) p v) := by
    have h := mfderiv_comp_apply p (hC.mdifferentiableAt (by simp))
      (hF.mdifferentiableAt (by simp)) v
    rw [he.mfderiv_eq] at h
    exact h
  intro u v huv
  apply G.surfaceEmbedding.isImmersion.mfderiv_injective (by simp) p
  exact (hcomp u).trans ((congrArg
    (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart (surfaceCoordinates G C p)) huv).trans
      (hcomp v).symm)

theorem surfaceCoordinateDerivative_injective (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    Function.Injective (surfaceCoordinateDerivative G C p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro u v huv
  apply surfaceCoordinates_mfderiv_injective G C p hp
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ)
    (surfaceCoordinates G C p)).injective
  exact huv

/-- The normal component of the actual derivative vanishes because the
normal-valued function is identically zero on a neighborhood of p. -/
theorem surfaceCoordinateDerivative_normal_zero (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ v : TangentSpace (𝓡 2) p,
      (coordinateSplit (surfaceCoordinateDerivative G C p v)).2 = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let N : Model 4 →L[ℝ] Model 2 :=
    (ContinuousLinearMap.snd ℝ (Model 2) (Model 2)).comp
      coordinateSplit.toContinuousLinearMap
  have he : (N ∘ surfaceCoordinates G C) =ᶠ[𝓝 p]
      (fun _ : Completion.Surface d ↦ (0 : Model 2)) :=
    surfaceCoordinates_normal_eventually_zero G C p hp
  have hz := he.mfderiv_eq (I := 𝓡 2) (I' := 𝓘(ℝ, Model 2))
  rw [mfderiv_const, ContinuousLinearMap.comp_zero] at hz
  intro v
  have hchain := mfderiv_comp_apply p N.mdifferentiableAt
    ((surfaceCoordinates_smoothAt G C p hp).mdifferentiableAt (by simp)) v
  rw [N.mfderiv_eq, hz] at hchain
  change N (mfderiv (𝓡 2) 𝓘(ℝ, Model 4)
    (surfaceCoordinates G C) p v) = 0
  have hnormalized := congrArg
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((N ∘ surfaceCoordinates G C) p))
    hchain.symm
  change N (mfderiv (𝓡 2) 𝓘(ℝ, Model 4)
    (surfaceCoordinates G C) p v) = 0 at hnormalized
  exact hnormalized

/-- First component of the same ordered coordinate split of the actual
surface differential. This is not a separately chosen linear map. -/
def surfaceBaseDerivative (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (p : Completion.Surface d) :
    letI := G.surfaceCharts
    TangentSpace (𝓡 2) p →L[ℝ] Model 2 := by
  letI := G.surfaceCharts
  exact ((ContinuousLinearMap.fst ℝ (Model 2) (Model 2)).comp
    coordinateSplit.toContinuousLinearMap).comp (surfaceCoordinateDerivative G C p)

theorem surfaceBaseDerivative_injective (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    Function.Injective (surfaceBaseDerivative G C p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro u v huv
  apply surfaceCoordinateDerivative_injective G C p hp
  apply coordinateSplit.injective
  apply Prod.ext
  · exact huv
  · exact (surfaceCoordinateDerivative_normal_zero G C p hp u).trans
      (surfaceCoordinateDerivative_normal_zero G C p hp v).symm

/-- The genuine surface tangent and base model both have real dimension two.
Surjectivity follows from injectivity, without an inverse-coordinate premise. -/
theorem surfaceBaseDerivative_bijective (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    Function.Bijective (surfaceBaseDerivative G C p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hi := surfaceBaseDerivative_injective G C p hp
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 2) p) =
      Module.finrank ℝ (Model 2) := rfl
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := (surfaceBaseDerivative G C p).toLinearMap)).mp hi⟩

end KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative

/-!
Actual bases from the preceding surface differential.  The two-dimensional
basis is the inverse image of the fixed base-coordinate basis.  The ambient
basis is the fixed four-dimensional coordinate basis transported by the actual
chart differential.  Its first two columns are the original surface derivative
of that surface basis; its last two are exactly the original chartNormalFrame.
Neither orientation positivity nor a quotient/frame compatibility is assumed.
-/

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.coordinateSplit_first_basis,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.chartDifferentialEquiv,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.chartDifferentialEquiv_apply,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.chartDifferentialEquiv_surface,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.surfaceBaseEquiv,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.surfaceCoordinateBasis,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.surfaceCoordinateDerivative_basis,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.chartAmbientBasis,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.chartAmbientBasis_surface,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.chartAmbientBasis_normal,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.chartAmbientBasis_frame,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.surfaceTangentRange_eq_span_chartAmbientBasis_first,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.surfaceCoordinateBasis_topForm_ne_zero,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative.chartAmbientFrame_topForm_ne_zero
  ] do
    if env.contains name then
      throwError "Actual surface/normal-frame basis declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative

open ASDNormalConventions

variable {K : Representative} {d : ImmersedDisk K}

/-- The same ordered split sends the first two actual standard columns to
the base standard basis and zero normal coordinates. -/
theorem coordinateSplit_first_basis (i : Fin 2) :
    coordinateSplit (EuclideanSpace.basisFun (Fin 4) ℝ ⟨i.val, by omega⟩) =
      (EuclideanSpace.basisFun (Fin 2) ℝ i, 0) := by
  change
    (WithLp.toLp 2 ![(EuclideanSpace.basisFun (Fin 4) ℝ ⟨i.val, by omega⟩) 0,
        (EuclideanSpace.basisFun (Fin 4) ℝ ⟨i.val, by omega⟩) 1],
      WithLp.toLp 2 ![(EuclideanSpace.basisFun (Fin 4) ℝ ⟨i.val, by omega⟩) 2,
        (EuclideanSpace.basisFun (Fin 4) ℝ ⟨i.val, by omega⟩) 3]) = _
  fin_cases i <;> apply Prod.ext
  all_goals
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [EuclideanSpace.basisFun_apply]

/-- The genuine chart differential, with only the Euclidean source tangent
canonically identified.  The final tangent cast is between equal actual
points, because the parameter hp gives C.chart (C.chart.symm (surfaceMap p))
= surfaceMap p.  It does not replace the ambient tangent by a model. -/
def chartDifferentialEquiv (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    Model 4 ≃L[ℝ] TangentSpace (𝓡 4) (Completion.surfaceMap d p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let z := surfaceCoordinates G C p
  have hC : C.chart.MDifferentiable 𝓘(ℝ, Model 4) (𝓡 4) :=
    ⟨C.smooth.mdifferentiableOn (by simp),
      C.smooth_inverse.mdifferentiableOn (by simp)⟩
  exact (((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm).trans
    (hC.mfderiv (C.chart.map_target hp))).trans
      (tangentSpaceCast (𝓡 4) (C.chart z) (Completion.surfaceMap d p))

theorem chartDifferentialEquiv_apply (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) (u : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    chartDifferentialEquiv G C p hp u =
      mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart (surfaceCoordinates G C p)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (surfaceCoordinates G C p)).symm u) :=
  rfl

/-- Transporting the actual surface-coordinate derivative through the same
forward-chart derivative recovers the original surface derivative. -/
theorem chartDifferentialEquiv_surface (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ v : TangentSpace (𝓡 2) p,
      chartDifferentialEquiv G C p hp (surfaceCoordinateDerivative G C p v) =
        mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hC := C.smooth.contMDiffAt
    (C.chart.open_source.mem_nhds (C.chart.map_target hp))
  have he : (C.chart ∘ surfaceCoordinates G C)
      =ᶠ[𝓝 p] Completion.surfaceMap d := by
    filter_upwards [(surfaceCoordinates_domain_isOpen G C).mem_nhds hp] with q hq
    exact C.chart.right_inv hq
  intro v
  have h := mfderiv_comp_apply p (hC.mdifferentiableAt (by simp))
    ((surfaceCoordinates_smoothAt G C p hp).mdifferentiableAt (by simp)) v
  rw [he.mfderiv_eq] at h
  exact h.symm

/-- This inverse is determined by the actual surface derivative, not chosen
as a substitute tangent identification. -/
def surfaceBaseEquiv (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    TangentSpace (𝓡 2) p ≃ₗ[ℝ] Model 2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact LinearEquiv.ofBijective (surfaceBaseDerivative G C p).toLinearMap
    (surfaceBaseDerivative_bijective G C p hp)

def surfaceCoordinateBasis (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map
    (surfaceBaseEquiv G C p hp).symm

theorem surfaceCoordinateDerivative_basis (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) (i : Fin 2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    surfaceCoordinateDerivative G C p (surfaceCoordinateBasis G C p hp i) =
      EuclideanSpace.basisFun (Fin 4) ℝ ⟨i.val, by omega⟩ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  apply coordinateSplit.injective
  rw [coordinateSplit_first_basis]
  apply Prod.ext
  · change (surfaceBaseEquiv G C p hp)
      ((surfaceBaseEquiv G C p hp).symm (EuclideanSpace.basisFun (Fin 2) ℝ i)) = _
    exact (surfaceBaseEquiv G C p hp).apply_symm_apply _
  · exact surfaceCoordinateDerivative_normal_zero G C p hp _

/-- The actual ordered ambient basis transported through the original chart.
In particular its normal columns are the original chartNormalFrame. -/
def chartAmbientBasis (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (Completion.surfaceMap d p)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map
    (chartDifferentialEquiv G C p hp).toLinearEquiv

theorem chartAmbientBasis_surface (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) (i : Fin 2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    chartAmbientBasis G C p hp ⟨i.val, by omega⟩ =
      mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p
        (surfaceCoordinateBasis G C p hp i) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have h := chartDifferentialEquiv_surface G C p hp
    (surfaceCoordinateBasis G C p hp i)
  rw [surfaceCoordinateDerivative_basis] at h
  exact h

theorem chartAmbientBasis_normal (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) (i : Fin 2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    chartAmbientBasis G C p hp ⟨i.val + 2, by omega⟩ =
      chartNormalFrame G C p i := rfl

theorem chartAmbientBasis_frame (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    (chartAmbientBasis G C p hp : Fin 4 →
      TangentSpace (𝓡 4) (Completion.surfaceMap d p)) =
      ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p
          (surfaceCoordinateBasis G C p hp 0),
        mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p
          (surfaceCoordinateBasis G C p hp 1),
        chartNormalFrame G C p 0, chartNormalFrame G C p 1] := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  funext i
  fin_cases i
  · exact chartAmbientBasis_surface G C p hp 0
  · exact chartAmbientBasis_surface G C p hp 1
  · exact chartAmbientBasis_normal G C p hp 0
  · exact chartAmbientBasis_normal G C p hp 1

/-- The span of the first two actual ambient chart columns is exactly the
range of the original surface differential. No hypothetical tangent plane is
used in this identity, so it can be passed directly to the actual quotient. -/
theorem surfaceTangentRange_eq_span_chartAmbientBasis_first
    (G : Completion.Geometry d) (C : ASDGeometry.AdaptedNormalChart G)
    (p : Completion.Surface d) (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    LinearMap.range (mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p).toLinearMap =
      Submodule.span ℝ (Set.range (fun i : Fin 2 =>
        chartAmbientBasis G C p hp ⟨i.val, by omega⟩)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let D := (mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p).toLinearMap
  let b := surfaceCoordinateBasis G C p hp
  have he : (fun i : Fin 2 => chartAmbientBasis G C p hp ⟨i.val, by omega⟩) =
      D ∘ b := by
    funext i
    exact chartAmbientBasis_surface G C p hp i
  rw [he, Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_top]

/-- The actual surface orientation cannot vanish on the constructed surface
basis. This does not assert that the chosen basis has positive sign. -/
theorem surfaceCoordinateBasis_topForm_ne_zero (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    G.surfaceOrientation.topForm p (surfaceCoordinateBasis G C p hp) ≠ 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hn : (G.surfaceOrientation.topForm p).toAlternatingMap ≠ 0 := by
    intro h
    apply G.surfaceOrientation.nonvanishing p
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    exact h
  exact (AlternatingMap.map_basis_ne_zero_iff (surfaceCoordinateBasis G C p hp)
    (G.surfaceOrientation.topForm p).toAlternatingMap).mpr hn

/-- The ambient orientation is nonzero on the SAME surface/normal frame.
This supplies the nonvanishing prerequisite for the separate sign choice;
it neither chooses that sign nor assumes a positive normal convention. -/
theorem chartAmbientFrame_topForm_ne_zero (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    G.ambientOrientation.topForm (Completion.surfaceMap d p)
      ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p
          (surfaceCoordinateBasis G C p hp 0),
        mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p
          (surfaceCoordinateBasis G C p hp 1),
        chartNormalFrame G C p 0, chartNormalFrame G C p 1] ≠ 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hn : (G.ambientOrientation.topForm (Completion.surfaceMap d p)).toAlternatingMap ≠ 0 := by
    intro h
    apply G.ambientOrientation.nonvanishing (Completion.surfaceMap d p)
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    exact h
  have hb := (AlternatingMap.map_basis_ne_zero_iff (chartAmbientBasis G C p hp)
    (G.ambientOrientation.topForm (Completion.surfaceMap d p)).toAlternatingMap).mpr hn
  change G.ambientOrientation.topForm (Completion.surfaceMap d p)
    (chartAmbientBasis G C p hp) ≠ 0 at hb
  rw [chartAmbientBasis_frame] at hb
  exact hb

end KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative

end -- close original EOF noncomputable section
end -- close isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative -/

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric -/
section

/-!
The actual normal quotient at p is the ambient tangent space at the original
surfaceMap p, modulo the range of the actual surface differential.  The already
constructed ambient background metric on the same G gives its positive bilinear
form by the unique orthogonal representative of each quotient class.

No new tangent norm, topology, metric instance or replacement normal plane is
installed.  These are fiberwise algebraic statements.  Smooth local coordinate
coefficients, positive orthonormal chart normalization, SO(2) transition laws,
normal connection compatibility and an actual relative tubular neighborhood
remain separate obligations.  No joint Raw construction is claimed.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric

section PositiveQuotient
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Restrict the first slot of the same form to the actual subspace. -/
def tangentCovector (B : LinearMap.BilinForm ℝ V) (W : Submodule ℝ V) :
    V →ₗ[ℝ] Module.Dual ℝ W := B.flip.compl₂ W.subtype

theorem restrictedTangentCovector_injective
    (B : LinearMap.BilinForm ℝ V) (hpos : ∀ v : V, v ≠ 0 → 0 < B v v)
    (W : Submodule ℝ V) :
    Injective ((tangentCovector B W).comp W.subtype) := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro w hw
  change ((tangentCovector B W).comp W.subtype) w = 0 at hw
  by_contra hw0
  have hv0 : (w : V) ≠ 0 := fun h => hw0 (Subtype.ext h)
  have hz : B (w : V) (w : V) = 0 :=
    congrArg (fun ell : Module.Dual ℝ W => ell w) hw
  exact (ne_of_gt (hpos (w : V) hv0)) hz

/-- Inverting the restriction solves the actual orthogonal projection equation.
The inverse is forced by the given form; it is not an arbitrary complement. -/
def restrictedTangentCovectorEquiv
    (B : LinearMap.BilinForm ℝ V) (hpos : ∀ v : V, v ≠ 0 → 0 < B v v)
    (W : Submodule ℝ V) : W ≃ₗ[ℝ] Module.Dual ℝ W :=
  LinearEquiv.ofBijective ((tangentCovector B W).comp W.subtype)
    ⟨restrictedTangentCovector_injective B hpos W,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (Subspace.dual_finrank_eq (K := ℝ) (V := W)).symm).mp
          (restrictedTangentCovector_injective B hpos W)⟩

def metricTangentialProjection
    (B : LinearMap.BilinForm ℝ V) (hpos : ∀ v : V, v ≠ 0 → 0 < B v v)
    (W : Submodule ℝ V) : V →ₗ[ℝ] W :=
  (restrictedTangentCovectorEquiv B hpos W).symm.toLinearMap.comp
    (tangentCovector B W)

theorem metricTangentialProjection_subtype
    (B : LinearMap.BilinForm ℝ V) (hpos : ∀ v : V, v ≠ 0 → 0 < B v v)
    (W : Submodule ℝ V) (w : W) :
    metricTangentialProjection B hpos W (w : V) = w :=
  (restrictedTangentCovectorEquiv B hpos W).symm_apply_apply w

theorem ker_metricTangentialProjection
    (B : LinearMap.BilinForm ℝ V) (hpos : ∀ v : V, v ≠ 0 → 0 < B v v)
    (W : Submodule ℝ V) :
    LinearMap.ker (metricTangentialProjection B hpos W) = W.orthogonalBilin B := by
  ext v
  change (restrictedTangentCovectorEquiv B hpos W).symm (tangentCovector B W v) = 0 ↔
    ∀ w ∈ W, B w v = 0
  constructor
  · intro h w hw
    have he := congrArg (restrictedTangentCovectorEquiv B hpos W) h
    have ht : tangentCovector B W v = 0 := by
      simpa only [LinearEquiv.apply_symm_apply, map_zero] using he
    exact congrArg (fun ell : Module.Dual ℝ W => ell ⟨w, hw⟩) ht
  · intro h
    have ht : tangentCovector B W v = 0 := by
      apply LinearMap.ext
      intro w
      exact h w w.property
    rw [ht, map_zero]

theorem positive_isCompl_orthogonal
    (B : LinearMap.BilinForm ℝ V) (hpos : ∀ v : V, v ≠ 0 → 0 < B v v)
    (W : Submodule ℝ V) : IsCompl W (W.orthogonalBilin B) := by
  rw [← ker_metricTangentialProjection B hpos W]
  exact LinearMap.isCompl_of_proj (metricTangentialProjection_subtype B hpos W)

/-- The unique representative perpendicular to the actual tangent subspace. -/
def quotientOrthogonalRepresentative
    (B : LinearMap.BilinForm ℝ V) (hpos : ∀ v : V, v ≠ 0 → 0 < B v v)
    (W : Submodule ℝ V) : (V ⧸ W) →ₗ[ℝ] V :=
  (W.orthogonalBilin B).subtype.comp
    (W.quotientEquivOfIsCompl (W.orthogonalBilin B)
      (positive_isCompl_orthogonal B hpos W)).toLinearMap

theorem quotientOrthogonalRepresentative_injective
    (B : LinearMap.BilinForm ℝ V) (hpos : ∀ v : V, v ≠ 0 → 0 < B v v)
    (W : Submodule ℝ V) : Injective (quotientOrthogonalRepresentative B hpos W) := by
  intro u v h
  apply (W.quotientEquivOfIsCompl (W.orthogonalBilin B)
    (positive_isCompl_orthogonal B hpos W)).injective
  exact Subtype.ext h

theorem quotientOrthogonalRepresentative_mem
    (B : LinearMap.BilinForm ℝ V) (hpos : ∀ v : V, v ≠ 0 → 0 < B v v)
    (W : Submodule ℝ V) (q : V ⧸ W) :
    quotientOrthogonalRepresentative B hpos W q ∈ W.orthogonalBilin B :=
  (W.quotientEquivOfIsCompl (W.orthogonalBilin B)
    (positive_isCompl_orthogonal B hpos W) q).property

theorem quotientOrthogonalRepresentative_class
    (B : LinearMap.BilinForm ℝ V) (hpos : ∀ v : V, v ≠ 0 → 0 < B v v)
    (W : Submodule ℝ V) (q : V ⧸ W) :
    W.mkQ (quotientOrthogonalRepresentative B hpos W q) = q :=
  Submodule.mk_quotientEquivOfIsCompl_apply
    (positive_isCompl_orthogonal B hpos W) q

def quotientPositiveBilin
    (B : LinearMap.BilinForm ℝ V) (hpos : ∀ v : V, v ≠ 0 → 0 < B v v)
    (W : Submodule ℝ V) : LinearMap.BilinForm ℝ (V ⧸ W) :=
  B.compl₁₂ (quotientOrthogonalRepresentative B hpos W)
    (quotientOrthogonalRepresentative B hpos W)

theorem quotientPositiveBilin_apply
    (B : LinearMap.BilinForm ℝ V) (hpos : ∀ v : V, v ≠ 0 → 0 < B v v)
    (W : Submodule ℝ V) (u v : V ⧸ W) :
    quotientPositiveBilin B hpos W u v =
      B (quotientOrthogonalRepresentative B hpos W u)
        (quotientOrthogonalRepresentative B hpos W v) := rfl

theorem quotientPositiveBilin_symmetric
    (B : LinearMap.BilinForm ℝ V) (hpos : ∀ v : V, v ≠ 0 → 0 < B v v)
    (hsymm : ∀ u v : V, B u v = B v u) (W : Submodule ℝ V) :
    ∀ u v : V ⧸ W, quotientPositiveBilin B hpos W u v =
      quotientPositiveBilin B hpos W v u := by
  intro u v
  exact hsymm _ _

theorem quotientPositiveBilin_positive
    (B : LinearMap.BilinForm ℝ V) (hpos : ∀ v : V, v ≠ 0 → 0 < B v v)
    (W : Submodule ℝ V) (q : V ⧸ W) (hq : q ≠ 0) :
    0 < quotientPositiveBilin B hpos W q q := by
  apply hpos
  intro h
  apply hq
  apply quotientOrthogonalRepresentative_injective B hpos W
  exact h.trans (map_zero (quotientOrthogonalRepresentative B hpos W)).symm

end PositiveQuotient

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261025.NativeGivenGeometryBackgroundMetric

variable {K : Representative} {d : ImmersedDisk K}

/-- Exactly the range of the derivative of the original embedded surface. -/
def actualSurfaceTangentRange (G : Completion.Geometry d) (p : Completion.Surface d) :
    letI := G.ambientCharts
    Submodule ℝ (TangentSpace (𝓡 4) (Completion.surfaceMap d p)) := by
  letI := G.ambientCharts
  letI := G.surfaceCharts
  exact LinearMap.range (mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p).toLinearMap

/-- This is the actual tangent quotient, with its inherited algebraic structure. -/
abbrev ActualNormalQuotient (G : Completion.Geometry d) (p : Completion.Surface d) : Type := by
  letI := G.ambientCharts
  exact TangentSpace (𝓡 4) (Completion.surfaceMap d p) ⧸ actualSurfaceTangentRange G p

theorem actualSurfaceTangentRange_finrank
    (G : Completion.Geometry d) (p : Completion.Surface d) :
    Module.finrank ℝ (actualSurfaceTangentRange G p) = 2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hi : Injective (mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p) :=
    G.surfaceEmbedding.isImmersion.mfderiv_injective (by simp) p
  change Module.finrank ℝ
    (LinearMap.range (mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p).toLinearMap) = 2
  rw [LinearMap.finrank_range_of_inj hi]
  change Module.finrank ℝ (Model 2) = 2
  exact finrank_euclideanSpace_fin

theorem actualNormalQuotient_finrank
    (G : Completion.Geometry d) (p : Completion.Surface d) :
    Module.finrank ℝ (ActualNormalQuotient G p) = 2 := by
  letI := G.ambientCharts
  have h := (actualSurfaceTangentRange G p).finrank_quotient_add_finrank
  have h4 : Module.finrank ℝ
      (TangentSpace (𝓡 4) (Completion.surfaceMap d p)) = 4 := finrank_euclideanSpace_fin
  rw [actualSurfaceTangentRange_finrank, h4] at h
  change Module.finrank ℝ
    (TangentSpace (𝓡 4) (Completion.surfaceMap d p) ⧸ actualSurfaceTangentRange G p) = 2
  omega

/-- The same already-constructed ambient metric, viewed as a bilinear form.
No norm or new metric instance is installed on the tangent space. -/
def actualAmbientMetricBilin (G : Completion.Geometry d) (p : Completion.Surface d) :
    letI := G.ambientCharts
    LinearMap.BilinForm ℝ (TangentSpace (𝓡 4) (Completion.surfaceMap d p)) := by
  letI := G.ambientCharts
  let T := (givenAmbientBackgroundMetric G).tensor (Completion.surfaceMap d p)
  exact LinearMap.mk₂ ℝ (fun u v => T u v)
    (by intro u v w; simp only [map_add, ContinuousLinearMap.add_apply])
    (by intro c u v; simp only [map_smul, ContinuousLinearMap.smul_apply])
    (by intro u v w; simp only [map_add])
    (by intro c u v; simp only [map_smul])

theorem actualAmbientMetricBilin_apply
    (G : Completion.Geometry d) (p : Completion.Surface d) :
    letI := G.ambientCharts
    ∀ u v : TangentSpace (𝓡 4) (Completion.surfaceMap d p),
      actualAmbientMetricBilin G p u v =
        (givenAmbientBackgroundMetric G).tensor (Completion.surfaceMap d p) u v := by
  letI := G.ambientCharts
  intro u v
  rfl

theorem actualAmbientMetricBilin_symmetric
    (G : Completion.Geometry d) (p : Completion.Surface d) :
    letI := G.ambientCharts
    ∀ u v : TangentSpace (𝓡 4) (Completion.surfaceMap d p),
      actualAmbientMetricBilin G p u v = actualAmbientMetricBilin G p v u := by
  letI := G.ambientCharts
  intro u v
  exact (givenAmbientBackgroundMetric G).symmetric (Completion.surfaceMap d p) u v

theorem actualAmbientMetricBilin_positive
    (G : Completion.Geometry d) (p : Completion.Surface d) :
    letI := G.ambientCharts
    ∀ v : TangentSpace (𝓡 4) (Completion.surfaceMap d p), v ≠ 0 →
      0 < actualAmbientMetricBilin G p v v := by
  letI := G.ambientCharts
  intro v hv
  exact (givenAmbientBackgroundMetric G).positive (Completion.surfaceMap d p) v hv

def actualNormalQuotientRepresentative
    (G : Completion.Geometry d) (p : Completion.Surface d) :
    letI := G.ambientCharts
    ActualNormalQuotient G p →ₗ[ℝ] TangentSpace (𝓡 4) (Completion.surfaceMap d p) := by
  letI := G.ambientCharts
  exact quotientOrthogonalRepresentative (actualAmbientMetricBilin G p)
    (actualAmbientMetricBilin_positive G p) (actualSurfaceTangentRange G p)

theorem actualNormalQuotientRepresentative_class
    (G : Completion.Geometry d) (p : Completion.Surface d) (q : ActualNormalQuotient G p) :
    letI := G.ambientCharts
    (actualSurfaceTangentRange G p).mkQ (actualNormalQuotientRepresentative G p q) = q := by
  letI := G.ambientCharts
  exact quotientOrthogonalRepresentative_class (actualAmbientMetricBilin G p)
    (actualAmbientMetricBilin_positive G p) (actualSurfaceTangentRange G p) q

/-- Orthogonality is to actual surface tangent vectors at the same point. -/
theorem actualNormalQuotientRepresentative_orthogonal_surface
    (G : Completion.Geometry d) (p : Completion.Surface d) (q : ActualNormalQuotient G p) :
    letI := G.ambientCharts
    letI := G.surfaceCharts
    ∀ v : TangentSpace (𝓡 2) p,
      (givenAmbientBackgroundMetric G).tensor (Completion.surfaceMap d p)
        (mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p v)
        (actualNormalQuotientRepresentative G p q) = 0 := by
  letI := G.ambientCharts
  letI := G.surfaceCharts
  intro v
  have h := quotientOrthogonalRepresentative_mem (actualAmbientMetricBilin G p)
    (actualAmbientMetricBilin_positive G p) (actualSurfaceTangentRange G p) q
  exact h _ ⟨v, rfl⟩

/-- A positive bilinear form on every actual quotient normal plane of the same
G. Smooth bundle/local-frame claims are deliberately not part of this output. -/
def actualNormalQuotientMetric (G : Completion.Geometry d) (p : Completion.Surface d) :
    LinearMap.BilinForm ℝ (ActualNormalQuotient G p) := by
  letI := G.ambientCharts
  exact quotientPositiveBilin (actualAmbientMetricBilin G p)
    (actualAmbientMetricBilin_positive G p) (actualSurfaceTangentRange G p)

theorem actualNormalQuotientMetric_symmetric
    (G : Completion.Geometry d) (p : Completion.Surface d) (u v : ActualNormalQuotient G p) :
    actualNormalQuotientMetric G p u v = actualNormalQuotientMetric G p v u := by
  letI := G.ambientCharts
  exact quotientPositiveBilin_symmetric (actualAmbientMetricBilin G p)
    (actualAmbientMetricBilin_positive G p) (actualAmbientMetricBilin_symmetric G p)
    (actualSurfaceTangentRange G p) u v

theorem actualNormalQuotientMetric_positive
    (G : Completion.Geometry d) (p : Completion.Surface d)
    (v : ActualNormalQuotient G p) (hv : v ≠ 0) :
    0 < actualNormalQuotientMetric G p v v := by
  letI := G.ambientCharts
  exact quotientPositiveBilin_positive (actualAmbientMetricBilin G p)
    (actualAmbientMetricBilin_positive G p) (actualSurfaceTangentRange G p) v hv

end KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric

end -- close original EOF noncomputable section
end -- close isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric -/

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativeAdaptedChartOrientationOperations -/
section

/-!
Operations on the original adapted charts of the SAME given completion.
The reflection is the existing literal secondPlaneReflection, already proved
to be [z0,z1,z2,-z3], norm-preserving and of determinant -1. Its map and its
existing owner are reused, not redefined here.

Precomposition changes the sign of the second actual normal derivative vector.
Restriction keeps the actual chart maps and both original normal vectors.
These operations alone do not assert a positive atlas, SO(2) transitions,
connection compatibility, a tubular neighborhood or a joint Raw construction.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDNormalConventions

namespace KnotHolonomy.ContractRevision20261025.NativeAdaptedChartOrientationOperations

variable {K : Representative} {d : ImmersedDisk K}

theorem normalReflection_fixed (z : Model 4) (hz : z 3 = 0) :
    secondPlaneReflection z = z := by
  rw [secondPlaneReflection_coordinates]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [hz]

theorem normalReflection_second_basis :
    secondPlaneReflection (EuclideanSpace.basisFun (Fin 4) ℝ 2) =
      EuclideanSpace.basisFun (Fin 4) ℝ 2 := by
  apply normalReflection_fixed
  simp [EuclideanSpace.basisFun_apply]

theorem normalReflection_third_basis :
    secondPlaneReflection (EuclideanSpace.basisFun (Fin 4) ℝ 3) =
      -(EuclideanSpace.basisFun (Fin 4) ℝ 3) := by
  rw [secondPlaneReflection_coordinates]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

/-- Precomposition of the original chart by the existing normal reflection. -/
def reflectedNormalChart (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) : ASDGeometry.AdaptedNormalChart G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  refine {
    chart := secondPlaneReflection.toHomeomorph.transOpenPartialHomeomorph C.chart
    smooth := ?_
    smooth_inverse := ?_
    surface_iff := ?_
  }
  · exact C.smooth.comp secondPlaneReflection.contDiff.contMDiff.contMDiffOn
      (fun _ hz => hz)
  · exact secondPlaneReflection.symm.contDiff.contMDiff.comp_contMDiffOn C.smooth_inverse
  · intro z hz
    change C.chart (secondPlaneReflection z) ∈ range (Completion.surfaceMap d) ↔
      z 2 = 0 ∧ z 3 = 0
    change secondPlaneReflection z ∈ C.chart.source at hz
    rw [C.surface_iff (secondPlaneReflection z) hz, secondPlaneReflection_coordinates]
    simp

theorem reflectedNormalChart_target (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) :
    (reflectedNormalChart G C).chart.target = C.chart.target := rfl

theorem chart_inverse_normal_zero (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    (C.chart.symm (Completion.surfaceMap d p)) 2 = 0 ∧
      (C.chart.symm (Completion.surfaceMap d p)) 3 = 0 := by
  apply (C.surface_iff _ (C.chart.map_target hp)).mp
  rw [C.chart.right_inv hp]
  exact ⟨p, rfl⟩

theorem reflectedNormalChart_inverse_surface (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    (reflectedNormalChart G C).chart.symm (Completion.surfaceMap d p) =
      C.chart.symm (Completion.surfaceMap d p) := by
  change secondPlaneReflection.symm (C.chart.symm (Completion.surfaceMap d p)) = _
  apply secondPlaneReflection.injective
  rw [secondPlaneReflection.apply_symm_apply,
    normalReflection_fixed _ (chart_inverse_normal_zero G C p hp).2]

/-- The actual derivative of the reflected chart, in the unchanged four
coordinates. The reflection fixes this point because it lies on the surface. -/
theorem reflectedNormalChart_derivative (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) (v : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (reflectedNormalChart G C).chart
        ((reflectedNormalChart G C).chart.symm (Completion.surfaceMap d p)) v =
      mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart
        (C.chart.symm (Completion.surfaceMap d p)) (secondPlaneReflection v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let z := C.chart.symm (Completion.surfaceMap d p)
  have hz : z ∈ C.chart.source := C.chart.map_target hp
  have hfixed : secondPlaneReflection z = z :=
    normalReflection_fixed z (chart_inverse_normal_zero G C p hp).2
  have hC : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) C.chart
      (secondPlaneReflection z) := by
    rw [hfixed]
    exact (C.smooth.contMDiffAt (C.chart.open_source.mem_nhds hz)).mdifferentiableAt
      (by simp)
  rw [reflectedNormalChart_inverse_surface G C p hp]
  change mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (C.chart ∘ secondPlaneReflection) z v = _
  have h := mfderiv_comp_apply z hC secondPlaneReflection.mdifferentiableAt v
  rw [secondPlaneReflection.mfderiv_eq, hfixed] at h
  exact h

theorem reflectedNormalChart_first_frame (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    letI := G.ambientCharts
    chartNormalFrame G (reflectedNormalChart G C) p 0 = chartNormalFrame G C p 0 := by
  letI := G.ambientCharts
  change mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (reflectedNormalChart G C).chart _
      (EuclideanSpace.basisFun (Fin 4) ℝ 2) = _
  rw [reflectedNormalChart_derivative G C p hp, normalReflection_second_basis]
  rfl

theorem reflectedNormalChart_second_frame (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    letI := G.ambientCharts
    chartNormalFrame G (reflectedNormalChart G C) p 1 = -chartNormalFrame G C p 1 := by
  letI := G.ambientCharts
  change mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (reflectedNormalChart G C).chart _
      (EuclideanSpace.basisFun (Fin 4) ℝ 3) = _
  rw [reflectedNormalChart_derivative G C p hp, normalReflection_third_basis, map_neg]
  rfl

/-- An open restriction preserves the original two maps and surface equation. -/
def restrictNormalChart (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (U : Set (Model 4)) (hU : IsOpen U) :
    ASDGeometry.AdaptedNormalChart G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact {
    chart := C.chart.restrOpen U hU
    smooth := C.smooth.mono (fun _ hz => hz.1)
    smooth_inverse := C.smooth_inverse.mono (fun _ hz => hz.1)
    surface_iff := fun z hz => C.surface_iff z hz.1
  }

theorem restrictNormalChart_target (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (U : Set (Model 4)) (hU : IsOpen U) :
    (restrictNormalChart G C U hU).chart.target =
      C.chart.target ∩ C.chart.symm ⁻¹' U := rfl

theorem restrictNormalChart_frame (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (U : Set (Model 4)) (hU : IsOpen U)
    (p : Completion.Surface d) (i : Fin 2) :
    letI := G.ambientCharts
    chartNormalFrame G (restrictNormalChart G C U hU) p i = chartNormalFrame G C p i := rfl

theorem restrictNormalChart_cover (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (U : Set (Model 4)) (hU : IsOpen U)
    (p : Completion.Surface d) (hp : Completion.surfaceMap d p ∈ C.chart.target)
    (hz : C.chart.symm (Completion.surfaceMap d p) ∈ U) :
    Completion.surfaceMap d p ∈ (restrictNormalChart G C U hU).chart.target :=
  ⟨hp, hz⟩

theorem restrictNormalChart_positive (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (U : Set (Model 4)) (hU : IsOpen U)
    (hC : PositiveNormalChartCondition G C) :
    PositiveNormalChartCondition G (restrictNormalChart G C U hU) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro p hp v hv
  exact hC p hp.1 v hv

end KnotHolonomy.ContractRevision20261025.NativeAdaptedChartOrientationOperations

/-!
The actual ambient top form with the two actual normal vectors inserted gives
an alternating two-form on the original surface tangent.  The even block swap
keeps the original surface-first/normal-second ordering and its sign.  Ratios
of two top forms are computed on a genuine basis; no desired sign is assumed
as an existence result.  The separate local-continuity and chart-selection
step must still construct a positive chart around each actual surface point.
-/
namespace KnotHolonomy.ContractRevision20261025.NativeAdaptedChartOrientationOperations

section TopFormAlgebra
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- Moving the ordered normal pair past the ordered surface pair is even. -/
theorem alternating_four_block_swap
    (A : ContinuousAlternatingMap ℝ V ℝ (Fin 4)) (a b c d : V) :
    A ![c,d,a,b] = A ![a,b,c,d] := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  have hs : Equiv.Perm.sign σ = 1 := by
    simp [σ]
  have hv : (![c,d,a,b] : Fin 4 → V) ∘ σ = ![a,b,c,d] := by
    funext i
    fin_cases i <;> simp [σ, Function.comp_def, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  have h := A.toAlternatingMap.map_perm ![c,d,a,b] σ
  rw [hv,hs] at h
  simpa only [one_smul, ContinuousAlternatingMap.coe_toAlternatingMap] using h.symm

/-- Negating just the second normal vector negates the actual four-form. -/
theorem alternating_four_last_neg
    (A : ContinuousAlternatingMap ℝ V ℝ (Fin 4)) (a b c d : V) :
    A ![a,b,c,-d] = -A ![a,b,c,d] := by
  have h := A.toAlternatingMap.map_update_neg ![a,b,c,d] (3 : Fin 4) d
  have hm : Function.update (![a,b,c,d] : Fin 4 → V) 3 (-d) = ![a,b,c,-d] := by
    funext i
    fin_cases i <;> simp
  have hp : Function.update (![a,b,c,d] : Fin 4 → V) 3 d = ![a,b,c,d] := by
    funext i
    fin_cases i <;> simp
  rw [hm,hp] at h
  exact h

/-- Two top-degree forms differ by the ratio of their values on the same
actual basis. This is a scalar identity, not an orientation hypothesis. -/
theorem twoForm_ratio_formula
    (A B : ContinuousAlternatingMap ℝ V ℝ (Fin 2))
    (b : Module.Basis (Fin 2) ℝ V) (hb : B b ≠ 0) (v : Fin 2 → V) :
    A v = (A b / B b) * B v := by
  have hA := congrArg (fun F : V [⋀^Fin 2]→ₗ[ℝ] ℝ => F v)
    (A.toAlternatingMap.eq_smul_basis_det b)
  have hB := congrArg (fun F : V [⋀^Fin 2]→ₗ[ℝ] ℝ => F v)
    (B.toAlternatingMap.eq_smul_basis_det b)
  simp only [AlternatingMap.smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.coe_toAlternatingMap] at hA hB
  rw [hA,hB]
  field_simp

/-- A positive ratio therefore preserves positivity on every oriented pair. -/
theorem twoForm_positive_of_ratio
    (A B : ContinuousAlternatingMap ℝ V ℝ (Fin 2))
    (b : Module.Basis (Fin 2) ℝ V) (hb : B b ≠ 0)
    (hr : 0 < A b / B b) (v : Fin 2 → V) (hv : 0 < B v) :
    0 < A v := by
  rw [twoForm_ratio_formula A B b hb v]
  exact mul_pos hr hv

end TopFormAlgebra

variable {K : Representative} {d : ImmersedDisk K}

/-- Insert the two ORIGINAL normal vectors into the ORIGINAL ambient form,
then pull the remaining two slots back by the ORIGINAL surface differential. -/
def normalOrientationForm (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (p : Completion.Surface d) :
    letI := G.surfaceCharts
    ContinuousAlternatingMap ℝ (TangentSpace (𝓡 2) p) ℝ (Fin 2) := by
  letI := G.ambientCharts
  letI := G.surfaceCharts
  let A := G.ambientOrientation.topForm (Completion.surfaceMap d p)
  let D := mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p
  let F : (TangentSpace (𝓡 2) p) [⋀^Fin 2]→ₗ[ℝ] ℝ :=
    ((A.toAlternatingMap.curryLeft (chartNormalFrame G C p 0)).curryLeft
      (chartNormalFrame G C p 1)).compLinearMap D.toLinearMap
  refine { F with cont := ?_ }
  change Continuous (fun v : Fin 2 → TangentSpace (𝓡 2) p =>
    A (Matrix.vecCons (chartNormalFrame G C p 0)
      (Matrix.vecCons (chartNormalFrame G C p 1) (fun i => D (v i)))))
  apply A.cont.comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  · exact continuous_const
  · exact D.continuous.comp (continuous_apply 0)
  · exact D.continuous.comp (continuous_apply 1)

/-- The even block swap restores exactly the original contract's order. -/
theorem normalOrientationForm_apply (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (p : Completion.Surface d) :
    letI := G.ambientCharts
    letI := G.surfaceCharts
    ∀ v : Fin 2 → TangentSpace (𝓡 2) p,
      normalOrientationForm G C p v =
        G.ambientOrientation.topForm (Completion.surfaceMap d p)
          ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (v 0),
            mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (v 1),
            chartNormalFrame G C p 0, chartNormalFrame G C p 1] := by
  letI := G.ambientCharts
  letI := G.surfaceCharts
  intro v
  change G.ambientOrientation.topForm (Completion.surfaceMap d p)
    (Matrix.vecCons (chartNormalFrame G C p 0)
      (Matrix.vecCons (chartNormalFrame G C p 1)
        (fun i => mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (v i)))) = _
  have he : Matrix.vecCons (chartNormalFrame G C p 0)
      (Matrix.vecCons (chartNormalFrame G C p 1)
        (fun i : Fin 2 => mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (v i))) =
      ![chartNormalFrame G C p 0, chartNormalFrame G C p 1,
        mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (v 0),
        mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (v 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact alternating_four_block_swap _ _ _ _ _

/-- Reflection negates the genuine induced two-form on the same surface. -/
theorem normalOrientationForm_reflected (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    letI := G.surfaceCharts
    normalOrientationForm G (reflectedNormalChart G C) p = -normalOrientationForm G C p := by
  letI := G.ambientCharts
  letI := G.surfaceCharts
  apply ContinuousAlternatingMap.ext
  intro v
  change normalOrientationForm G (reflectedNormalChart G C) p v =
    -(normalOrientationForm G C p v)
  rw [normalOrientationForm_apply, normalOrientationForm_apply,
    reflectedNormalChart_first_frame G C p hp, reflectedNormalChart_second_frame G C p hp]
  exact alternating_four_last_neg _ _ _ _ _

theorem normalOrientationForm_restricted (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (U : Set (Model 4)) (hU : IsOpen U)
    (p : Completion.Surface d) :
    letI := G.surfaceCharts
    normalOrientationForm G (restrictNormalChart G C U hU) p =
      normalOrientationForm G C p := rfl

/-- This is the original condition, expressed by the actual induced form. -/
theorem positiveNormalChartCondition_iff (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) :
    letI := G.surfaceCharts
    PositiveNormalChartCondition G C ↔
      ∀ p : Completion.Surface d, Completion.surfaceMap d p ∈ C.chart.target →
        ∀ v : Fin 2 → TangentSpace (𝓡 2) p,
          0 < G.surfaceOrientation.topForm p v → 0 < normalOrientationForm G C p v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  unfold PositiveNormalChartCondition
  simp only [normalOrientationForm_apply]

end KnotHolonomy.ContractRevision20261025.NativeAdaptedChartOrientationOperations

end -- close original EOF noncomputable section
end -- close isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativeAdaptedChartOrientationOperations -/

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient -/
section

/-!
The orientation coefficient of the actual surface-coordinate basis, on the
actual open preimage of an original adapted chart of the SAME completion G.

All continuity calculations use one fixed surface chart extChartAt a. The
Jacobian is the ordinary derivative of the first two actual coordinates of
C.symm (surfaceMap (extChartAt a).symm x). Its factorization through the
actual surfaceBaseDerivative proves that it is bijective. The original
surface top form evaluated on surfaceCoordinateBasis is exactly the actual
pullback density of this fixed parametrization divided by that Jacobian's
determinant. The denominator is proved nonzero, not assumed.

No ordinary continuity of a matrix written using the moving chartAt p is
asserted. No positive orientation, normal compatibility, metric, tubular
construction, joint Raw, or changed surface map is an input or an output.
The scalar coefficient is continuous and nowhere zero on the genuine
surface-domain subtype; its sign remains a separate local choice.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261025.NativeGivenGeometryAdaptedCharts
open KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative
open KnotHolonomy.ContractRevision20261025.NativeOrientationPullbackDensity

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.fixedSurfaceChart,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.fixedSurfaceDomain,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.fixedSurfaceDomain_isOpen,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.fixedSurfaceInverse_smoothAt,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.fixedSurfaceParamDerivative,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.fixedSurfaceParamDerivative_bijective,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.fixedSurfaceBaseMap,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.fixedSurfaceBaseMap_contDiffAt,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.fixedSurfaceBaseDerivative_eq,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.fixedSurfaceBaseDerivative_bijective,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.fixedSurfaceBaseJacobian,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.fixedSurfaceBaseJacobian_continuousOn,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.fixedSurfaceBaseJacobian_ne_zero,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.orientationDensity_eq_surfaceBasis_mul_jacobian,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.fixedChartSurfaceCoefficient,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.fixedChartSurfaceCoefficient_eq,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.fixedChartSurfaceCoefficient_continuousOn,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.fixedChartSurfaceCoefficient_ne_zero,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.surfaceBasisCoefficient,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.surfaceBasisCoefficient_continuous,
    `KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient.surfaceBasisCoefficient_ne_zero
  ] do
    if env.contains name then
      throwError "Actual surface orientation-coefficient declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient

variable {K : Representative} {d : ImmersedDisk K}

/-- A fixed original surface chart, using the supplied G charted-space
structure. Its center a does not change as the coordinate x varies. -/
def fixedSurfaceChart (G : Completion.Geometry d) (a : Completion.Surface d) :
    PartialEquiv (Completion.Surface d) (Model 2) := by
  letI := G.surfaceCharts
  exact extChartAt (𝓡 2) a

/-- Both genuine domains are retained: the fixed surface chart target and
the preimage of the original adapted normal chart's target. -/
def fixedSurfaceDomain (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (a : Completion.Surface d) :
    Set (Model 2) :=
  (fixedSurfaceChart G a).target ∩ (fixedSurfaceChart G a).symm ⁻¹'
    ((Completion.surfaceMap d) ⁻¹' C.chart.target)

theorem fixedSurfaceDomain_isOpen (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (a : Completion.Surface d) :
    IsOpen (fixedSurfaceDomain G C a) := by
  letI := G.surfaceCharts
  exact (continuousOn_extChartAt_symm (I := 𝓡 2) a).isOpen_inter_preimage
    (isOpen_extChartAt_target (I := 𝓡 2) a) (surfaceCoordinates_domain_isOpen G C)

theorem fixedSurfaceInverse_smoothAt (G : Completion.Geometry d)
    (a : Completion.Surface d) (x : Model 2)
    (hx : x ∈ (fixedSurfaceChart G a).target) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiffAt 𝓘(ℝ, Model 2) (𝓡 2) ∞ (fixedSurfaceChart G a).symm x := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact (contMDiffOn_extChartAt_symm (I := 𝓡 2) (n := ∞) a).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 2) a).mem_nhds hx)

/-- Only the Euclidean source tangent is canonically identified. The target
is still the actual tangent at the actual inverse-chart point. -/
def fixedSurfaceParamDerivative (G : Completion.Geometry d)
    (a : Completion.Surface d) (x : Model 2) :
    letI := G.surfaceCharts
    Model 2 →L[ℝ] TangentSpace (𝓡 2) ((fixedSurfaceChart G a).symm x) := by
  letI := G.surfaceCharts
  exact (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) (fixedSurfaceChart G a).symm x).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap

theorem fixedSurfaceParamDerivative_bijective (G : Completion.Geometry d)
    (a : Completion.Surface d) (x : Model 2)
    (hx : x ∈ (fixedSurfaceChart G a).target) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    Bijective (fixedSurfaceParamDerivative G a x) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hi : (mfderiv 𝓘(ℝ, Model 2) (𝓡 2)
      (fixedSurfaceChart G a).symm x).IsInvertible := by
    change (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) (extChartAt (𝓡 2) a).symm x).IsInvertible
    have h := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 2) (x := a) hx
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
    exact h
  exact hi.bijective.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.bijective

/-- The first TWO ACTUAL C-coordinates in the one fixed surface chart. -/
def fixedSurfaceBaseMap (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (a : Completion.Surface d) :
    Model 2 → Model 2 :=
  fun x => (coordinateSplit
    (surfaceCoordinates G C ((fixedSurfaceChart G a).symm x))).1

theorem fixedSurfaceBaseMap_contDiffAt (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (a : Completion.Surface d)
    (x : Model 2) (hx : x ∈ fixedSurfaceDomain G C a) :
    ContDiffAt ℝ ∞ (fixedSurfaceBaseMap G C a) x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let L : Model 4 →L[ℝ] Model 2 :=
    (ContinuousLinearMap.fst ℝ (Model 2) (Model 2)).comp
      coordinateSplit.toContinuousLinearMap
  have hF := (surfaceCoordinates_smoothAt G C ((fixedSurfaceChart G a).symm x) hx.2).comp
    x (fixedSurfaceInverse_smoothAt G a x hx.1)
  exact ((L.contDiff.contMDiff.contMDiffAt).comp x hF).contDiffAt

/-- The ordinary Jacobian in the fixed chart is the COMPOSITION of the
already proved actual surface base derivative and the actual inverse-chart
derivative. This is a proved chain rule, not a compatibility premise. -/
theorem fixedSurfaceBaseDerivative_eq (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (a : Completion.Surface d)
    (x : Model 2) (hx : x ∈ fixedSurfaceDomain G C a) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    fderiv ℝ (fixedSurfaceBaseMap G C a) x =
      (surfaceBaseDerivative G C ((fixedSurfaceChart G a).symm x)).comp
        (fixedSurfaceParamDerivative G a x) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let e := fixedSurfaceChart G a
  let F : Model 2 → Model 4 := surfaceCoordinates G C ∘ e.symm
  let L : Model 4 →L[ℝ] Model 2 :=
    (ContinuousLinearMap.fst ℝ (Model 2) (Model 2)).comp
      coordinateSplit.toContinuousLinearMap
  have hs := (surfaceCoordinates_smoothAt G C (e.symm x) hx.2).mdifferentiableAt
    (by simp)
  have he := (fixedSurfaceInverse_smoothAt G a x hx.1).mdifferentiableAt (by simp)
  have hF : MDifferentiableAt 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 4) F x := hs.comp x he
  apply ContinuousLinearMap.ext
  intro v
  let u := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v
  have hc := mfderiv_comp_apply x L.mdifferentiableAt hF u
  rw [L.mfderiv_eq] at hc
  have hn := congrArg
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((L ∘ F) x)) hc
  rw [mfderiv_eq_fderiv (f := L ∘ F)] at hn
  change fderiv ℝ (fixedSurfaceBaseMap G C a) x v =
    L (mfderiv 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 4) F x u) at hn
  calc
    fderiv ℝ (fixedSurfaceBaseMap G C a) x v =
        L (mfderiv 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 4) F x u) := hn
    _ = L (mfderiv (𝓡 2) 𝓘(ℝ, Model 4) (surfaceCoordinates G C) (e.symm x)
        (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) e.symm x u)) :=
      congrArg L (mfderiv_comp_apply x hs he u)
    _ = ((surfaceBaseDerivative G C ((fixedSurfaceChart G a).symm x)).comp
        (fixedSurfaceParamDerivative G a x)) v := rfl

theorem fixedSurfaceBaseDerivative_bijective (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (a : Completion.Surface d)
    (x : Model 2) (hx : x ∈ fixedSurfaceDomain G C a) :
    Bijective (fderiv ℝ (fixedSurfaceBaseMap G C a) x) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  rw [fixedSurfaceBaseDerivative_eq G C a x hx]
  exact (surfaceBaseDerivative_bijective G C ((fixedSurfaceChart G a).symm x) hx.2).comp
    (fixedSurfaceParamDerivative_bijective G a x hx.1)

/-- Ordered determinant of the actual fixed-coordinate Jacobian. -/
def fixedSurfaceBaseJacobian (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (a : Completion.Surface d)
    (x : Model 2) : ℝ :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
    (fun i => fderiv ℝ (fixedSurfaceBaseMap G C a) x
      (EuclideanSpace.basisFun (Fin 2) ℝ i))

theorem fixedSurfaceBaseJacobian_continuousOn (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (a : Completion.Surface d) :
    ContinuousOn (fixedSurfaceBaseJacobian G C a) (fixedSurfaceDomain G C a) := by
  intro x hx
  have hJ : ContinuousAt (fderiv ℝ (fixedSurfaceBaseMap G C a)) x :=
    ((fixedSurfaceBaseMap_contDiffAt G C a x hx).fderiv_right (m := ∞) (by simp)).continuousAt
  exact ((coordinate_determinant_continuous (n := 2)).continuousAt.comp hJ).continuousWithinAt

theorem fixedSurfaceBaseJacobian_ne_zero (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (a : Completion.Surface d)
    (x : Model 2) (hx : x ∈ fixedSurfaceDomain G C a) :
    fixedSurfaceBaseJacobian G C a x ≠ 0 := by
  let J := fderiv ℝ (fixedSurfaceBaseMap G C a) x
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map
    (LinearEquiv.ofBijective J.toLinearMap (fixedSurfaceBaseDerivative_bijective G C a x hx))
  exact ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.isUnit_det b).ne_zero

/-- Exact top-form identity at the SAME actual inverse-chart point. The
ordered determinant carries the original sign without absolute values. -/
theorem orientationDensity_eq_surfaceBasis_mul_jacobian (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (a : Completion.Surface d)
    (x : Model 2) (hx : x ∈ fixedSurfaceDomain G C a) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    orientationPullbackDensity G.surfaceOrientation (fixedSurfaceChart G a).symm x =
      G.surfaceOrientation.topForm ((fixedSurfaceChart G a).symm x)
        (surfaceCoordinateBasis G C ((fixedSurfaceChart G a).symm x) hx.2) *
      fixedSurfaceBaseJacobian G C a x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let p := (fixedSurfaceChart G a).symm x
  let b := surfaceCoordinateBasis G C p hx.2
  let w : Fin 2 → TangentSpace (𝓡 2) p := fun i =>
    fixedSurfaceParamDerivative G a x (EuclideanSpace.basisFun (Fin 2) ℝ i)
  have hd : b.det w = fixedSurfaceBaseJacobian G C a x := by
    change ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map
      (surfaceBaseEquiv G C p hx.2).symm).det w = _
    rw [Module.Basis.det_map]
    change (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
      ((surfaceBaseEquiv G C p hx.2) ∘ w) = _
    apply congrArg (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
    funext i
    change surfaceBaseDerivative G C p
      (fixedSurfaceParamDerivative G a x (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      fderiv ℝ (fixedSurfaceBaseMap G C a) x (EuclideanSpace.basisFun (Fin 2) ℝ i)
    exact (congrArg (fun L : Model 2 →L[ℝ] Model 2 =>
      L (EuclideanSpace.basisFun (Fin 2) ℝ i))
      (fixedSurfaceBaseDerivative_eq G C a x hx)).symm
  have h := congrArg (fun A : (TangentSpace (𝓡 2) p) [⋀^Fin 2]→ₗ[ℝ] ℝ => A w)
    ((G.surfaceOrientation.topForm p).toAlternatingMap.eq_smul_basis_det b)
  simp only [AlternatingMap.smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.coe_toAlternatingMap] at h
  rw [hd] at h
  exact h

/-- A total scalar formula in a FIXED chart. Its proved geometric meaning
and its continuity are asserted only on fixedSurfaceDomain. -/
def fixedChartSurfaceCoefficient (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (a : Completion.Surface d)
    (x : Model 2) : ℝ := by
  letI := G.surfaceCharts
  exact orientationPullbackDensity G.surfaceOrientation (fixedSurfaceChart G a).symm x /
    fixedSurfaceBaseJacobian G C a x

theorem fixedChartSurfaceCoefficient_eq (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (a : Completion.Surface d)
    (x : Model 2) (hx : x ∈ fixedSurfaceDomain G C a) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    fixedChartSurfaceCoefficient G C a x =
      G.surfaceOrientation.topForm ((fixedSurfaceChart G a).symm x)
        (surfaceCoordinateBasis G C ((fixedSurfaceChart G a).symm x) hx.2) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  change orientationPullbackDensity G.surfaceOrientation (fixedSurfaceChart G a).symm x /
    fixedSurfaceBaseJacobian G C a x = _
  rw [orientationDensity_eq_surfaceBasis_mul_jacobian G C a x hx]
  exact mul_div_cancel_right₀ _ (fixedSurfaceBaseJacobian_ne_zero G C a x hx)

theorem fixedChartSurfaceCoefficient_continuousOn (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (a : Completion.Surface d) :
    ContinuousOn (fixedChartSurfaceCoefficient G C a) (fixedSurfaceDomain G C a) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hn := orientationPullbackDensity_continuousOn G.surfaceOrientation
    (fixedSurfaceChart G a).symm (fixedSurfaceDomain G C a)
    (fixedSurfaceDomain_isOpen G C a)
    (fun x hx => fixedSurfaceInverse_smoothAt G a x hx.1)
  exact hn.div (fixedSurfaceBaseJacobian_continuousOn G C a)
    (fun x hx => fixedSurfaceBaseJacobian_ne_zero G C a x hx)

theorem fixedChartSurfaceCoefficient_ne_zero (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (a : Completion.Surface d)
    (x : Model 2) (hx : x ∈ fixedSurfaceDomain G C a) :
    fixedChartSurfaceCoefficient G C a x ≠ 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  rw [fixedChartSurfaceCoefficient_eq G C a x hx]
  exact surfaceCoordinateBasis_topForm_ne_zero G C ((fixedSurfaceChart G a).symm x) hx.2

/-- For the fixed C, this scalar is independent of the auxiliary surface
chart used to prove continuity: it is the original surface top form on the
actual C-coordinate basis. The domain proof merely records genuine target
membership; no sign choice enters this definition. -/
def surfaceBasisCoefficient (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G)
    (p : {q : Completion.Surface d // Completion.surfaceMap d q ∈ C.chart.target}) : ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact G.surfaceOrientation.topForm p.1 (surfaceCoordinateBasis G C p.1 p.2)

/-- Continuity on the actual open surface domain follows locally from ONE
fixed chart's scalar formula. No continuity of moving-coordinate matrices
is used in passing back to this intrinsic scalar function. -/
theorem surfaceBasisCoefficient_continuous (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) :
    Continuous (surfaceBasisCoefficient G C) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  apply continuous_iff_continuousAt.mpr
  intro p
  let e := fixedSurfaceChart G p.1
  have hsource : p.1 ∈ e.source := mem_extChartAt_source (I := 𝓡 2) p.1
  have htarget : e p.1 ∈ fixedSurfaceDomain G C p.1 := by
    refine ⟨e.map_source hsource, ?_⟩
    change Completion.surfaceMap d (e.symm (e p.1)) ∈ C.chart.target
    rw [e.left_inv hsource]
    exact p.2
  have he : ContinuousAt
      (fun q : {r : Completion.Surface d // Completion.surfaceMap d r ∈ C.chart.target} =>
        e q.1) p :=
    (continuousAt_extChartAt (I := 𝓡 2) p.1).comp continuous_subtype_val.continuousAt
  have hc : ContinuousAt
      (fun q : {r : Completion.Surface d // Completion.surfaceMap d r ∈ C.chart.target} =>
        fixedChartSurfaceCoefficient G C p.1 (e q.1)) p :=
    ContinuousAt.comp
      (f := fun q : {r : Completion.Surface d // Completion.surfaceMap d r ∈ C.chart.target} =>
        e q.1) (x := p)
      ((fixedChartSurfaceCoefficient_continuousOn G C p.1).continuousAt
        ((fixedSurfaceDomain_isOpen G C p.1).mem_nhds htarget)) he
  have heq : surfaceBasisCoefficient G C =ᶠ[𝓝 p]
      (fun q => fixedChartSurfaceCoefficient G C p.1 (e q.1)) := by
    filter_upwards [he.eventually ((fixedSurfaceDomain_isOpen G C p.1).mem_nhds htarget),
      continuous_subtype_val.continuousAt.eventually
        (extChartAt_source_mem_nhds (I := 𝓡 2) p.1)] with q hq hqsource
    let q' : {r : Completion.Surface d // Completion.surfaceMap d r ∈ C.chart.target} :=
      ⟨e.symm (e q.1), hq.2⟩
    have hpoint : q' = q := Subtype.ext (e.left_inv hqsource)
    have h := fixedChartSurfaceCoefficient_eq G C p.1 (e q.1) hq
    change fixedChartSurfaceCoefficient G C p.1 (e q.1) = surfaceBasisCoefficient G C q' at h
    rw [hpoint] at h
    exact h.symm
  exact hc.congr_of_eventuallyEq heq

theorem surfaceBasisCoefficient_ne_zero (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G)
    (p : {q : Completion.Surface d // Completion.surfaceMap d q ∈ C.chart.target}) :
    surfaceBasisCoefficient G C p ≠ 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact surfaceCoordinateBasis_topForm_ne_zero G C p.1 p.2

end KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient

end -- close original EOF noncomputable section
end -- close isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient -/

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativeGivenGeometryPositiveCharts -/
section

/-!
Positive adapted charts on the SAME supplied geometry, using its original
ambient and surface orientations.  The actual induced normal two-form divided
by the actual surface top form has a continuous, nowhere-zero scalar ratio.
Its sign is made constant by an open restriction around the specified point;
the existing normal reflection is used exactly in the negative case.

The final existence theorem has no positivity, compatibility, chart-family,
metric or tubular-neighborhood premise.  It supplies actual positive adapted
charts and coverage.  It does not supply SO(2) transitions, a compatible normal
connection, a joint cone/product metric, Raw data, or the full 03.06 contract.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261025.NativeGivenGeometryAdaptedCharts
open KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative
open KnotHolonomy.ContractRevision20261025.NativeOrientationPullbackDensity
open KnotHolonomy.ContractRevision20261025.NativeAdaptedChartOrientationOperations
open KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient

namespace KnotHolonomy.ContractRevision20261025.NativeGivenGeometryPositiveCharts

variable {K : Representative} {d : ImmersedDisk K}

/-- The original ambient density in the actual adapted chart, evaluated at
the inverse image of the same actual surface point. -/
def ambientBasisCoefficient (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G)
    (p : {q : Completion.Surface d // Completion.surfaceMap d q ∈ C.chart.target}) : ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact orientationPullbackDensity G.ambientOrientation C.chart
    (C.chart.symm (Completion.surfaceMap d p.1))

/-- The literal ordered four columns agree with the surface-first,
normal-second convention of the original contract. -/
theorem ambientBasisCoefficient_eq (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G)
    (p : {q : Completion.Surface d // Completion.surfaceMap d q ∈ C.chart.target}) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ambientBasisCoefficient G C p =
      normalOrientationForm G C p.1 (surfaceCoordinateBasis G C p.1 p.2) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  rw [normalOrientationForm_apply, ← chartAmbientBasis_frame]
  change G.ambientOrientation.topForm
    (C.chart (C.chart.symm (Completion.surfaceMap d p.1)))
      (fun i => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart
        (C.chart.symm (Completion.surfaceMap d p.1))
        (EuclideanSpace.basisFun (Fin 4) ℝ i)) = _
  rw [C.chart.right_inv p.2]
  rfl

theorem ambientBasisCoefficient_continuous (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) :
    Continuous (ambientBasisCoefficient G C) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hcoords : Continuous (fun p :
      {q : Completion.Surface d // Completion.surfaceMap d q ∈ C.chart.target} =>
      C.chart.symm (Completion.surfaceMap d p.1)) :=
    continuousOn_iff_continuous_restrict.mp (surfaceCoordinates_smoothOn G C).continuousOn
  have hdensity := orientationPullbackDensity_continuousOn G.ambientOrientation
    C.chart C.chart.source C.chart.open_source
    (fun z hz => C.smooth.contMDiffAt (C.chart.open_source.mem_nhds hz))
  exact hdensity.comp_continuous hcoords (fun p => C.chart.map_target p.2)

theorem ambientBasisCoefficient_ne_zero (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G)
    (p : {q : Completion.Surface d // Completion.surfaceMap d q ∈ C.chart.target}) :
    ambientBasisCoefficient G C p ≠ 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  rw [ambientBasisCoefficient_eq, normalOrientationForm_apply]
  exact chartAmbientFrame_topForm_ne_zero G C p.1 p.2

/-- A signed ratio on the actual open surface domain.  Neither absolute
values nor a desired orientation sign enter its definition. -/
def relativeNormalCoefficient (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G)
    (p : {q : Completion.Surface d // Completion.surfaceMap d q ∈ C.chart.target}) : ℝ :=
  ambientBasisCoefficient G C p / surfaceBasisCoefficient G C p

theorem relativeNormalCoefficient_continuous (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) :
    Continuous (relativeNormalCoefficient G C) :=
  (ambientBasisCoefficient_continuous G C).div
    (surfaceBasisCoefficient_continuous G C) (surfaceBasisCoefficient_ne_zero G C)

theorem relativeNormalCoefficient_ne_zero (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G)
    (p : {q : Completion.Surface d // Completion.surfaceMap d q ∈ C.chart.target}) :
    relativeNormalCoefficient G C p ≠ 0 :=
  div_ne_zero (ambientBasisCoefficient_ne_zero G C p) (surfaceBasisCoefficient_ne_zero G C p)

/-- The scalar controls the original condition on EVERY oriented pair,
not just on the one basis used to compute it. -/
theorem normalOrientationForm_eq_ratio (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G)
    (p : {q : Completion.Surface d // Completion.surfaceMap d q ∈ C.chart.target}) :
    letI := G.surfaceCharts
    ∀ v : Fin 2 → TangentSpace (𝓡 2) p.1,
      normalOrientationForm G C p.1 v =
        relativeNormalCoefficient G C p * G.surfaceOrientation.topForm p.1 v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro v
  have h := twoForm_ratio_formula (normalOrientationForm G C p.1)
    (G.surfaceOrientation.topForm p.1) (surfaceCoordinateBasis G C p.1 p.2)
    (surfaceCoordinateBasis_topForm_ne_zero G C p.1 p.2) v
  rw [← ambientBasisCoefficient_eq G C p] at h
  exact h

/-- Around each actual covered point there is a restriction of C or of its
literal normal reflection satisfying the original positive-chart condition.
The sign and the open neighborhood are constructed from the actual ratio. -/
theorem exists_positive_restriction (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    ∃ D : ASDGeometry.AdaptedNormalChart G,
      Completion.surfaceMap d p ∈ D.chart.target ∧ PositiveNormalChartCondition G D := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let U := {q : Completion.Surface d // Completion.surfaceMap d q ∈ C.chart.target}
  let pU : U := ⟨p,hp⟩
  have mk (W : Set U) (hW : IsOpen W) (hpW : pU ∈ W)
      (D : ASDGeometry.AdaptedNormalChart G) (hD : D.chart.target = C.chart.target)
      (hpositive : ∀ q : U, q ∈ W → ∀ v : Fin 2 → TangentSpace (𝓡 2) q.1,
        0 < G.surfaceOrientation.topForm q.1 v → 0 < normalOrientationForm G D q.1 v) :
      ∃ E : ASDGeometry.AdaptedNormalChart G,
        Completion.surfaceMap d p ∈ E.chart.target ∧ PositiveNormalChartCondition G E := by
    let V : Set (Completion.Surface d) := Subtype.val '' W
    have hV : IsOpen V :=
      (surfaceCoordinates_domain_isOpen G C).isOpenMap_subtype_val W hW
    obtain ⟨A,hA,hpre⟩ := G.surfaceEmbedding.isEmbedding.isInducing.isOpen_iff.mp hV
    have hpV : p ∈ V := ⟨pU,hpW,rfl⟩
    have hpA : Completion.surfaceMap d p ∈ A := by
      change p ∈ (Completion.surfaceMap d) ⁻¹' A
      rw [hpre]
      exact hpV
    let Z : Set (Model 4) := D.chart.source ∩ D.chart ⁻¹' A
    have hZ : IsOpen Z := D.chart.isOpen_inter_preimage hA
    let E := restrictNormalChart G D Z hZ
    have hpD : Completion.surfaceMap d p ∈ D.chart.target := hD.symm ▸ hp
    refine ⟨E, restrictNormalChart_cover G D Z hZ p hpD ?_, ?_⟩
    · refine ⟨D.chart.map_target hpD, ?_⟩
      change D.chart (D.chart.symm (Completion.surfaceMap d p)) ∈ A
      rw [D.chart.right_inv hpD]
      exact hpA
    · apply (positiveNormalChartCondition_iff G E).mpr
      intro q hq v hv
      change Completion.surfaceMap d q ∈ D.chart.target ∩ D.chart.symm ⁻¹' Z at hq
      have hqA : Completion.surfaceMap d q ∈ A := by
        have h := hq.2.2
        change D.chart (D.chart.symm (Completion.surfaceMap d q)) ∈ A at h
        rw [D.chart.right_inv hq.1] at h
        exact h
      have hqV : q ∈ V := by
        rw [← hpre]
        exact hqA
      rcases hqV with ⟨qU,hqW,hqeq⟩
      change qU.1 = q at hqeq
      subst q
      change 0 < normalOrientationForm G (restrictNormalChart G D Z hZ) qU.1 v
      rw [normalOrientationForm_restricted]
      exact hpositive qU hqW v hv
  by_cases hpos : 0 < relativeNormalCoefficient G C pU
  · let W : Set U := (relativeNormalCoefficient G C) ⁻¹' Ioi 0
    have hW : IsOpen W := isOpen_Ioi.preimage (relativeNormalCoefficient_continuous G C)
    apply mk W hW hpos C rfl
    intro q hq v hv
    rw [normalOrientationForm_eq_ratio G C q v]
    exact mul_pos hq hv
  · have hneg : relativeNormalCoefficient G C pU < 0 :=
      lt_of_le_of_ne (le_of_not_gt hpos) (relativeNormalCoefficient_ne_zero G C pU)
    let W : Set U := (relativeNormalCoefficient G C) ⁻¹' Iio 0
    have hW : IsOpen W := isOpen_Iio.preimage (relativeNormalCoefficient_continuous G C)
    apply mk W hW hneg (reflectedNormalChart G C) (reflectedNormalChart_target G C)
    intro q hq v hv
    rw [normalOrientationForm_reflected G C q.1 q.2]
    change 0 < -(normalOrientationForm G C q.1 v)
    rw [normalOrientationForm_eq_ratio G C q v]
    exact neg_pos.mpr (mul_neg_of_neg_of_pos hq hv)

/-- Genuine positive-chart existence for the original geometry, with no
additional geometric assumption or substitute completion. -/
theorem exists_given_positive_normal_chart (G : Completion.Geometry d)
    (p : Completion.Surface d) :
    ∃ C : ASDGeometry.AdaptedNormalChart G,
      Completion.surfaceMap d p ∈ C.chart.target ∧ PositiveNormalChartCondition G C := by
  obtain ⟨C,hp⟩ := exists_adapted_normal_chart G p
  exact exists_positive_restriction G C p hp

def givenPositiveNormalCharts (G : Completion.Geometry d) :
    Completion.Surface d → ASDGeometry.AdaptedNormalChart G :=
  fun p => Classical.choose (exists_given_positive_normal_chart G p)

theorem givenPositiveNormalCharts_cover (G : Completion.Geometry d)
    (p : Completion.Surface d) :
    Completion.surfaceMap d p ∈ (givenPositiveNormalCharts G p).chart.target :=
  (Classical.choose_spec (exists_given_positive_normal_chart G p)).1

theorem givenPositiveNormalCharts_positive (G : Completion.Geometry d)
    (p : Completion.Surface d) :
    PositiveNormalChartCondition G (givenPositiveNormalCharts G p) :=
  (Classical.choose_spec (exists_given_positive_normal_chart G p)).2

end KnotHolonomy.ContractRevision20261025.NativeGivenGeometryPositiveCharts

end -- close original EOF noncomputable section
end -- close isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativeGivenGeometryPositiveCharts -/

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates -/
section

/-!
Actual chart coordinates on the actual normal quotient of the same G.

The original chart differential sends the two original normal coordinate
vectors to the original chartNormalFrame.  Passing those vectors to the
quotient by the range of the actual surface differential gives a linear
equivalence.  Its inverse is the normal component of the genuine inverse
chart differential, descended to the quotient because it annihilates the
actual surface differential.

The change of these actual quotient coordinates is then identified with the
original derivative-defined normalTransition.  Consequently the positive
quotient metric has the corresponding original transition covariance.  The
local form is not asserted to be the standard Euclidean form.  No O(2), SO(2),
smooth coefficient, positive chart, connection or tubular condition is an
input or a conclusion here.  Those construction obligations remain open.

The physical geometry bundle supplies the unchanged quotient002 and actual
surface/frame004 bodies.  This fresh consumer has not been compiled or
qualified.  It does not create separate owners for those supplied bodies.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025.NativeGivenGeometryAdaptedCharts
open KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric
open KnotHolonomy.ContractRevision20261025.NativeNormalDiskThom
open KnotHolonomy.ContractRevision20261025.NativeAdaptedChartNormalInverse

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.normalProjection_eq_coordinateSplit_snd,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartNormalLinearMap,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartNormalLinearMap_basis,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartNormalQuotientMap,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartNormalQuotientMap_apply,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartNormalQuotientMap_injective,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartNormalQuotientMap_bijective,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartNormalQuotientEquiv,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartNormalQuotientBasis,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartNormalQuotientBasis_eq_original,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartNormalCoordinate,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartNormalCoordinate_surface_zero,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.quotientNormalCoordinates,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.quotientNormalCoordinates_mkQ,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.quotientNormalCoordinates_map,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.quotientNormalCoordinates_eq_equiv_symm,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartNormalQuotientEquiv_symm_mkQ,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartNormalQuotientMetric,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartNormalQuotientMetric_symmetric,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartNormalQuotientMetric_positive,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartNormalQuotientChange,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartNormalQuotientMetric_change,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.surfaceCoordinates_axis_base,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartDifferentialEquiv_transition,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartNormalQuotientChange_eq_original,
    `KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates.chartNormalQuotientMetric_original_transition
  ] do
    if env.contains name then
      throwError "Actual normal quotient-coordinate declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates

variable {K : Representative} {d : ImmersedDisk K}

/-- The original normal projection is the second component of the literal
ordered coordinate split already used by the actual surface derivative. -/
theorem normalProjection_eq_coordinateSplit_snd (z : Model 4) :
    normalProjection z = (coordinateSplit z).2 :=
  NativeCanonicalEndChart.original_normalProjection_eq z

/-- The actual chart normal derivative, using the same original inclusion. -/
def chartNormalLinearMap (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    Model 2 →ₗ[ℝ] TangentSpace (𝓡 4) (Completion.surfaceMap d p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (chartDifferentialEquiv G C p hp).toLinearMap.comp normalInclusion.toLinearMap

theorem chartNormalLinearMap_basis (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) (i : Fin 2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    chartNormalLinearMap G C p hp (EuclideanSpace.basisFun (Fin 2) ℝ i) =
      chartNormalFrame G C p i := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hi : normalInclusion (EuclideanSpace.basisFun (Fin 2) ℝ i) =
      EuclideanSpace.basisFun (Fin 4) ℝ ⟨i.val + 2, by omega⟩ := by
    fin_cases i <;> simp [normalInclusion_formula, EuclideanSpace.basisFun_apply]
  change chartDifferentialEquiv G C p hp
    (normalInclusion (EuclideanSpace.basisFun (Fin 2) ℝ i)) = _
  rw [hi]
  exact chartAmbientBasis_normal G C p hp i

/-- The chart normal vectors are passed to the SAME actual tangent quotient. -/
def chartNormalQuotientMap (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    Model 2 →ₗ[ℝ] ActualNormalQuotient G p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (actualSurfaceTangentRange G p).mkQ.comp (chartNormalLinearMap G C p hp)

theorem chartNormalQuotientMap_apply (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) (v : Model 2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    chartNormalQuotientMap G C p hp v =
      (actualSurfaceTangentRange G p).mkQ
        (chartDifferentialEquiv G C p hp (normalInclusion v)) := rfl

/-- A normal vector with zero actual quotient class would be an actual
surface derivative vector.  Applying the genuine inverse chart derivative
would give a vector with both zero and the given normal component. -/
theorem chartNormalQuotientMap_injective (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    Function.Injective (chartNormalQuotientMap G C p hp) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  have hzero : (actualSurfaceTangentRange G p).mkQ
      (chartDifferentialEquiv G C p hp (normalInclusion v)) = 0 := hv
  have hmem : chartDifferentialEquiv G C p hp (normalInclusion v) ∈
      actualSurfaceTangentRange G p :=
    (Submodule.Quotient.mk_eq_zero (actualSurfaceTangentRange G p)).mp hzero
  rcases hmem with ⟨w, hw⟩
  have he : surfaceCoordinateDerivative G C p w = normalInclusion v :=
    (chartDifferentialEquiv G C p hp).injective
      ((chartDifferentialEquiv_surface G C p hp w).trans hw)
  have hn := surfaceCoordinateDerivative_normal_zero G C p hp w
  rw [he, ← normalProjection_eq_coordinateSplit_snd,
    original_normalProjection_normalInclusion] at hn
  exact hn

theorem chartNormalQuotientMap_bijective (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    Function.Bijective (chartNormalQuotientMap G C p hp) := by
  letI := G.ambientCharts
  have hi := chartNormalQuotientMap_injective G C p hp
  have hdim : Module.finrank ℝ (Model 2) =
      Module.finrank ℝ (ActualNormalQuotient G p) := by
    rw [actualNormalQuotient_finrank]
    exact finrank_euclideanSpace_fin
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := chartNormalQuotientMap G C p hp)).mp hi⟩

/-- The actual normal quotient is coordinatized by the original chart frame. -/
def chartNormalQuotientEquiv (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    Model 2 ≃ₗ[ℝ] ActualNormalQuotient G p :=
  LinearEquiv.ofBijective (chartNormalQuotientMap G C p hp)
    (chartNormalQuotientMap_bijective G C p hp)

def chartNormalQuotientBasis (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    Module.Basis (Fin 2) ℝ (ActualNormalQuotient G p) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map (chartNormalQuotientEquiv G C p hp)

theorem chartNormalQuotientBasis_eq_original (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) (i : Fin 2) :
    letI := G.ambientCharts
    chartNormalQuotientBasis G C p hp i =
      (actualSurfaceTangentRange G p).mkQ (chartNormalFrame G C p i) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact congrArg (actualSurfaceTangentRange G p).mkQ
    (chartNormalLinearMap_basis G C p hp i)

/-- The actual inverse chart's normal component on the original ambient
tangent space, not a separately chosen quotient coordinate function. -/
def chartNormalCoordinate (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    TangentSpace (𝓡 4) (Completion.surfaceMap d p) →ₗ[ℝ] Model 2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact normalProjection.toLinearMap.comp (chartDifferentialEquiv G C p hp).symm.toLinearMap

theorem chartNormalCoordinate_surface_zero (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ v : TangentSpace (𝓡 2) p,
      chartNormalCoordinate G C p hp
        (mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p v) = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro v
  rw [← chartDifferentialEquiv_surface G C p hp v]
  change normalProjection ((chartDifferentialEquiv G C p hp).symm
    (chartDifferentialEquiv G C p hp (surfaceCoordinateDerivative G C p v))) = 0
  rw [ContinuousLinearEquiv.symm_apply_apply,
    normalProjection_eq_coordinateSplit_snd]
  exact surfaceCoordinateDerivative_normal_zero G C p hp v

/-- Descent is proved from the genuine surface differential, with no
compatibility or desired transition law supplied as a premise. -/
def quotientNormalCoordinates (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    ActualNormalQuotient G p →ₗ[ℝ] Model 2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact (actualSurfaceTangentRange G p).liftQ (chartNormalCoordinate G C p hp) (by
    intro v hv
    rcases hv with ⟨w, rfl⟩
    exact chartNormalCoordinate_surface_zero G C p hp w)

theorem quotientNormalCoordinates_mkQ (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ v : TangentSpace (𝓡 4) (Completion.surfaceMap d p),
      quotientNormalCoordinates G C p hp ((actualSurfaceTangentRange G p).mkQ v) =
        normalProjection ((chartDifferentialEquiv G C p hp).symm v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro v
  rfl

theorem quotientNormalCoordinates_map (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) (v : Model 2) :
    quotientNormalCoordinates G C p hp (chartNormalQuotientMap G C p hp v) = v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  change normalProjection ((chartDifferentialEquiv G C p hp).symm
    (chartDifferentialEquiv G C p hp (normalInclusion v))) = v
  rw [ContinuousLinearEquiv.symm_apply_apply, original_normalProjection_normalInclusion]

theorem quotientNormalCoordinates_eq_equiv_symm (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) (q : ActualNormalQuotient G p) :
    quotientNormalCoordinates G C p hp q = (chartNormalQuotientEquiv G C p hp).symm q := by
  have h := quotientNormalCoordinates_map G C p hp
    ((chartNormalQuotientEquiv G C p hp).symm q)
  change quotientNormalCoordinates G C p hp
    ((chartNormalQuotientEquiv G C p hp) ((chartNormalQuotientEquiv G C p hp).symm q)) =
      (chartNormalQuotientEquiv G C p hp).symm q at h
  rwa [LinearEquiv.apply_symm_apply] at h

theorem chartNormalQuotientEquiv_symm_mkQ (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ v : TangentSpace (𝓡 4) (Completion.surfaceMap d p),
      (chartNormalQuotientEquiv G C p hp).symm ((actualSurfaceTangentRange G p).mkQ v) =
        normalProjection ((chartDifferentialEquiv G C p hp).symm v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro v
  rw [← quotientNormalCoordinates_eq_equiv_symm, quotientNormalCoordinates_mkQ]

/-- The given quotient metric in these actual chart normal coordinates. -/
def chartNormalQuotientMetric (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    LinearMap.BilinForm ℝ (Model 2) :=
  (actualNormalQuotientMetric G p).compl₁₂
    (chartNormalQuotientEquiv G C p hp).toLinearMap
    (chartNormalQuotientEquiv G C p hp).toLinearMap

theorem chartNormalQuotientMetric_symmetric (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) (u v : Model 2) :
    chartNormalQuotientMetric G C p hp u v = chartNormalQuotientMetric G C p hp v u :=
  actualNormalQuotientMetric_symmetric G p _ _

theorem chartNormalQuotientMetric_positive (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) (v : Model 2) (hv : v ≠ 0) :
    0 < chartNormalQuotientMetric G C p hp v v := by
  change 0 < actualNormalQuotientMetric G p
    ((chartNormalQuotientEquiv G C p hp) v) ((chartNormalQuotientEquiv G C p hp) v)
  apply actualNormalQuotientMetric_positive G p
  intro h
  apply hv
  apply (chartNormalQuotientEquiv G C p hp).injective
  exact h.trans (map_zero (chartNormalQuotientEquiv G C p hp)).symm

/-- This coordinate change is defined by the two actual quotient frames. Its
identification with original normalTransition is proved below. -/
def chartNormalQuotientChange (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (p : Completion.Surface d)
    (hpC : Completion.surfaceMap d p ∈ C.chart.target)
    (hpD : Completion.surfaceMap d p ∈ D.chart.target) : Model 2 ≃ₗ[ℝ] Model 2 :=
  (chartNormalQuotientEquiv G C p hpC).trans (chartNormalQuotientEquiv G D p hpD).symm

theorem chartNormalQuotientMetric_change (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (p : Completion.Surface d)
    (hpC : Completion.surfaceMap d p ∈ C.chart.target)
    (hpD : Completion.surfaceMap d p ∈ D.chart.target) (u v : Model 2) :
    chartNormalQuotientMetric G D p hpD (chartNormalQuotientChange G C D p hpC hpD u)
      (chartNormalQuotientChange G C D p hpC hpD v) =
        chartNormalQuotientMetric G C p hpC u v := by
  change actualNormalQuotientMetric G p
    ((chartNormalQuotientEquiv G D p hpD)
      ((chartNormalQuotientEquiv G D p hpD).symm ((chartNormalQuotientEquiv G C p hpC) u)))
    ((chartNormalQuotientEquiv G D p hpD)
      ((chartNormalQuotientEquiv G D p hpD).symm ((chartNormalQuotientEquiv G C p hpC) v))) = _
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rfl

theorem surfaceCoordinates_axis_base (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    axisCoordinates (baseCoordinates (surfaceCoordinates G C p)) =
      surfaceCoordinates G C p := by
  have hz := (coordinateSplit_normal_zero_iff _).mp
    (surfaceCoordinates_normal_zero G C p hp)
  exact NativeNormalMeridianPaths.axis_base _ hz.1 hz.2

/-- The transition derivative is composed with the same forward chart
derivative on the genuine overlap.  The proof uses its actual inverse germ. -/
theorem chartDifferentialEquiv_transition (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (p : Completion.Surface d)
    (hpC : Completion.surfaceMap d p ∈ C.chart.target)
    (hpD : Completion.surfaceMap d p ∈ D.chart.target) (u : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    chartDifferentialEquiv G D p hpD
      (fderiv ℝ (fun z => D.chart.symm (C.chart z)) (surfaceCoordinates G C p) u) =
        chartDifferentialEquiv G C p hpC u := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let z := surfaceCoordinates G C p
  let F : Model 4 → Model 4 := fun y => D.chart.symm (C.chart y)
  have hz : z ∈ C.chart.source := C.chart.map_target hpC
  have hy : C.chart z ∈ D.chart.target := by
    change C.chart (C.chart.symm (Completion.surfaceMap d p)) ∈ D.chart.target
    rwa [C.chart.right_inv hpC]
  have hF := NativeNormalCurvatureTensor.chartTransition_smoothAt G C D z hz hy
  have hFz : F z = surfaceCoordinates G D p := by
    change D.chart.symm (C.chart (C.chart.symm (Completion.surfaceMap d p))) =
      D.chart.symm (Completion.surfaceMap d p)
    rw [C.chart.right_inv hpC]
  have hD : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) D.chart (F z) := by
    rw [hFz]
    exact (D.smooth.contMDiffAt
      (D.chart.open_source.mem_nhds (D.chart.map_target hpD))).mdifferentiableAt (by simp)
  have he : (D.chart ∘ F) =ᶠ[𝓝 z] C.chart := by
    filter_upwards [(C.chart.trans D.chart.symm).open_source.mem_nhds ⟨hz, hy⟩] with y hxy
    exact D.chart.right_inv hxy.2
  have hFm : ContMDiffAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) ∞ F z :=
    contMDiffAt_iff_contDiffAt.mpr hF
  have h := mfderiv_comp_apply z hD (hFm.mdifferentiableAt (by simp))
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)
  rw [he.mfderiv_eq, mfderiv_eq_fderiv] at h
  have hnorm := h.symm
  change mfderiv 𝓘(ℝ, Model 4) (𝓡 4) D.chart (F z)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (F z)).symm (fderiv ℝ F z u)) =
      mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u) at hnorm
  rw [hFz] at hnorm
  exact hnorm

/-- The original derivative-defined normalTransition is exactly the change
of the original chart-normal classes in the actual tangent quotient. -/
theorem chartNormalQuotientChange_eq_original (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (p : Completion.Surface d)
    (hpC : Completion.surfaceMap d p ∈ C.chart.target)
    (hpD : Completion.surfaceMap d p ∈ D.chart.target) (v : Model 2) :
    chartNormalQuotientChange G C D p hpC hpD v =
      normalTransition G C D (baseCoordinates (surfaceCoordinates G C p)) v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  change (chartNormalQuotientEquiv G D p hpD).symm
    ((actualSurfaceTangentRange G p).mkQ
      (chartDifferentialEquiv G C p hpC (normalInclusion v))) = _
  rw [chartNormalQuotientEquiv_symm_mkQ]
  have h := chartDifferentialEquiv_transition G C D p hpC hpD (normalInclusion v)
  have hi := congrArg (chartDifferentialEquiv G D p hpD).symm h
  rw [ContinuousLinearEquiv.symm_apply_apply] at hi
  rw [← hi]
  change normalProjection
    (fderiv ℝ (fun z => D.chart.symm (C.chart z)) (surfaceCoordinates G C p)
      (normalInclusion v)) =
    normalProjection
      (fderiv ℝ (fun z => D.chart.symm (C.chart z))
        (axisCoordinates (baseCoordinates (surfaceCoordinates G C p))) (normalInclusion v))
  rw [surfaceCoordinates_axis_base G C p hpC]

/-- Covariance of the actual positive normal metric under the ORIGINAL
normal transition.  Euclidean orthogonality is not assumed or asserted. -/
theorem chartNormalQuotientMetric_original_transition (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (p : Completion.Surface d)
    (hpC : Completion.surfaceMap d p ∈ C.chart.target)
    (hpD : Completion.surfaceMap d p ∈ D.chart.target) (u v : Model 2) :
    chartNormalQuotientMetric G D p hpD
      (normalTransition G C D (baseCoordinates (surfaceCoordinates G C p)) u)
      (normalTransition G C D (baseCoordinates (surfaceCoordinates G C p)) v) =
        chartNormalQuotientMetric G C p hpC u v := by
  rw [← chartNormalQuotientChange_eq_original G C D p hpC hpD u,
    ← chartNormalQuotientChange_eq_original G C D p hpC hpD v]
  exact chartNormalQuotientMetric_change G C D p hpC hpD u v

end KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates

end -- close original EOF noncomputable section
end -- close isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates -/
