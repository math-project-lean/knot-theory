import KnotHolonomy.ContractRevision20261029.ActualContinuousConnection
import KnotHolonomy.ContractRevision20261029.NativeFixedChartRelativeThreeForm
import KnotHolonomy.ContractRevision20261021.ActualContinuousCurvature

/-!
The actual relative three-form has a measurable, globally L¹ intrinsic
norm in the ORIGINAL metric and ORIGINAL physical volume. Its norm is
bounded by 96 times the previously proved integrable actual envelope.
Measurability is derived using genuine continuous representatives of the
SAME connection and curvature classes, in fixed ordinary bundle charts.
No measurable preferred-frame selector, new trace or energy premise is
introduced. Exterior differentiation and global Stokes remain separate.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualWeakTransgressionMetricL1
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeReferenceCurvatureSmoothness
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261021.ActualContinuousCurvature
open KnotHolonomy.ContractRevision20261029.ActualWeakTransgressionL1
open KnotHolonomy.ContractRevision20261029.ActualWeakTransgressionThreeForm
open KnotHolonomy.ContractRevision20261029.ActualWeakTransgressionPathNormalization
open KnotHolonomy.ContractRevision20261029.NativeRelativeTransgressionContinuity
open KnotHolonomy.ContractRevision20261029.ActualContinuousConnection
open KnotHolonomy.ContractRevision20261029.NativeRealTensorMetricNorm
open KnotHolonomy.ContractRevision20261029.NativeFixedChartRelativeThreeForm

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

def actualWeakTransgressionMetricNorm
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    ASDGeometry.Complement S.completion → ℝ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  exact realTensorMetricNorm S.metricData.metric (fun q =>
    (relativeTransgressionThreeForm S.bundle
      (canonicalBackground S hS u.val) (canonicalDerivative S hS u.val)
      (referenceCurvature S u) q).toContinuousMultilinearMap)

def actualRegularTransgressionMetricNorm
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    ASDGeometry.Complement S.completion → ℝ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  exact realTensorMetricNorm S.metricData.metric (fun q =>
    (physicalCurvatureRelativeThreeForm S.bundle (actualRegularConnection S hS u.val)
      (actualRegularCurvature S hS u) (referenceCurvature S u) q).toContinuousMultilinearMap)

theorem actualRegularTransgressionMetricNorm_continuous
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    Continuous (actualRegularTransgressionMetricNorm S hS u) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  apply physicalRelativeThreeForm_metricNorm_continuous S.bundle S.adjoint S.metricData.metric
    (actualRegularConnection S hS u.val) (actualRegularCurvature S hS u) (referenceCurvature S u)
  intro b
  apply fixedChartRelativeThreeForm_continuousOn
  · exact actualRegularConnection_model_continuousOn S hS u.val b
  · exact actualRegularCurvature_model_continuousOn S hS u b
  · exact nativeFixedChartModelTensor_continuousOn_of_smooth S.bundle S.adjoint _
      (originalReferenceCurvature_smoothTensor S.bundle S.adjoint S.reference S.nativeAdjoint
        (referenceCurvature S u) (referenceCurvature_represents S u)) b

theorem actualWeakTransgressionMetricNorm_ae
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    actualWeakTransgressionMetricNorm S hS u =ᵐ[S.measure]
      actualRegularTransgressionMetricNorm S hS u := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  filter_upwards [actualRegularConnection_ae S hS u.val,
    actualRegularCurvature_ae S hS u] with q ha hF
  letI : NormedAddCommGroup (TangentSpace (𝓡 4) q) :=
    inferInstanceAs (NormedAddCommGroup (Model 4))
  letI : NormedSpace ℝ (TangentSpace (𝓡 4) q) :=
    inferInstanceAs (NormedSpace ℝ (Model 4))
  have hform : relativeTransgressionThreeForm S.bundle
      (canonicalBackground S hS u.val) (canonicalDerivative S hS u.val)
      (referenceCurvature S u) q =
    physicalCurvatureRelativeThreeForm S.bundle (actualRegularConnection S hS u.val)
      (actualRegularCurvature S hS u) (referenceCurvature S u) q := by
    rw [relativeTransgressionThreeForm_eq_actualCurvature]
    change curvatureRelativeThreeForm (S.bundle.Fiber q) (canonicalBackground S hS u.val q)
        (actualCurvature S hS u q) (referenceCurvature S u q) =
      curvatureRelativeThreeForm (S.bundle.Fiber q) (actualRegularConnection S hS u.val q)
        (actualRegularCurvature S hS u q) (referenceCurvature S u q)
    rw [ha, hF]
  simp only [actualWeakTransgressionMetricNorm, actualRegularTransgressionMetricNorm,
    realTensorMetricNorm, realTensorMetricNormSq, hform]

theorem actualWeakTransgressionMetricNorm_aestronglyMeasurable
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    AEStronglyMeasurable (actualWeakTransgressionMetricNorm S hS u) S.measure :=
  (actualRegularTransgressionMetricNorm_continuous S hS u).aestronglyMeasurable.congr
    (actualWeakTransgressionMetricNorm_ae S hS u).symm

theorem actualWeakTransgressionMetricNorm_nonneg
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (q : ASDGeometry.Complement S.completion) :
    0 ≤ actualWeakTransgressionMetricNorm S hS u q := Real.sqrt_nonneg _

theorem actualWeakTransgressionMetricNorm_bound
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (q : ASDGeometry.Complement S.completion) :
    actualWeakTransgressionMetricNorm S hS u q ≤
      96 * actualWeakTransgressionMajorant S hS u q := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have h := realTensorMetricNorm_le_of_coeff_bound S.metricData.metric
    (fun q => (relativeTransgressionThreeForm S.bundle
      (canonicalBackground S hS u.val) (canonicalDerivative S hS u.val)
      (referenceCurvature S u) q).toContinuousMultilinearMap) q
    (12 * actualWeakTransgressionMajorant S hS u q)
    (mul_nonneg (by norm_num) (actualWeakTransgressionMajorant_nonneg S hS u q))
    (fun index => by
      have hv : (fun j => CovariantSobolev.metricFrame S.metricData.metric q (index j)) =
          ![CovariantSobolev.metricFrame S.metricData.metric q (index 0),
            CovariantSobolev.metricFrame S.metricData.metric q (index 1),
            CovariantSobolev.metricFrame S.metricData.metric q (index 2)] := by
        funext j
        fin_cases j <;> rfl
      rw [hv]
      exact actualWeakTransgressionThreeForm_bound S hS u q (index 0) (index 1) (index 2))
  norm_num [Fintype.card_fun] at h
  exact h.trans_eq (by ring)

/-- Global L¹ of the ACTUAL primitive norm, as opposed to only an envelope. -/
theorem actualWeakTransgressionMetricNorm_integrable
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    Integrable (actualWeakTransgressionMetricNorm S hS u) S.measure := by
  apply ((actualWeakTransgressionMajorant_integrable S hS hAbelian u).const_mul 96).mono'
    (actualWeakTransgressionMetricNorm_aestronglyMeasurable S hS u)
  exact Eventually.of_forall (fun q => by
    rw [Real.norm_eq_abs, abs_of_nonneg (actualWeakTransgressionMetricNorm_nonneg S hS u q)]
    exact actualWeakTransgressionMetricNorm_bound S hS u q)

theorem actualWeakTransgressionMetricNorm_tail_tendsto_zero
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    Tendsto (fun n : ℕ => ∫ q in
      {q : ASDGeometry.Complement S.completion | (n : ℝ) < actualAttachedTime d q.val},
      actualWeakTransgressionMetricNorm S hS u q ∂S.measure) atTop (𝓝 0) := by
  let tails (n : ℕ) : Set (ASDGeometry.Complement S.completion) :=
    {q | (n : ℝ) < actualAttachedTime d q.val}
  have hm (n : ℕ) : MeasurableSet (tails n) := by
    have ht : Continuous (fun q : ASDGeometry.Complement S.completion => actualAttachedTime d q.val) :=
      (actualAttachedTime_continuous d).comp continuous_subtype_val
    exact ht.borel_measurable measurableSet_Ioi
  have ha : Antitone tails := by
    intro n m hnm q hq
    exact lt_of_le_of_lt (show (n : ℝ) ≤ (m : ℝ) by exact_mod_cast hnm) hq
  have hi : (⋂ n : ℕ, tails n) = ∅ := by
    ext q
    simp only [mem_iInter, tails, mem_setOf_eq, mem_empty_iff_false, iff_false]
    intro hq
    obtain ⟨n, hn⟩ := exists_nat_gt (actualAttachedTime d q.val)
    exact (not_lt_of_ge hn.le) (hq n)
  have h := tendsto_setIntegral_of_antitone hm ha
    (show ∃ n : ℕ, IntegrableOn (actualWeakTransgressionMetricNorm S hS u) (tails n)
      S.measure from ⟨0, (actualWeakTransgressionMetricNorm_integrable S hS hAbelian u).integrableOn⟩)
  simpa only [hi, setIntegral_empty] using h

#print axioms actualWeakTransgressionMetricNorm_aestronglyMeasurable
#print axioms actualWeakTransgressionMetricNorm_integrable
#print axioms actualWeakTransgressionMetricNorm_tail_tendsto_zero
end KnotHolonomy.ContractRevision20261029.ActualWeakTransgressionMetricL1
end
