import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherClosedFibers
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002HigherSigmaFinite
import KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

run_cmd do
  let out ← liftM IO.getStdout
  liftM <| out.putStrLn "PRO002_V003_HIGHER_NATIVE_TARGET_IMPORTS_LOADED"
  liftM out.flush

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Topology ContDiff Manifold BigOperators ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeTarget

open private nativeHodgeLinear from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} disk ν omega)

abbrev NativeTwoForm (q : ASDGeometry.Complement S.completion) :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q

abbrev NativeTwoValue :=
  CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 0

/-- The literal original metric-frame readout, restricted to alternating forms. -/
def nativeTwoRead (q : ASDGeometry.Complement S.completion) :
    NativeTwoForm S q →ₗ[ℝ] NativeTwoValue := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let R := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) (p := 2)
    ASDAdjoint.AdjointModel
    S.metricData.metric q ASDDomains.coefficientBasis
  exact
    { toFun := fun F => R F.toContinuousMultilinearMap
      map_add' := fun F G => R.map_add F.toContinuousMultilinearMap G.toContinuousMultilinearMap
      map_smul' := fun a F => R.map_smul a F.toContinuousMultilinearMap }

/-- Values of the same physical self-dual two-forms in the original zero-row
coordinates. This finite-dimensional subspace is defined pointwise, without
assuming that the preferred frame or its Hodge coefficients are measurable. -/
def nativeSelfDualValues (q : ASDGeometry.Complement S.completion) :
    Submodule ℝ NativeTwoValue := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact (LinearMap.ker (nativeHodgeLinear S.completion S.metricData.metric q
    (ASDAdjoint.Fiber S.bundle q) - LinearMap.id)).map (nativeTwoRead S q)

theorem nativeSelfDualValues_isClosed (q : ASDGeometry.Complement S.completion) :
    IsClosed (nativeSelfDualValues S q : Set NativeTwoValue) :=
  (nativeSelfDualValues S q).closed_of_finiteDimensional

/-- The original low target has almost-everywhere self-dual physical zero rows.
The closure argument uses subsequences of the original L2 rows and does not
require measurable Hodge coefficients. -/
theorem original_low_target_has_same_selfdual_zero_row :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (v : ASDLinearization.TargetSpace S.measure 1),
      v ∈ ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1 →
      ∀ᵐ q ∂S.measure,
        (WithLp.ofLp v).2 0 q ∈ nativeSelfDualValues S q := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro v hv
  let C : ASDGeometry.Complement S.completion → Set NativeTwoValue :=
    fun q => nativeSelfDualValues S q
  have hrow : Continuous (fun y : ASDLinearization.TargetSpace S.measure 1 =>
      (WithLp.ofLp y).2 0) := by fun_prop
  have hclosed : IsClosed {y : ASDLinearization.TargetSpace S.measure 1 |
      ∀ᵐ q ∂S.measure, (WithLp.ofLp y).2 0 q ∈ C q} :=
    (OriginalASDRegularSourcePRO002HigherClosedFibers.isClosed_L2_sections_of_closed_fibers
      S.measure C (nativeSelfDualValues_isClosed S)).preimage hrow
  apply closure_minimal ?_ hclosed hv
  intro y hy
  obtain ⟨b0, b2, F, rfl, hF⟩ := hy
  have hrep : (fun q =>
      (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 2 0 b2) 0 q) =ᵐ[S.measure]
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b2.val.val 0 :=
    (b2.val.property.2 (0 : Fin 1)).coeFn_toLp
  have hz (q : ASDGeometry.Complement S.completion) :
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b2.val.val 0 q =
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
        q ASDDomains.coefficientBasis (b2.val.val q) := by
    ext i
    simp [CovariantSobolev.weightedJet, CovariantSobolev.jetAt,
      CovariantSobolev.iteratedCovariantJet, CovariantSobolev.tensorRank,
      CFCMetricReadout.originalTensorReadout]
  filter_upwards [hrep] with q hq
  change (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 2 0 b2) 0 q ∈ nativeSelfDualValues S q
  rw [hq, hz q]
  refine ⟨F q, ?_, ?_⟩
  · change ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q) - F q = 0
    exact sub_eq_zero.mpr (hF q).2
  · change CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
      S.metricData.metric q ASDDomains.coefficientBasis (F q).toContinuousMultilinearMap = _
    rw [← (hF q).1]

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeTarget
