import KnotHolonomy.FullContracts20261013.CovariantSobolev
import Pro002Resume.SignChartGeneralTangent

noncomputable section
open Set Function Bundle
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold ContDiff Topology BigOperators Matrix MatrixOrder
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000

namespace Pro002Resume.NativeMetricFrameParity

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [cOld : ChartedSpace (Model n) M] [hOld : IsManifold (𝓡 n) ∞ M]

/-- At its own preferred chart, the actual tangent frame is the numerical
model basis. This does not identify physical vectors across chart changes. -/
theorem tangentFrame_eq_model_basis (q : M) (i : Fin n) :
    CovariantSobolev.tangentFrame q i = EuclideanSpace.basisFun (Fin n) ℝ i := by
  unfold CovariantSobolev.tangentFrame CovariantSobolev.tangentCoordinates
  rw [Trivialization.symm_continuousLinearEquivAt_eq]
  rw [TangentBundle.symmL_trivializationAt_eq_core (mem_chart_source (Model n) q)]
  exact (tangentBundleCore (𝓡 n) M).coordChange_self (achart (Model n) q)
    q (mem_achart_source (Model n) q) _

theorem chartFrame_at_chartPoint_eq_symmL (a q : M)
    (hq : q ∈ (chartAt (Model n) a).source) (i : Fin n) :
    chartFrame a (extChartAt (𝓡 n) a q) i =
      (trivializationAt (Model n) (TangentSpace (𝓡 n)) a).symmL ℝ q
        (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  have ht := TangentBundle.symmL_trivializationAt (I := 𝓡 n) hq
  rw [(𝓡 n).range_eq_univ, mfderivWithin_univ] at ht
  rw [ht]
  rfl

/-- Actual anchored native chart frames acquire the sign product. The own
preferred frame above remains numerically the model basis. -/
theorem chartFrame_sign_transport (s : M → Bool) (a q : M)
    (hq : q ∈ (chartAt (Model n) a).source) (i : Fin n) :
    let old := chartFrame a (extChartAt (𝓡 n) a q) i
    letI := Pro002Resume.SignChartReselection.signChartedSpace (E := Model n) s
    letI := @Pro002Resume.SignChartReselection.signChartedSpace_isManifold
      (Model n) M _ _ _ cOld hOld s
    chartFrame a (extChartAt (𝓡 n) a q) i =
      (Pro002Resume.SignChartTangent.sign (s q) *
        Pro002Resume.SignChartTangent.sign (s a)) • old := by
  dsimp only
  have oldFrame := chartFrame_at_chartPoint_eq_symmL a q hq i
  have ht := Pro002Resume.SignChartReselection.fixed_tangent_return_transport s a q hq
  have h := congrArg (fun L : Model n →L[ℝ] Model n =>
    L (EuclideanSpace.basisFun (Fin n) ℝ i)) ht
  letI := Pro002Resume.SignChartReselection.signChartedSpace (E := Model n) s
  letI := @Pro002Resume.SignChartReselection.signChartedSpace_isManifold
    (Model n) M _ _ _ cOld hOld s
  rw [chartFrame_at_chartPoint_eq_symmL a q
    (by simpa [Pro002Resume.SignChartReselection.signChartedSpace] using hq)]
  rw [oldFrame]
  exact h

theorem metricGram_eq_tensor_on_model_basis (g : SmoothMetric M) (q : M) :
    CovariantSobolev.metricGram g q = fun i j =>
      g.tensor q (EuclideanSpace.basisFun (Fin n) ℝ i)
        (EuclideanSpace.basisFun (Fin n) ℝ j) := by
  funext i j
  simp only [CovariantSobolev.metricGram, tangentFrame_eq_model_basis]

theorem metricFrame_eq_CFC_on_model_basis (g : SmoothMetric M) (q : M) (i : Fin n) :
    CovariantSobolev.metricFrame g q i =
      ∑ j, (CFC.sqrt (CovariantSobolev.metricGram g q))⁻¹ j i •
        EuclideanSpace.basisFun (Fin n) ℝ j := by
  simp only [CovariantSobolev.metricFrame, tangentFrame_eq_model_basis]
  rfl

/-- Conditional on a transported smooth metric with identical numerical
bilinear tensor, the original CFC metric frame is numerically unchanged.
Construction of that smooth metric is a separate obligation. -/
theorem metricFrame_numerical_congr (g : SmoothMetric M)
    (cNew : ChartedSpace (Model n) M)
    (hNew : letI := cNew; IsManifold (𝓡 n) ∞ M)
    (gNew : @SmoothMetric n M _ cNew)
    (hTensor : ∀ q v w, @SmoothMetric.tensor n M _ cNew gNew q v w =
      @SmoothMetric.tensor n M _ cOld g q v w) (q : M) (i : Fin n) :
    @CovariantSobolev.metricFrame n M _ cNew hNew gNew q i =
      @CovariantSobolev.metricFrame n M _ cOld hOld g q i := by
  have hGram : @CovariantSobolev.metricGram n M _ cNew hNew gNew q =
      @CovariantSobolev.metricGram n M _ cOld hOld g q := by
    rw [@metricGram_eq_tensor_on_model_basis n M _ cNew hNew gNew q,
      @metricGram_eq_tensor_on_model_basis n M _ cOld hOld g q]
    funext j k
    exact hTensor q _ _
  rw [@metricFrame_eq_CFC_on_model_basis n M _ cNew hNew gNew q i,
    @metricFrame_eq_CFC_on_model_basis n M _ cOld hOld g q i, hGram]

end Pro002Resume.NativeMetricFrameParity
