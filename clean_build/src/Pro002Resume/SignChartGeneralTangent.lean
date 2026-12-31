import Pro002Resume.SignChartReselection
import Pro002Resume.ChartDiffeomorph

noncomputable section
open Set Function Bundle
open scoped Manifold ContDiff Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000

namespace Pro002Resume.SignChartReselection

open Pro002Resume.SignChartTangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fderiv_sign_conjugate (f : E → E) (u v : Bool) (x : E)
    (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (fun y => sign u • f (sign v • y)) (sign v • x) =
      (sign u * sign v) • fderiv ℝ f x := by
  have hx : sign v • (sign v • x) = x := by
    rw [← mul_smul, sign_mul_self, one_smul]
  have hf' : HasFDerivAt f (fderiv ℝ f x) (sign v • (sign v • x)) := by
    rw [hx]
    exact hf.hasFDerivAt
  have hc := (hf'.comp (sign v • x)
    ((hasFDerivAt_id (sign v • x)).fun_const_smul (sign v))).fun_const_smul (sign u)
  have heq : fderiv ℝ (fun y => sign u • f (sign v • y)) (sign v • x) =
      sign u • (fderiv ℝ f x).comp (sign v • ContinuousLinearMap.id ℝ E) := by
    simpa only [Function.comp_def] using hc.fderiv
  rw [heq]
  ext z
  simp [ContinuousLinearMap.comp_apply, mul_smul]

variable {M : Type*} [TopologicalSpace M] [cOld : ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]

theorem chart_transition_differentiable (a q : M)
    (hq : q ∈ (chartAt E a).source) :
    DifferentiableAt ℝ ((chartAt E a) ∘ (chartAt E q).symm) (chartAt E q q) := by
  have hc := (𝓘(ℝ,E)).contDiffWithinAt_extendCoordChange'
    (IsManifold.chart_mem_maximalAtlas (n := ∞) q)
    (IsManifold.chart_mem_maximalAtlas (n := ∞) a) (mem_chart_source E q) hq
  have hcd : ContDiffAt ℝ ∞ ((chartAt E a) ∘ (chartAt E q).symm)
      (chartAt E q q) := by
    simpa [ModelWithCorners.extendCoordChange, OpenPartialHomeomorph.extend,
      Function.comp_def, contDiffWithinAt_univ] using hc
  exact hcd.differentiableAt (by simp)

/-- The original fixed tangent readout changes by the exact central sign
product, on the same chart source. This statement compares actual tangent
trivializations for both explicit charted structures. -/
theorem fixed_tangent_readout_transport (s : M → Bool) (a q : M)
    (hq : q ∈ (chartAt E a).source) :
    let old := (trivializationAt E (TangentSpace 𝓘(ℝ,E)) a).continuousLinearMapAt ℝ q
    letI := signChartedSpace (E := E) s
    letI := @signChartedSpace_isManifold E M _ _ _ cOld _ s
    (trivializationAt E (TangentSpace 𝓘(ℝ,E)) a).continuousLinearMapAt ℝ q =
      (sign (s a) * sign (s q)) • old := by
  dsimp only
  let old : E →L[ℝ] E :=
    (trivializationAt E (TangentSpace 𝓘(ℝ,E)) a).continuousLinearMapAt ℝ q
  have hold : old = fderiv ℝ ((chartAt E a) ∘ (chartAt E q).symm)
      (chartAt E q q) := by
    dsimp [old]
    rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hq,
      tangentBundleCore_coordChange_achart]
    simp [fderivWithin_univ] <;> rfl
  have hder := fderiv_sign_conjugate ((chartAt E a) ∘ (chartAt E q).symm)
    (s a) (s q) (chartAt E q q) (chart_transition_differentiable a q hq)
  letI := signChartedSpace (E := E) s
  letI := @signChartedSpace_isManifold E M _ _ _ cOld _ s
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core
    (show q ∈ (chartAt E a).source by simpa [signChartedSpace] using hq),
    tangentBundleCore_coordChange_achart]
  change _ = (sign (s a) * sign (s q)) • old
  rw [hold]
  simpa [signChartedSpace, Pro002Resume.ChartReselection.selectedCharts,
    selectedChart, OpenPartialHomeomorph.extend, extChartAt,
    Function.comp_def, fderivWithin_univ] using hder

/-- The actual inverse tangent trivialization has the same sign transport;
its old domain and base point are retained exactly. -/
theorem fixed_tangent_return_transport (s : M → Bool) (a q : M)
    (hq : q ∈ (chartAt E a).source) :
    let old := (trivializationAt E (TangentSpace 𝓘(ℝ,E)) a).symmL ℝ q
    letI := signChartedSpace (E := E) s
    letI := @signChartedSpace_isManifold E M _ _ _ cOld _ s
    (trivializationAt E (TangentSpace 𝓘(ℝ,E)) a).symmL ℝ q =
      (sign (s q) * sign (s a)) • old := by
  dsimp only
  let old : E →L[ℝ] E :=
    (trivializationAt E (TangentSpace 𝓘(ℝ,E)) a).symmL ℝ q
  have hold : old = fderiv ℝ ((chartAt E q) ∘ (chartAt E a).symm)
      (chartAt E a q) := by
    dsimp [old]
    rw [TangentBundle.symmL_trivializationAt_eq_core hq,
      tangentBundleCore_coordChange_achart]
    simp [fderivWithin_univ]
  have hc := (𝓘(ℝ,E)).contDiffWithinAt_extendCoordChange'
    (IsManifold.chart_mem_maximalAtlas (n := ∞) a)
    (IsManifold.chart_mem_maximalAtlas (n := ∞) q) hq (mem_chart_source E q)
  have hcd : ContDiffAt ℝ ∞ ((chartAt E q) ∘ (chartAt E a).symm)
      (chartAt E a q) := by
    simpa [ModelWithCorners.extendCoordChange, OpenPartialHomeomorph.extend,
      Function.comp_def, contDiffWithinAt_univ] using hc
  have hder := fderiv_sign_conjugate ((chartAt E q) ∘ (chartAt E a).symm)
    (s q) (s a) (chartAt E a q) (hcd.differentiableAt (by simp))
  letI := signChartedSpace (E := E) s
  letI := @signChartedSpace_isManifold E M _ _ _ cOld _ s
  rw [TangentBundle.symmL_trivializationAt_eq_core
    (show q ∈ (chartAt E a).source by simpa [signChartedSpace] using hq),
    tangentBundleCore_coordChange_achart]
  change _ = (sign (s q) * sign (s a)) • old
  rw [hold]
  simpa [signChartedSpace, Pro002Resume.ChartReselection.selectedCharts,
    selectedChart, OpenPartialHomeomorph.extend, extChartAt,
    Function.comp_def, fderivWithin_univ] using hder

end Pro002Resume.SignChartReselection
