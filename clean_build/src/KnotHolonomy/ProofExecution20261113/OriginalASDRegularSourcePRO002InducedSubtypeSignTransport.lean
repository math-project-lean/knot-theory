import Pro002Resume.SignChartGeneralTangent

noncomputable section
open Set Function Bundle TopologicalSpace
open scoped Manifold ContDiff Topology
open Pro002Resume.SignChartTangent (sign signChart)
open Pro002Resume.SignChartReselection

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002InducedSubtypeSignTransport

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [cOld : ChartedSpace E M]
  [hOld : IsManifold 𝓘(ℝ,E) ∞ M]

/-- The actual charted structure induced on the open subtype by changing
the ambient preferred charts. Its atlas need not equal the separately
reselected maximal atlas on the subtype. -/
@[instance_reducible] def inducedSignedCharts (s : M → Bool) (U : Opens M) : ChartedSpace E U :=
  letI := signChartedSpace (E := E) s
  inferInstance

theorem inducedSignedCharts_isManifold (s : M → Bool) (U : Opens M) :
    letI := inducedSignedCharts (E := E) s U
    IsManifold 𝓘(ℝ,E) ∞ U := by
  letI := signChartedSpace (E := E) s
  letI := @signChartedSpace_isManifold E M _ _ _ cOld hOld s
  exact inferInstance

/-- Restriction to the actual open subtype commutes with the ambient
postcomposition by a sign, as an equality of open partial homeomorphisms. -/
theorem actual_induced_chartAt_eq (s : M → Bool) (U : Opens M) (a : U) :
    @chartAt E _ U _ (inducedSignedCharts (E := E) s U) a =
      (chartAt E a).trans (signChart (s a.val)) := by
  change (((chartAt E a.val).trans (signChart (s a.val))).subtypeRestr ⟨a⟩) = _
  rw [OpenPartialHomeomorph.subtypeRestr_def, ← OpenPartialHomeomorph.trans_assoc]
  rfl

theorem actual_induced_chart_source (s : M → Bool) (U : Opens M) (a : U) :
    (@chartAt E _ U _ (inducedSignedCharts (E := E) s U) a).source =
      (chartAt E a).source := by
  rw [actual_induced_chartAt_eq]
  simp [OpenPartialHomeomorph.trans_source]

theorem actual_induced_chart_apply (s : M → Bool) (U : Opens M) (a q : U) :
    @chartAt E _ U _ (inducedSignedCharts (E := E) s U) a q =
      sign (s a.val) • chartAt E a q := by
  rw [actual_induced_chartAt_eq]
  rfl

theorem actual_induced_chart_symm_apply (s : M → Bool) (U : Opens M)
    (a : U) (x : E) :
    (@chartAt E _ U _ (inducedSignedCharts (E := E) s U) a).symm x =
      (chartAt E a).symm (sign (s a.val) • x) := by
  rw [actual_induced_chartAt_eq]
  rfl

/-- The genuine tangent readout for the induced subtype charts acquires
the same anchored sign product. This uses the induced charted structure,
not an equality with another atlas. -/
theorem actual_induced_tangent_readout_transport (s : M → Bool) (U : Opens M)
    (a q : U) (hq : q ∈ (chartAt E a).source) :
    let old := (trivializationAt E (TangentSpace 𝓘(ℝ,E)) a).continuousLinearMapAt ℝ q
    letI := inducedSignedCharts (E := E) s U
    letI := inducedSignedCharts_isManifold (E := E) s U
    (trivializationAt E (TangentSpace 𝓘(ℝ,E)) a).continuousLinearMapAt ℝ q =
      (sign (s a.val) * sign (s q.val)) • old := by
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
    (s a.val) (s q.val) (chartAt E q q) (chart_transition_differentiable a q hq)
  have hs := actual_induced_chart_source (E := E) s U a
  have hchart := actual_induced_chart_apply (E := E) s U
  have hinv := actual_induced_chart_symm_apply (E := E) s U
  letI := inducedSignedCharts (E := E) s U
  letI := @inducedSignedCharts_isManifold E M _ _ _ cOld hOld s U
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core
    (show q ∈ (chartAt E a).source by rw [hs]; exact hq),
    tangentBundleCore_coordChange_achart]
  change _ = (sign (s a.val) * sign (s q.val)) • old
  rw [hold]
  simpa [extChartAt, OpenPartialHomeomorph.extend, Function.comp_def,
    hchart, hinv, fderivWithin_univ] using hder

theorem actual_induced_tangent_return_transport (s : M → Bool) (U : Opens M)
    (a q : U) (hq : q ∈ (chartAt E a).source) :
    let old := (trivializationAt E (TangentSpace 𝓘(ℝ,E)) a).symmL ℝ q
    letI := inducedSignedCharts (E := E) s U
    letI := inducedSignedCharts_isManifold (E := E) s U
    (trivializationAt E (TangentSpace 𝓘(ℝ,E)) a).symmL ℝ q =
      (sign (s q.val) * sign (s a.val)) • old := by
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
    (s q.val) (s a.val) (chartAt E a q) (hcd.differentiableAt (by simp))
  have hs := actual_induced_chart_source (E := E) s U a
  have hchart := actual_induced_chart_apply (E := E) s U
  have hinv := actual_induced_chart_symm_apply (E := E) s U
  letI := inducedSignedCharts (E := E) s U
  letI := @inducedSignedCharts_isManifold E M _ _ _ cOld hOld s U
  rw [TangentBundle.symmL_trivializationAt_eq_core
    (show q ∈ (chartAt E a).source by rw [hs]; exact hq),
    tangentBundleCore_coordChange_achart]
  change _ = (sign (s q.val) * sign (s a.val)) • old
  rw [hold]
  simpa [extChartAt, OpenPartialHomeomorph.extend, Function.comp_def,
    hchart, hinv, fderivWithin_univ] using hder

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002InducedSubtypeSignTransport
