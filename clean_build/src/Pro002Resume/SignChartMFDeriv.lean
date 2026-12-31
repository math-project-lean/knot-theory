import Pro002Resume.SignChartReselection
import Pro002Resume.ChartReselectionGeneralSource

noncomputable section
open Set Function
open Pro002Resume.SignChartTangent (sign sign_mul_self)
open Pro002Resume.SignChartReselection
open scoped Manifold ContDiff Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace Pro002Resume.SignChartMFDeriv

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [cOld : ChartedSpace E M] [hOld : IsManifold 𝓘(ℝ,E) ∞ M]
  {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] (J : ModelWithCorners ℝ F H)
  [TopologicalSpace N] [ChartedSpace H N]

/-- Every actual derivative into the reselected ambient manifold acquires
the target-point sign, also for source models with boundary. -/
theorem mfderiv_into_signedCharts (s : M → Bool) (f : N → M)
    (hf : ContMDiff J 𝓘(ℝ,E) ∞ f) (x : N) :
    let old := mfderiv J 𝓘(ℝ,E) f x
    letI := signChartedSpace (E := E) s
    mfderiv J 𝓘(ℝ,E) f x = sign (s (f x)) • old := by
  dsimp only
  let oldWritten := writtenInExtChartAt J 𝓘(ℝ,E) x f
  have hdOld := hf.mdifferentiableAt (x := x) (by simp)
  have hOldFormula := hdOld.mfderiv_abuse
  have hScalar := fderivWithin_fun_const_smul
    (J.uniqueDiffOn.uniqueDiffWithinAt (mem_range_self (chartAt H x x)))
    hdOld.differentiableWithinAt_writtenInExtChartAt (sign (s (f x)))
  have hfNew :
      letI := signChartedSpace (E := E) s
      ContMDiff J 𝓘(ℝ,E) ∞ f := by
    exact Pro002Resume.ChartReselection.contMDiff_into_selectedCharts_model J
      (selectedChart (E := E) s) (fun q => by simp)
      (selectedChart_mem_maximalAtlas (E := E) s) f hf
  letI := signChartedSpace (E := E) s
  have hdNew := hfNew.mdifferentiableAt (x := x) (by simp)
  rw [hdNew.mfderiv_abuse, hOldFormula]
  have hWritten : writtenInExtChartAt J 𝓘(ℝ,E) x f =
      fun y => sign (s (f x)) • oldWritten y := rfl
  rw [hWritten]
  exact hScalar

omit J in
/-- The canonical identification is the derivative of the actual identity
map between the two smooth structures, not a replacement fiber frame. -/
theorem identity_mfderiv_into_signedCharts (s : M → Bool) (q : M) :
    @mfderiv ℝ _ E _ _ E _ 𝓘(ℝ,E) M _ cOld E _ _ E _ 𝓘(ℝ,E)
      M _ (signChartedSpace (E := E) s) id q =
        sign (s q) • ContinuousLinearMap.id ℝ E := by
  have h := @mfderiv_into_signedCharts E M _ _ _ cOld hOld
    E E M _ _ _ 𝓘(ℝ,E) _ cOld s id contMDiff_id q
  dsimp only at h
  rw [@mfderiv_id ℝ _ E _ _ E _ 𝓘(ℝ,E) M _ cOld q] at h
  exact h

end Pro002Resume.SignChartMFDeriv
