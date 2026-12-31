import Pro002Resume.SignChartSourceDerivative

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

namespace Pro002Resume.SignedChartStructure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [cOld : ChartedSpace E M] [hOld : IsManifold 𝓘(ℝ,E) ∞ M]

/-- Only the actual preferred charts are prescribed. The new atlas need not
be the standalone maximal atlas; this includes the original induced Complement charts. -/
structure Data (s : M → Bool) where
  charts : ChartedSpace E M
  chartAt_eq : ∀ q, @chartAt E _ M _ charts q = @selectedChart E M _ _ _ cOld s q
  isManifold : letI := charts; IsManifold 𝓘(ℝ,E) ∞ M

variable {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] (J : ModelWithCorners ℝ F H)
  [TopologicalSpace N] [cN : ChartedSpace H N]

/-- Actual source pointwise smoothness, with arbitrary compatible new atlas. -/
theorem source_contMDiffAt_iff (s : M → Bool) (D : Data (E := E) s) (f : M → N) (q : M) :
    let oldP := ContMDiffAt 𝓘(ℝ,E) J ∞ f q
    letI := D.charts
    ContMDiffAt 𝓘(ℝ,E) J ∞ f q ↔ oldP := by
  have hOldLocal : ContMDiffAt 𝓘(ℝ,E) J ∞ f q ↔
      ContMDiffWithinAt 𝓘(ℝ,E) J ∞
        (f ∘ ((selectedChart (E := E) s q).extend 𝓘(ℝ,E)).symm)
        (range 𝓘(ℝ,E)) ((selectedChart (E := E) s q).extend 𝓘(ℝ,E) q) := by
    simpa only [contMDiffWithinAt_univ, preimage_univ, univ_inter] using
      (contMDiffWithinAt_iff_source_of_mem_maximalAtlas (s := univ) (f := f)
        (selectedChart_mem_maximalAtlas (E := E) s q) (by simp))
  have hAt := D.chartAt_eq
  letI := D.charts
  have hNew := contMDiffAt_iff_source (I := 𝓘(ℝ,E)) (I' := J) (f := f) (x := q) (n := ∞)
  simp only [extChartAt, hAt] at hNew
  exact hNew.trans hOldLocal.symm

/-- Actual source pointwise differentiability, with arbitrary compatible new atlas. -/
theorem source_mdifferentiableAt_iff (s : M → Bool) (D : Data (E := E) s) (f : M → N) (q : M) :
    let oldP := MDifferentiableAt 𝓘(ℝ,E) J f q
    letI := D.charts
    MDifferentiableAt 𝓘(ℝ,E) J f q ↔ oldP := by
  have hOldLocal : MDifferentiableAt 𝓘(ℝ,E) J f q ↔
      MDifferentiableWithinAt 𝓘(ℝ,E) J
        (f ∘ ((selectedChart (E := E) s q).extend 𝓘(ℝ,E)).symm)
        (range 𝓘(ℝ,E)) ((selectedChart (E := E) s q).extend 𝓘(ℝ,E) q) := by
    simpa only [mdifferentiableWithinAt_univ, preimage_univ, univ_inter] using
      (mdifferentiableWithinAt_iff_source_of_mem_maximalAtlas (s := univ) (f := f)
        (IsManifold.maximalAtlas_subset_of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
          (selectedChart_mem_maximalAtlas (E := E) s q)) (by simp))
  have hAt := D.chartAt_eq
  have hMan := D.isManifold
  letI := D.charts
  letI := hMan
  have hNew := mdifferentiableAt_iff_source_of_mem_source
    (I := 𝓘(ℝ,E)) (I' := J) (f := f) (mem_chart_source E q)
  simp only [extChartAt, hAt] at hNew
  exact hNew.trans hOldLocal.symm

/-- Actual target smoothness follows from the same preferred-chart equality. -/
theorem target_contMDiff (s : M → Bool) (D : Data (E := E) s) (f : N → M)
    (hf : ContMDiff J 𝓘(ℝ,E) ∞ f) :
    letI := D.charts
    ContMDiff J 𝓘(ℝ,E) ∞ f := by
  have hLocal (x : N) : ContinuousAt f x ∧ ContMDiffWithinAt J 𝓘(ℝ,E) ∞
      ((selectedChart (E := E) s (f x)).extend 𝓘(ℝ,E) ∘ f) univ x := by
    simpa only [continuousWithinAt_univ] using
      (contMDiffWithinAt_iff_target_of_mem_maximalAtlas (s := univ) (f := f)
        (selectedChart_mem_maximalAtlas (E := E) s (f x)) (by simp)).mp (hf x)
  have hAt := D.chartAt_eq
  letI := D.charts
  intro x
  apply contMDiffAt_iff_target.mpr
  simpa only [extChartAt, hAt, contMDiffWithinAt_univ] using hLocal x

/-- Actual target derivatives acquire the sign even when the atlas is induced. -/
theorem target_mfderiv (s : M → Bool) (D : Data (E := E) s) (f : N → M)
    (hf : ContMDiff J 𝓘(ℝ,E) ∞ f) (x : N) :
    let old := mfderiv J 𝓘(ℝ,E) f x
    letI := D.charts
    mfderiv J 𝓘(ℝ,E) f x = sign (s (f x)) • old := by
  let oldWritten := writtenInExtChartAt J 𝓘(ℝ,E) x f
  have hdOld := hf.mdifferentiableAt (x := x) (by simp)
  have hOldFormula := hdOld.mfderiv_abuse
  have hScalar := fderivWithin_fun_const_smul
    (J.uniqueDiffOn.uniqueDiffWithinAt (mem_range_self (chartAt H x x)))
    hdOld.differentiableWithinAt_writtenInExtChartAt (sign (s (f x)))
  have hfNew := target_contMDiff J s D f hf
  have hAt := D.chartAt_eq
  letI := D.charts
  have hdNew := hfNew.mdifferentiableAt (x := x) (by simp)
  rw [hdNew.mfderiv_abuse, hOldFormula]
  have hWritten : writtenInExtChartAt J 𝓘(ℝ,E) x f =
      fun y => sign (s (f x)) • oldWritten y := by
    funext y
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt, hAt]
    rfl
  rw [hWritten]
  exact hScalar

end Pro002Resume.SignedChartStructure
