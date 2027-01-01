import P037ProductMetricSmooth

/-! Passing to an actual open subtype preserves the native chart tensor
when the unchanged tangent coordinates have derivative the identity. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
open KnotHolonomy.ContractRevision20261117.SourceForward0306

namespace P053.OpenSubchartMetric
variable {M N E V H : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]
  [ChartedSpace H M] [ChartedSpace H N]
  (I : ModelWithCorners ℝ V H)

theorem chartTensor_trans_identity
    (j : PartialDiffeomorph I I M N ∞)
    (e : PartialDiffeomorph I 𝓘(ℝ,E) N E ∞)
    (g : N → V →L[ℝ] V →L[ℝ] ℝ)
    (hD : ∀ p ∈ j.source, mfderiv I I j p = ContinuousLinearMap.id ℝ V)
    (z : E) (hz : z ∈ (j.trans e).target) :
    P037MetricGluing.chartTensor I (fun p => g (j p)) (j.trans e) z =
      P037MetricGluing.chartTensor I g e z := by
  let f := j.trans e
  have hpoint : j (f.symm z) = e.symm z := j.right_inv hz.2
  have heq : j ∘ f.symm =ᶠ[𝓝 z] e.symm := by
    filter_upwards [f.open_target.mem_nhds hz] with y hy
    exact j.right_inv hy.2
  have hjs : f.symm z ∈ j.source := j.symm.map_source hz.2
  have hd := heq.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := I)
  change mfderiv 𝓘(ℝ,E) I (j ∘ f.symm) z = mfderiv 𝓘(ℝ,E) I e.symm z at hd
  rw [mfderiv_comp z (j.mdifferentiableAt (by simp) hjs)
    (f.symm.mdifferentiableAt (by simp) hz),hD _ hjs] at hd
  change mfderiv 𝓘(ℝ,E) I f.symm z = mfderiv 𝓘(ℝ,E) I e.symm z at hd
  ext v w
  change g (j (f.symm z)) (mfderiv 𝓘(ℝ,E) I f.symm z v)
    (mfderiv 𝓘(ℝ,E) I f.symm z w) =
    g (e.symm z) (mfderiv 𝓘(ℝ,E) I e.symm z v) (mfderiv 𝓘(ℝ,E) I e.symm z w)
  rw [hpoint,hd]
  rfl

#print axioms chartTensor_trans_identity
end P053.OpenSubchartMetric
end
