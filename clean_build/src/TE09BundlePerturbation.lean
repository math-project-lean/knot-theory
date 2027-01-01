import TE09BundleAtlas

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold IsManifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M]
  {E : M → Type v} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]

namespace OrientedBundleAtlas
variable (A : OrientedBundleAtlas.{u,v,w} E)

/-- The whole affine coefficient is smooth, including across the boundary
of the perturbation chart, because the cutoff support lies inside that chart. -/
theorem perturbationCoefficient_smooth (i j : A.Index) (χ : M → ℝ)
    (hχ : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞ χ)
    (hsupp : tsupport χ ⊆ (A.chart j).base.source) :
    ContDiffOn ℝ ∞ ((A.chart i).perturbationCoefficient (A.chart j) χ)
      (A.chart i).base.target := by
  intro u hu
  have hc : ContDiffAt ℝ ∞ (χ ∘ (A.chart i).base.symm) u :=
    ((A.chart i).scalar_coefficient_smooth χ hχ).contDiffAt
      ((A.chart i).base.open_target.mem_nhds hu)
  by_cases hs : (A.chart i).base.symm u ∈ tsupport χ
  · have hov : u ∈ (A.chart i).overlap (A.chart j) := ⟨hu, hsupp hs⟩
    have hf := (A.frame_change_smooth i j).contDiffAt
      (((A.chart i).overlap_open (A.chart j)).mem_nhds hov)
    exact (hc.smul hf).contDiffWithinAt
  · have hn : ∀ᶠ z in 𝓝 u, (A.chart i).base.symm z ∉ tsupport χ :=
      ((A.chart i).base.symm.continuousAt hu).eventually
        ((isClosed_tsupport χ).isOpen_compl.mem_nhds hs)
    have heq : ((A.chart i).perturbationCoefficient (A.chart j) χ) =ᶠ[𝓝 u]
        fun _ => (0 : Plane →L[ℝ] Plane) := by
      filter_upwards [hn] with z hz
      simp only [BundleChart.perturbationCoefficient, image_eq_zero_of_notMem_tsupport hz]
      exact zero_smul ℝ (((A.chart i).change (A.chart j) ((A.chart i).base.symm z)) :
        Plane →L[ℝ] Plane)
    exact (contDiffAt_const.congr_of_eventuallyEq heq).contDiffWithinAt

/-- Each actual supported translation remains a smooth section of the same bundle. -/
theorem smooth_translate {s : ∀ y, E y} (hs : A.Smooth s) (j : A.Index)
    (χ : M → ℝ) (hχ : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞ χ)
    (hsupp : tsupport χ ⊆ (A.chart j).base.source) (v : Plane) :
    A.Smooth ((A.chart j).translate χ v s) := by
  intro i
  rw [BundleChart.coefficient_translate]
  exact (hs i).add ((A.perturbationCoefficient_smooth i j χ hχ hsupp).clm_apply contDiffOn_const)

end OrientedBundleAtlas
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09
