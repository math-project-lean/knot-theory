import TE09DerivativeInvariance

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold IsManifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold 𝓘(ℝ, Plane) ∞ M]
  {E : M → Type v} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]

namespace BundleChart
variable (a : BundleChart E)

/-- Translation of the same positive coordinate chart, without changing its frame. -/
def centered (z : M) : BundleChart E := by
  let e := a.base.trans (Homeomorph.addRight (-a.base z)).toOpenPartialHomeomorph
  refine ⟨e, e.mem_maximalAtlas_of_contMDiffOn ?_ ?_, a.frame⟩
  · exact (contMDiff_id.add contMDiff_const).comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas a.base_smooth).mono (fun _ hy => hy.1))
  · exact (contMDiffOn_symm_of_mem_maximalAtlas a.base_smooth).comp
      (contMDiff_id.sub contMDiff_const).contMDiffOn (fun _ hu => hu.2)

@[simp] theorem centered_source (z : M) : (a.centered z).base.source = a.base.source := by
  simp [centered, OpenPartialHomeomorph.trans_source]

@[simp] theorem centered_apply (z y : M) : (a.centered z).base y = a.base y - a.base z := by
  rfl

@[simp] theorem centered_symm_apply (z : M) (u : Plane) :
    (a.centered z).base.symm u = a.base.symm (u + a.base z) := by
  change a.base.symm (u - -a.base z) = _
  rw [sub_neg_eq_add]

@[simp] theorem centered_mem_target (z : M) (u : Plane) :
    u ∈ (a.centered z).base.target ↔ u + a.base z ∈ a.base.target := by
  simp [centered, OpenPartialHomeomorph.trans_target, sub_neg_eq_add]
  change u - -a.base z ∈ a.base.target ↔ u + a.base z ∈ a.base.target
  rw [sub_neg_eq_add]

@[simp] theorem centered_origin (z : M) : (a.centered z).base z = 0 := by
  rw [centered_apply, sub_self]

@[simp] theorem centered_frame (z y : M) : (a.centered z).frame y = a.frame y := rfl

theorem centered_coefficient (s : ∀ y, E y) (z : M) :
    (a.centered z).coefficient s = fun u => a.coefficient s (u + a.base z) := by
  funext u
  have h := a.centered_symm_apply z u
  change a.frame ((a.centered z).base.symm u) (s ((a.centered z).base.symm u)) = _
  rw [h]
  rfl

theorem centered_fderiv (s : ∀ y, E y) (z : M)
    (hf : DifferentiableAt ℝ (a.coefficient s) (a.base z)) :
    fderiv ℝ ((a.centered z).coefficient s) 0 = fderiv ℝ (a.coefficient s) (a.base z) := by
  rw [centered_coefficient]
  have ht : HasFDerivAt (fun u : Plane => u + a.base z)
      (ContinuousLinearMap.id ℝ Plane) 0 := (hasFDerivAt_id (0 : Plane)).add_const _
  have hfc : HasFDerivAt (a.coefficient s) (fderiv ℝ (a.coefficient s) (a.base z))
      (0 + a.base z) := by simpa using hf.hasFDerivAt
  simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using (hfc.comp 0 ht).fderiv

theorem centered_baseChange_fderiv (b : BundleChart E) (z : M) (u : Plane)
    (hf : DifferentiableAt ℝ (a.baseChange b) (u + a.base z)) :
    fderiv ℝ ((a.centered z).baseChange b) u =
      fderiv ℝ (a.baseChange b) (u + a.base z) := by
  have he : (a.centered z).baseChange b =
      fun v => a.baseChange b (v + a.base z) := by
    funext v
    simp only [baseChange, Function.comp_apply, centered_symm_apply]
  rw [he]
  have ht : HasFDerivAt (fun v : Plane => v + a.base z)
      (ContinuousLinearMap.id ℝ Plane) u := (hasFDerivAt_id u).add_const _
  simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
    (hf.hasFDerivAt.comp u ht).fderiv

#print axioms centered
#print axioms centered_fderiv
end BundleChart

namespace OrientedBundleAtlas
universe w
variable [T2Space M] [CompactSpace M]
variable (A : OrientedBundleAtlas.{u,v,w} E)

/-- Centering is an orientation-preserving translation of the actual positive chart. -/
theorem centered_base_change_positive (i j : A.Index) (z : M) (u : Plane)
    (hu : u ∈ ((A.chart i).centered z).overlap (A.chart j)) :
    0 < (fderiv ℝ (((A.chart i).centered z).baseChange (A.chart j)) u).det := by
  have h : u + (A.chart i).base z ∈ (A.chart i).overlap (A.chart j) := by
    constructor
    · exact ((A.chart i).centered_mem_target z u).mp hu.1
    · have hu2 : ((A.chart i).centered z).base.symm u ∈ (A.chart j).base.source := hu.2
      rw [BundleChart.centered_symm_apply] at hu2
      exact hu2
  rw [(A.chart i).centered_baseChange_fderiv (A.chart j) z u
    ((((A.chart i).baseChange_smooth (A.chart j)).contDiffAt
      (((A.chart i).overlap_open (A.chart j)).mem_nhds h)).differentiableAt (by simp))]
  exact A.base_change_positive i j _ h

#print axioms centered_base_change_positive
end OrientedBundleAtlas
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09
