import KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Smoothness of the actual determinant density on an arbitrary model
with corners. Only finite sums/products and the positive real square root
are used; the boundary model is retained. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Manifold Filter Topology Bundle
open scoped Topology Manifold ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261109.SourceSmoothMetricDensity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem finite_product_smooth_on {κ : Type*} (s : Finset κ) (U : Set M) (f : κ→M→ℝ)
    (hf : ∀ i∈s,ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (f i) U) :
    ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (fun z=>∏ i∈s,f i z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (contMDiffOn_const (c := (1:ℝ)))
  | @insert i s hi ih =>
    have h1:=hf i (Finset.mem_insert_self i s)
    have h2:=ih (fun j hj=>hf j (Finset.mem_insert_of_mem hj))
    simp only [Finset.prod_insert hi]
    intro z hz
    exact contDiff_mul.contDiffAt.comp_contMDiffWithinAt ((h1 z hz).prodMk_space (h2 z hz))

theorem finite_sum_smooth_on {κ : Type*} (s : Finset κ) (U : Set M) (f : κ→M→ℝ)
    (hf : ∀ i∈s,ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (f i) U) :
    ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (fun z=>∑ i∈s,f i z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (contMDiffOn_const (c := (0:ℝ)))
  | @insert i s hi ih =>
    have h1:=hf i (Finset.mem_insert_self i s)
    have h2:=ih (fun j hj=>hf j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_insert hi]
    intro z hz
    exact contDiff_add.contDiffAt.comp_contMDiffWithinAt ((h1 z hz).prodMk_space (h2 z hz))

theorem matrix_det_smooth_on (U : Set M) (f : M→Matrix ι ι ℝ)
    (hf : ∀ i j,ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (fun z=>f z i j) U) :
    ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (fun z=>(f z).det) U := by
  classical
  have hp (σ : Equiv.Perm ι) : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (fun z=>∏ i,f z (σ i) i) U :=
    finite_product_smooth_on I Finset.univ U _ (fun i _=>hf (σ i) i)
  have ht (σ : Equiv.Perm ι) : ContMDiffOn I 𝓘(ℝ,ℝ) ∞
      (fun z=>((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i,f z (σ i) i) U := by
    intro z hz
    exact contDiff_mul.contDiffAt.comp_contMDiffWithinAt
      ((contMDiffWithinAt_const (c := ((Equiv.Perm.sign σ : ℤ) : ℝ))).prodMk_space (hp σ z hz))
  convert finite_sum_smooth_on I Finset.univ U _ (fun σ _=>ht σ) using 1
  ext z
  simp only [Matrix.det_apply,Units.smul_def,zsmul_eq_mul]

theorem positive_det_density_smooth_on (U : Set M) (f : M→Matrix ι ι ℝ)
    (hf : ∀ i j,ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (fun z=>f z i j) U)
    (hp : ∀ z∈U,0<(f z).det) :
    ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (fun z=>Real.sqrt (f z).det) U := by
  intro z hz
  have ho : ContDiffAt ℝ ∞ Real.sqrt ((f z).det) := Real.contDiffAt_sqrt (ne_of_gt (hp z hz))
  exact ho.comp_contMDiffWithinAt (I := I) (f := fun w : M => (f w).det)
    (s := U) (x := z) (matrix_det_smooth_on I U f hf z hz)

#print axioms matrix_det_smooth_on
#print axioms positive_det_density_smooth_on
end KnotHolonomy.ContractRevision20261109.SourceSmoothMetricDensity
