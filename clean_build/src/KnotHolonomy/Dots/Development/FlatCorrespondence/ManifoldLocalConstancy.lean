import KnotHolonomy.Dots.Development.FlatCorrespondence.LocalPoincare
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! Actual manifold zero-derivative functions are locally constant on open sets.
The proof uses genuine chart inverses and the normed-space mean-value theorem. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set Topology Filter Function ChartedSpace
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Actual zero native derivative implies local constancy on the actual open subset.
The model has no boundary; this includes the existing open knot complement. -/
theorem locallyConstant_on_of_mvfderiv_zero {U : Set M} (hU : IsOpen U) (f : M → F)
    (hf : ∀ x ∈ U, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x)
    (hzero : ∀ x ∈ U, mvfderiv 𝓘(ℝ, E) f x = 0) :
    IsLocallyConstant (fun x : U => f x.val) := by
  intro T
  have hopen : IsOpen (U ∩ f ⁻¹' T) := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    let e := chartAt E x
    let S : Set E := e.target ∩ e.symm ⁻¹' U
    have hS : IsOpen S := e.isOpen_inter_preimage_symm hU
    have hinv (y : E) (hy : y ∈ S) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y :=
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := ∞) (x := x) y hy.1).contMDiffAt
        (e.open_target.mem_nhds hy.1)).mdifferentiableAt (by simp)
    have hcomp (y : E) (hy : y ∈ S) : DifferentiableAt ℝ (f ∘ e.symm) y :=
      ((hf (e.symm y) hy.2).comp y (hinv y hy)).differentiableAt
    have hd (y : E) (hy : y ∈ S) : fderiv ℝ (f ∘ e.symm) y = 0 := by
      have hh := mvfderiv_comp y (hf (e.symm y) hy.2) (hinv y hy)
      rw [hzero (e.symm y) hy.2, ContinuousLinearMap.zero_comp] at hh
      ext v
      have hh' := DFunLike.congr_fun hh ((NormedSpace.fromTangentSpace y).symm v)
      simpa only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
        zero_apply] using hh'
    have hpreOpen : IsOpen (S ∩ (f ∘ e.symm) ⁻¹' T) :=
      hS.isOpen_inter_preimage_of_fderiv_eq_zero
        (fun y hy => (hcomp y hy).differentiableWithinAt) (fun y hy => hd y hy) T
    have he : x ∈ e.source := mem_chart_source E x
    have hex : e x ∈ S ∩ (f ∘ e.symm) ⁻¹' T := by
      exact ⟨⟨e.map_source he, by simpa only [mem_preimage, e.left_inv he] using hx.1⟩,
        by simpa only [mem_preimage, Function.comp_apply, e.left_inv he] using hx.2⟩
    have hn := (e.continuousAt he).preimage_mem_nhds (hpreOpen.mem_nhds hex)
    filter_upwards [e.open_source.mem_nhds he, hn] with y hy hy'
    exact ⟨by simpa only [mem_preimage, e.left_inv hy] using hy'.1.2,
      by simpa only [mem_preimage, Function.comp_apply, e.left_inv hy] using hy'.2⟩
  convert hopen.preimage continuous_subtype_val using 1
  ext x
  simp

end KnotHolonomy.Dots.Development.FlatCorrespondence
