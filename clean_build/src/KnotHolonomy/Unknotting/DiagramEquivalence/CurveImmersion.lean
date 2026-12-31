import TauCeti.Geometry.Manifold.Immersion
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.Complemented

/-!
# From differential immersions of the circle to actual immersion charts

The normal form is constructed using the inverse function theorem after
adding complementary variables to the source. No normal-form hypothesis is
added to the definition of a knot representative.
-/

noncomputable section

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

namespace KnotHolonomy.Unknotting.DiagramEquivalence

section Normed

variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A globally smooth map with an invertible derivative admits an actual local
inverse chart which is smooth in both directions on its entire domain. -/
theorem exists_smooth_inverse_chart [CompleteSpace A] {g : A → E} {a : A}
    (hg : ContDiff ℝ ∞ g) (L : A ≃L[ℝ] E) (hL : HasFDerivAt g (L : A →L[ℝ] E) a) :
    ∃ e : OpenPartialHomeomorph A E,
      (∀ z, e z = g z) ∧ a ∈ e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  let e₀ := hg.contDiffAt.toOpenPartialHomeomorph g hL (by simp)
  let U : Set A := {z | ∃ T : A ≃L[ℝ] E, (T : A →L[ℝ] E) = fderiv ℝ g z}
  have hU : IsOpen U := ContinuousLinearEquiv.isOpen.preimage (hg.continuous_fderiv (by simp))
  let e := e₀.restrOpen U hU
  have he : ∀ z, e z = g z := fun _ => rfl
  have ha : a ∈ e.source := ⟨hg.contDiffAt.mem_toOpenPartialHomeomorph_source hL (by simp),
    L, hL.fderiv.symm⟩
  refine ⟨e, he, ha, hg.contDiffOn, ?_⟩
  intro y hy
  obtain ⟨T, hT⟩ := (e.map_target hy).2
  apply (e.contDiffAt_symm (f₀' := T) hy ?_ hg.contDiffAt).contDiffWithinAt
  rw [hT]
  exact (hg.differentiable (by simp) _).hasFDerivAt

/-- A smooth map between finite-dimensional real normed spaces with injective
derivative has the chart normal form of an immersion at that point. -/
theorem isImmersionAt_of_injective_fderiv [FiniteDimensional ℝ A] [FiniteDimensional ℝ E]
    {g : A → E} (hg : ContDiff ℝ ∞ g) (a : A)
    (hinj : Injective (fderiv ℝ g a)) :
    Manifold.IsImmersionAt 𝓘(ℝ, A) 𝓘(ℝ, E) ∞ g a := by
  let L := fderiv ℝ g a
  obtain ⟨Q, hQ⟩ := L.range.exists_isCompl
  let T : (A × Q) ≃L[ℝ] E :=
    (((LinearEquiv.ofInjective L.toLinearMap hinj).prodCongr (LinearEquiv.refl ℝ Q)).trans
      (L.range.prodEquivOfIsCompl Q hQ)).toContinuousLinearEquiv
  have hT : ∀ z : A × Q, T z = L z.1 + z.2 := fun _ => rfl
  let G : A × Q → E := fun z => g z.1 + z.2
  have hG : ContDiff ℝ ∞ G := (hg.comp contDiff_fst).add
    (Q.subtypeL.contDiff.comp contDiff_snd)
  have hG' : HasFDerivAt G (T : (A × Q) →L[ℝ] E) (a, 0) := by
    convert ((hg.differentiable (by simp) a).hasFDerivAt.comp (a, (0 : Q))
      hasFDerivAt_fst).add
      (Q.subtypeL.hasFDerivAt.comp (a, (0 : Q)) hasFDerivAt_snd) using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro z
      exact hT z
  obtain ⟨e, he, hea, hes, het⟩ := exists_smooth_inverse_chart hG T hG'
  let U : Set A := {u | (u, (0 : Q)) ∈ e.source}
  have hU : IsOpen U := e.open_source.preimage (continuous_id.prodMk continuous_const)
  let d : OpenPartialHomeomorph A A := OpenPartialHomeomorph.ofSet U hU
  let c : OpenPartialHomeomorph E E := e.symm.trans T.toHomeomorph.toOpenPartialHomeomorph
  have hc_source : c.source = e.target := by simp [c]
  have hcs : ContDiffOn ℝ ∞ c c.source := by
    simpa [c] using T.contDiff.comp_contDiffOn het
  have hct : ContDiffOn ℝ ∞ c.symm c.target := by
    apply hes.comp T.symm.contDiff.contDiffOn
    intro y hy
    exact hy.2
  have hc_atlas : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ E :=
    (IsManifold.mem_maximalAtlas_iff_contMDiffOn c).mpr ⟨hcs.contMDiffOn, hct.contMDiffOn⟩
  have hd_atlas : d ∈ IsManifold.maximalAtlas 𝓘(ℝ, A) ∞ A := by
    apply (IsManifold.mem_maximalAtlas_iff_contMDiffOn d).mpr
    exact ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn⟩
  apply Manifold.IsImmersionAt.mk_of_charts T d c hea ?_ hd_atlas hc_atlas ?_ ?_
  · rw [hc_source]
    have ha := e.map_source hea
    simpa only [he, G, Submodule.coe_zero, add_zero] using ha
  · intro u hu
    change g u ∈ c.source
    rw [hc_source]
    have ht := e.map_source hu
    simpa only [he, G, Submodule.coe_zero, add_zero] using ht
  · intro u hu
    change T (e.symm (g u)) = T (u, 0)
    apply congrArg T
    have hu' : (u, (0 : Q)) ∈ e.source := by simpa [d, U, mfld_simps] using hu
    have ht := e.left_inv hu'
    simpa only [he, G, Submodule.coe_zero, add_zero] using ht


/-- Pull a genuine immersion normal form back through a genuine source chart. -/
theorem isImmersionAt_of_source_chart
    {M : Type*} [TopologicalSpace M] [ChartedSpace A M] [IsManifold 𝓘(ℝ, A) ∞ M]
    {f : M → E} {x : M} (c : OpenPartialHomeomorph M A)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, A) ∞ M) (hx : x ∈ c.source)
    (h : Manifold.IsImmersionAt 𝓘(ℝ, A) 𝓘(ℝ, E) ∞ (f ∘ c.symm) (c x)) :
    Manifold.IsImmersionAt 𝓘(ℝ, A) 𝓘(ℝ, E) ∞ f x := by
  let d := c.trans h.domChart
  have hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ, A) ∞ M := by
    apply (IsManifold.mem_maximalAtlas_iff_contMDiffOn d).mpr
    constructor
    · exact (contMDiffOn_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).comp
        ((contMDiffOn_of_mem_maximalAtlas hc).mono inter_subset_left) inter_subset_right
    · exact (contMDiffOn_symm_of_mem_maximalAtlas hc).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).mono
          inter_subset_left) inter_subset_right
  apply Manifold.IsImmersionAt.mk_of_charts h.equiv d h.codChart
    ⟨hx, h.mem_domChart_source⟩ ?_ hd h.codChart_mem_maximalAtlas ?_ ?_
  · simpa only [Function.comp_apply, c.left_inv hx] using h.mem_codChart_source
  · intro y hy
    have ht := h.source_subset_preimage_source hy.2
    change f (c.symm (c y)) ∈ h.codChart.source at ht
    rw [c.left_inv hy.1] at ht
    exact ht
  · intro u hu
    have hu' : u ∈ h.domChart.target := by
      have ht : u ∈ h.domChart.target ∧ h.domChart.symm u ∈ c.target := by
        simpa [d, mfld_simps] using hu
      exact ht.1
    have huw : u ∈ (h.domChart.extend 𝓘(ℝ, A)).target := by
      simpa [mfld_simps] using hu'
    simpa [d, mfld_simps, Function.comp_def] using h.writtenInCharts huw

end Normed

/-- A smooth differential immersion of the actual circle into a finite-dimensional
real normed space is an immersion in the chart-normal-form sense. -/
theorem circle_isImmersion_of_isDiffImmersionAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : Circle → E} (hf : ContMDiff (𝓡 1) 𝓘(ℝ, E) ∞ f)
    (hreg : ∀ x, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, E) f x) :
    Manifold.IsImmersion (𝓡 1) 𝓘(ℝ, E) ∞ f := by
  apply TauCeti.isImmersion_iff_forall_isImmersionAt.mpr
  intro x
  let A := EuclideanSpace ℝ (Fin 1)
  let c : OpenPartialHomeomorph Circle A := chartAt A x
  have hx : x ∈ c.source := mem_chart_source A x
  have hc : c ∈ IsManifold.maximalAtlas (𝓡 1) ∞ Circle :=
    IsManifold.chart_mem_maximalAtlas x
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hct : c.target = univ := by
    change (stereographic' (E := ℂ) 1 (-x)).target = univ
    exact stereographic'_target _
  have hcs : ContMDiff (𝓡 1) (𝓡 1) ∞ c.symm := by
    rw [← contMDiffOn_univ, ← hct]
    exact contMDiffOn_chart_symm
  have hg : ContDiff ℝ ∞ (f ∘ c.symm) := (hf.comp hcs).contDiff
  have hci : IsDiffImmersionAt (𝓡 1) (𝓡 1) c.symm (c x) :=
    IsDiffImmersionAt.of_injective_of_finiteDimensional
      ((mdifferentiable_chart (I := 𝓡 1) x).symm.mfderiv_injective (c.map_source hx))
  have hgi : Injective (fderiv ℝ (f ∘ c.symm) (c x)) := by
    have hd := (hreg (c.symm (c x))).comp hci
    intro u v huv
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c x)).symm.injective
    apply hd.mfderiv_injective
    simpa only [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using
      congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((f ∘ c.symm) (c x))).symm huv
  exact isImmersionAt_of_source_chart c hc hx (isImmersionAt_of_injective_fderiv hg (c x) hgi)

end KnotHolonomy.Unknotting.DiagramEquivalence





