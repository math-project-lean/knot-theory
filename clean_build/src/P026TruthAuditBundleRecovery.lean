import P026TruthAuditSmoothRecovery
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! Reflection of smoothness by an actual injective smooth bundle map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold

namespace P026TruthAudit

section Model
variable {E F P H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace H]
  {I : ModelWithCorners ℝ P H} [TopologicalSpace M] [ChartedSpace H M]

theorem contMDiffAt_clm_apply_iff {A : M → E →L[ℝ] F} {x₀ : M} :
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] F) ∞ A x₀ ↔
      ∀ v, ContMDiffAt I 𝓘(ℝ, F) ∞ (fun x => A x v) x₀ := by
  refine ⟨fun h v => h.clm_apply contMDiffAt_const, fun h => ?_⟩
  let d := Module.finrank ℝ E
  have hd : d = Module.finrank ℝ (Fin d → ℝ) := (Module.finrank_fin_fun ℝ).symm
  let e₁ := ContinuousLinearEquiv.ofFinrankEq hd
  let e₂ := (e₁.arrowCongr (1 : F ≃L[ℝ] F)).trans (ContinuousLinearEquiv.piRing (Fin d))
  rw [← id_comp A, ← e₂.symm_comp_self]
  exact e₂.symm.contDiff.comp_contMDiffAt (contMDiffAt_pi_space.mpr fun i => h _)
end Model

section Bundle
variable {P H M F₁ F₂ : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace H]
  {I : ModelWithCorners ℝ P H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [CompleteSpace F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {E₁ E₂ : M → Type*}
  [∀ q, AddCommGroup (E₁ q)] [∀ q, Module ℝ (E₁ q)] [∀ q, TopologicalSpace (E₁ q)]
  [∀ q, AddCommGroup (E₂ q)] [∀ q, Module ℝ (E₂ q)] [∀ q, TopologicalSpace (E₂ q)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁] [ContMDiffVectorBundle ∞ F₁ E₁ I]
  [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]

theorem contMDiffAt_section_of_injective_bundle_map
    (φ : ∀ q, E₁ q →L[ℝ] E₂ q)
    (hφ : ContMDiff (I.prod 𝓘(ℝ, F₁)) (I.prod 𝓘(ℝ, F₂)) ∞
      (fun p : TotalSpace F₁ E₁ => (⟨p.proj, φ p.proj p.snd⟩ : TotalSpace F₂ E₂)))
    (s : ∀ q, E₁ q) (x₀ : M)
    (hs : ContMDiffAt I (I.prod 𝓘(ℝ, F₂)) ∞
      (fun q => (⟨q, φ q (s q)⟩ : TotalSpace F₂ E₂)) x₀)
    (hinj : Injective (φ x₀)) :
    ContMDiffAt I (I.prod 𝓘(ℝ, F₁)) ∞
      (fun q => (⟨q, s q⟩ : TotalSpace F₁ E₁)) x₀ := by
  let e₁ := trivializationAt F₁ E₁ x₀
  let e₂ := trivializationAt F₂ E₂ x₀
  have h₁ : x₀ ∈ e₁.baseSet := mem_baseSet_trivializationAt F₁ E₁ x₀
  have h₂ : x₀ ∈ e₂.baseSet := mem_baseSet_trivializationAt F₂ E₂ x₀
  let A : M → F₁ →L[ℝ] F₂ := fun q =>
    (e₂.continuousLinearMapAt ℝ q).comp ((φ q).comp (e₁.symmL ℝ q))
  let f : M → F₁ := fun q => e₁.continuousLinearMapAt ℝ q (s q)
  have hframe (v : F₁) : ContMDiffAt I (I.prod 𝓘(ℝ, F₁)) ∞
      (fun q => (⟨q, e₁.symmL ℝ q v⟩ : TotalSpace F₁ E₁)) x₀ := by
    rw [e₁.contMDiffAt_section_iff h₁]
    apply (contMDiffAt_const (c := v)).congr_of_eventuallyEq
    filter_upwards [e₁.open_baseSet.mem_nhds h₁] with q hq
    rw [← e₁.continuousLinearMapAt_apply_of_mem ℝ hq]
    exact e₁.continuousLinearMapAt_symmL hq v
  have hA : ContMDiffAt I 𝓘(ℝ, F₁ →L[ℝ] F₂) ∞ A x₀ := by
    rw [contMDiffAt_clm_apply_iff]
    intro v
    have hv := hφ.contMDiffAt.comp x₀ (hframe v)
    change ContMDiffAt I (I.prod 𝓘(ℝ, F₂)) ∞
      (fun q => (⟨q, φ q (e₁.symmL ℝ q v)⟩ : TotalSpace F₂ E₂)) x₀ at hv
    rw [Bundle.contMDiffAt_section] at hv
    apply hv.congr_of_eventuallyEq
    filter_upwards [e₂.open_baseSet.mem_nhds h₂] with q hq
    exact e₂.continuousLinearMapAt_apply_of_mem ℝ hq _
  have hAf : ContMDiffAt I 𝓘(ℝ, F₂) ∞ (fun q => A q (f q)) x₀ := by
    rw [Bundle.contMDiffAt_section] at hs
    apply hs.congr_of_eventuallyEq
    filter_upwards [e₁.open_baseSet.mem_nhds h₁, e₂.open_baseSet.mem_nhds h₂] with q hq₁ hq₂
    change e₂.continuousLinearMapAt ℝ q (φ q (e₁.symmL ℝ q
      (e₁.continuousLinearMapAt ℝ q (s q)))) = _
    rw [e₁.symmL_continuousLinearMapAt hq₁]
    exact e₂.continuousLinearMapAt_apply_of_mem ℝ hq₂ _
  have hAi : Injective (A x₀) :=
    (LeftInverse.injective (e₂.symmL_continuousLinearMapAt h₂)).comp
      (hinj.comp (LeftInverse.injective (e₁.continuousLinearMapAt_symmL h₁)))
  have hf := contMDiffAt_of_injective_linear_family A f x₀ hA hAf hAi
  rw [Bundle.contMDiffAt_section]
  apply hf.congr_of_eventuallyEq
  filter_upwards [e₁.open_baseSet.mem_nhds h₁] with q hq
  exact (e₁.continuousLinearMapAt_apply_of_mem ℝ hq _).symm

end Bundle
end P026TruthAudit
