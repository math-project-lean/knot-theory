import KnotHolonomy.Dots.Development.GaugeGeometry.NativeConnection
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Normed.Module.ContinuousInverse

/-!
# Genuine smoothness of tangent-form sections from smooth evaluation

This module concerns the existing tangent and Hom bundles. Finite-dimensional
coefficient evaluation is used to prove actual bundle-section regularity,
rather than taking regularity of the desired connection output as data.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Bundle Manifold Set Filter Topology Function Module
namespace KnotHolonomy.Dots.Development.GaugeGeometry

section CoefficientRegularity
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {W F : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ W]
  {n : WithTop ℕ∞}

/-- A finite-dimensional linear-map coefficient field is genuinely C^n
exactly when every fixed-vector evaluation is C^n, on a manifold domain. -/
theorem contMDiffAt_clm_apply_iff {f : M → W →L[ℝ] F} {x : M} :
    ContMDiffAt I 𝓘(ℝ, W →L[ℝ] F) n f x ↔
      ∀ w, ContMDiffAt I 𝓘(ℝ, F) n (fun q => f q w) x := by
  constructor
  · intro hf w
    exact hf.clm_apply contMDiffAt_const
  · intro hf
    let d := finrank ℝ W
    have hd : d = finrank ℝ (Fin d → ℝ) := (finrank_fin_fun ℝ).symm
    let e₁ : W ≃L[ℝ] (Fin d → ℝ) := ContinuousLinearEquiv.ofFinrankEq hd
    let e₂ := (e₁.arrowCongr (1 : F ≃L[ℝ] F)).trans (ContinuousLinearEquiv.piRing (Fin d))
    rw [← id_comp f, ← e₂.symm_comp_self]
    exact e₂.symm.contDiff.comp_contMDiffAt (contMDiffAt_pi_space.mpr fun i => hf _)

/-- Global manifold regularity follows from the same finite-dimensional
pointwise evaluation criterion. -/
theorem contMDiff_clm_apply_iff {f : M → W →L[ℝ] F} :
    ContMDiff I 𝓘(ℝ, W →L[ℝ] F) n f ↔
      ∀ w, ContMDiff I 𝓘(ℝ, F) n (fun q => f q w) := by
  constructor
  · intro hf w x
    exact (contMDiffAt_clm_apply_iff.mp (hf x)) w
  · intro hf x
    exact contMDiffAt_clm_apply_iff.mpr (fun w => hf w x)

end CoefficientRegularity

section TrivialSections
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ V H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞}

/-- Actual C^n regularity of a trivial-bundle section is exactly regularity
of its actual vector-valued function. -/
theorem contMDiffAt_trivial_section_iff (σ : M → F) (x : M) :
    ContMDiffAt I (I.prod 𝓘(ℝ, F)) n
      (fun q => (⟨q, σ q⟩ : Bundle.TotalSpace F (Bundle.Trivial M F))) x ↔
      ContMDiffAt I 𝓘(ℝ, F) n σ x := by
  exact Bundle.contMDiffAt_section (IB := I) (E := Bundle.Trivial M F) x

theorem contMDiff_trivial_section_iff (σ : M → F) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) n
      (fun q => (⟨q, σ q⟩ : Bundle.TotalSpace F (Bundle.Trivial M F))) ↔
      ContMDiff I 𝓘(ℝ, F) n σ := by
  constructor
  · intro hs x
    exact (contMDiffAt_trivial_section_iff I F σ x).mp (hs x)
  · intro hs x
    exact (contMDiffAt_trivial_section_iff I F σ x).mpr (hs x)

end TrivialSections
section TangentEvaluation
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ V H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smoothness of genuine tangent-bundle evaluation implies smoothness of
the actual Hom(TM,F)-valued section. The implication is proved using local
tangent trivializations and finite-dimensional coefficient evaluation. -/
theorem tangentForm_section_contMDiff_of_evaluation
    (A : (x : M) → TangentSpace I x →L[ℝ] F)
    (hA : ContMDiff I.tangent 𝓘(ℝ, F) ∞
      (fun z : TangentBundle I M => A z.proj z.2)) :
    ContMDiff I (I.prod 𝓘(ℝ, V →L[ℝ] F)) ∞
      (fun x => (⟨x, A x⟩ : Bundle.TotalSpace (V →L[ℝ] F)
        (fun x : M => TangentSpace I x →L[ℝ] F))) := by
  intro x
  rw [Bundle.contMDiffAt_section]
  change ContMDiffAt I 𝓘(ℝ, V →L[ℝ] F) ∞
    (fun y => ContinuousLinearMap.inCoordinates V (TangentSpace I) F (Bundle.Trivial M F)
      x y x y (A y)) x
  apply contMDiffAt_clm_apply_iff.mpr
  intro w
  let e := trivializationAt V (TangentSpace I (M := M)) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt V (TangentSpace I) x
  have he : ContMDiffAt (I.prod 𝓘(ℝ, V)) I.tangent ∞
      e.toOpenPartialHomeomorph.symm (x, w) :=
    (e.contMDiffOn_symm (IB := I) (n := ∞)).contMDiffAt
      (e.open_target.mem_nhds (e.mem_target.mpr hx))
  have hframe := he.comp x (contMDiffAt_id.prodMk (contMDiffAt_const (c := w)))
  have hvalue := (hA _).comp x hframe
  apply hvalue.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.id_apply, Function.comp_apply, id_eq]
  change A y (e.symmL ℝ y w) = _
  rw [e.symmL_apply hy, ← e.mk_symm hy w]

omit [FiniteDimensional ℝ V] in
/-- The actual manifold derivative of a smooth vector-valued function has
smooth tangent-bundle evaluation, by the genuine tangent map and the canonical
model-space tangent-bundle diffeomorphism. -/
theorem mvfderiv_evaluation_contMDiff (σ : M → F)
    (hσ : ContMDiff I 𝓘(ℝ, F) ∞ σ) :
    ContMDiff I.tangent 𝓘(ℝ, F) ∞
      (fun z : TangentBundle I M => mvfderiv I σ z.proj z.2) := by
  exact (contMDiff_snd_tangentBundle_modelSpace F 𝓘(ℝ, F) (n := ∞)).comp
    (hσ.contMDiff_tangentMap (m := ∞) (by simp))

end TangentEvaluation
end KnotHolonomy.Dots.Development.GaugeGeometry
