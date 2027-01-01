import KnotHolonomy.ContractRevision20261024.NativeCovariantLocalization
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
Regularity of a genuine bilinear tangent-tensor section is detected by its
evaluation on actual smooth vector fields. Local frame germs are supplied
by smooth bumps; no global nonvanishing frame or smoothness of pointwise
trivializationAt choices is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Manifold Filter Function Module
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261024.NativeTensorSectionRegularity
open NativeCovariantLocalization

section FixedSpace
variable {E H M W F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem smoothAt_linearMap_of_evaluations {f : M → W →L[ℝ] F} {x : M}
    (hf : ∀ w, ContMDiffAt I 𝓘(ℝ, F) ∞ (fun q => f q w) x) :
    ContMDiffAt I 𝓘(ℝ, W →L[ℝ] F) ∞ f x := by
  let d := finrank ℝ W
  have hd : d = finrank ℝ (Fin d → ℝ) := (finrank_fin_fun ℝ).symm
  let e₁ : W ≃L[ℝ] (Fin d → ℝ) := ContinuousLinearEquiv.ofFinrankEq hd
  let e₂ := (e₁.arrowCongr (1 : F ≃L[ℝ] F)).trans (ContinuousLinearEquiv.piRing (Fin d))
  rw [← id_comp f, ← e₂.symm_comp_self]
  exact e₂.symm.contDiff.comp_contMDiffAt (contMDiffAt_pi_space.mpr fun i => hf _)
end FixedSpace

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

theorem exists_smooth_tangent_frame_germ (x : M) (u : E) :
    ∃ X : ∀ p : M, TangentSpace I p,
      ContMDiff I I.tangent ∞ (T% X) ∧
      ∀ᶠ p in 𝓝 x, X p = (trivializationAt E (TangentSpace I) x).symmL ℝ p u := by
  let e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
  obtain ⟨X, hX, hg⟩ := exists_smooth_section_extend_germ I (F := E) (e.symmL ℝ x u)
  refine ⟨X, hX, ?_⟩
  have hu : (e (⟨x, e.symmL ℝ x u⟩ : TangentBundle I M)).2 = u := by
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hx,
      e.continuousLinearMapAt_symmL hx]
  filter_upwards [hg, e.open_baseSet.mem_nhds hx] with p hp hpE
  rw [hp]
  change e.symm p ((e ⟨x, e.symmL ℝ x u⟩).2) = e.symmL ℝ p u
  rw [hu, e.symmL_apply hpE]

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem bilinear_coordinates_apply
    (B : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] V p)
    (x y : M)
    (hyT : y ∈ (trivializationAt E (TangentSpace I) x).baseSet)
    (hyV : y ∈ (trivializationAt F V x).baseSet) (u v : E) :
    ContinuousLinearMap.inCoordinates E (TangentSpace I) (E →L[ℝ] F)
      (fun p => TangentSpace I p →L[ℝ] V p) x y x y (B y) u v =
    (trivializationAt F V x).continuousLinearMapAt ℝ y
      (B y ((trivializationAt E (TangentSpace I) x).symmL ℝ y u)
        ((trivializationAt E (TangentSpace I) x).symmL ℝ y v)) := by
  let eh := trivializationAt (E →L[ℝ] F) (fun p => TangentSpace I p →L[ℝ] V p) x
  have hyh : y ∈ eh.baseSet := ⟨hyT, hyV⟩
  change (eh.continuousLinearMapAt ℝ y
    (B y ((trivializationAt E (TangentSpace I) x).symmL ℝ y u))) v = _
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ eh hyh]
  rfl

theorem bilinear_section_smooth_of_field_evaluations
    (B : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] V p)
    (hB : ∀ (X Y : ∀ q : M, TangentSpace I q),
      ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) →
      ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% (fun p => B p (X p) (Y p)))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] F)) ∞
      (fun p => (⟨p, B p⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] F)
        (fun q => TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] V q))) := by
  intro x
  rw [Bundle.contMDiffAt_section]
  change ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] F) ∞
    (fun y => ContinuousLinearMap.inCoordinates E (TangentSpace I) (E →L[ℝ] F)
      (fun p => TangentSpace I p →L[ℝ] V p) x y x y (B y)) x
  apply smoothAt_linearMap_of_evaluations
  intro u
  apply smoothAt_linearMap_of_evaluations
  intro v
  obtain ⟨X, hX, hgX⟩ := exists_smooth_tangent_frame_germ I x u
  obtain ⟨Y, hY, hgY⟩ := exists_smooth_tangent_frame_germ I x v
  have h := (Bundle.contMDiffAt_section (IB := I) x).mp (hB X Y hX hY x)
  apply h.congr_of_eventuallyEq
  filter_upwards [hgX, hgY,
    (trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x),
    (trivializationAt F V x).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt F V x)] with y hxy hyy hyT hyV
  rw [bilinear_coordinates_apply I B x y hyT hyV, ← hxy, ← hyy,
    Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hyV]

end KnotHolonomy.ContractRevision20261024.NativeTensorSectionRegularity
