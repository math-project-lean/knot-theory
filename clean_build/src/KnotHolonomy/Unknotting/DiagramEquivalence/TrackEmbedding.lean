import KnotHolonomy.Unknotting.DiagramEquivalence.CurveImmersion
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Genuine closed smooth tracks of parameterized circle embeddings

Compactness of the circle makes a continuous time-preserving track a closed embedding
once every slice is injective. Injective slice differentials give actual immersion charts
for the track by the finite-dimensional inverse-function theorem.
-/

noncomputable section

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

namespace KnotHolonomy.Unknotting.DiagramEquivalence

/-- A continuous family of injective maps from a compact space has a closed embedded track. -/
theorem isClosedEmbedding_parameterTrack
    {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] {F : P × X → Y}
    (hF : Continuous F) (hinj : ∀ p, Injective (fun x ↦ F (p, x))) :
    IsClosedEmbedding (fun z : P × X ↦ (z.1, F z)) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_fst.prodMk hF) ?_ ?_
  · rintro ⟨p, x⟩ ⟨q, y⟩ heq
    have hpq : p = q := congrArg Prod.fst heq
    subst q
    exact Prod.ext rfl (hinj p (congrArg Prod.snd heq))
  · intro C hC
    let S : Set ((P × Y) × X) :=
      {q | (q.1.1, q.2) ∈ C ∧ F (q.1.1, q.2) = q.1.2}
    have hS : IsClosed S :=
      (hC.preimage (continuous_fst.fst.prodMk continuous_snd)).inter
        (isClosed_eq (hF.comp (continuous_fst.fst.prodMk continuous_snd)) continuous_fst.snd)
    have himage : (fun z : P × X ↦ (z.1, F z)) '' C = Prod.fst '' S := by
      ext q
      constructor
      · rintro ⟨⟨p, x⟩, hx, rfl⟩
        exact ⟨((p, F (p, x)), x), ⟨hx, rfl⟩, rfl⟩
      · rintro ⟨⟨⟨p, y⟩, x⟩, ⟨hx, hFxy⟩, rfl⟩
        exact ⟨(p, x), hx, Prod.ext rfl hFxy⟩
    rw [himage]
    exact isClosedMap_fst_of_compactSpace S hS

section Normed

variable {P A E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- An injective slice differential supplies the actual immersion normal form of the
parameter-preserving coordinate track. -/
theorem parameterTrack_isImmersionAt_of_injective_slice_fderiv
    {g : P × A → E} (hg : ContDiff ℝ ∞ g) (p : P) (a : A)
    (hbase : Injective (fderiv ℝ (fun u ↦ g (p, u)) a)) :
    Manifold.IsImmersionAt 𝓘(ℝ, P × A) 𝓘(ℝ, P × E) ∞
      (fun z : P × A ↦ (z.1, g z)) (p, a) := by
  have hslice : fderiv ℝ (fun u ↦ g (p, u)) a =
      (fderiv ℝ g (p, a)).comp (ContinuousLinearMap.inr ℝ P A) :=
    ((hg.differentiable (by simp) (p, a)).hasFDerivAt.comp a
      ((hasFDerivAt_const p a).prodMk (hasFDerivAt_id a))).fderiv
  let D := (fderiv ℝ g (p, a)).comp (ContinuousLinearMap.inr ℝ P A)
  have hD : Injective D := by simpa only [D, ← hslice] using hbase
  have hder : fderiv ℝ (fun z : P × A ↦ (z.1, g z)) (p, a) =
      (ContinuousLinearMap.fst ℝ P A).prod (fderiv ℝ g (p, a)) :=
    (hasFDerivAt_fst.prodMk (hg.differentiable (by simp) (p, a)).hasFDerivAt).fderiv
  apply isImmersionAt_of_injective_fderiv (contDiff_fst.prodMk hg) (p, a)
  rw [hder]
  rintro ⟨q, u⟩ ⟨r, w⟩ heq
  have hqr : q = r := congrArg Prod.fst heq
  subst r
  have heq' := congrArg Prod.snd heq
  change fderiv ℝ g (p, a) (q, u) = fderiv ℝ g (p, a) (q, w) at heq'
  have heq'' : fderiv ℝ g (p, a) (q, 0) + D u =
      fderiv ℝ g (p, a) (q, 0) + D w := by
    simpa only [D, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ← map_add, Prod.mk_add_mk, add_zero, zero_add] using heq'
  exact Prod.ext rfl (hD (add_left_cancel heq''))

end Normed

section Circle

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Every jointly smooth family of genuine circle embeddings has a genuine smooth
parameter-preserving track embedding. -/
theorem isSmoothEmbedding_circle_parameterTrack
    {F : P × Circle → E}
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, E) ∞ F)
    (hemb : ∀ p, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (fun x ↦ F (p, x))) :
    Manifold.IsSmoothEmbedding (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, P × E) ∞
      (fun z : P × Circle ↦ (z.1, F z)) := by
  refine ⟨?_, (isClosedEmbedding_parameterTrack hF.continuous
    (fun p ↦ (hemb p).isEmbedding.injective)).isEmbedding⟩
  apply TauCeti.isImmersion_iff_forall_isImmersionAt.mpr
  rintro ⟨p, x⟩
  let A := EuclideanSpace ℝ (Fin 1)
  have hProd : IsManifold (𝓘(ℝ, P).prod (𝓡 1)) ∞ (P × Circle) := inferInstance
  let _ : ChartedSpace (P × A) (P × Circle) :=
    inferInstanceAs (ChartedSpace (ModelProd P A) (P × Circle))
  let _ : IsManifold 𝓘(ℝ, P × A) ∞ (P × Circle) := by
    simpa only [modelWithCornersSelf_prod] using hProd
  let c : OpenPartialHomeomorph Circle A := chartAt A x
  let d : OpenPartialHomeomorph (P × Circle) (P × A) :=
    (OpenPartialHomeomorph.refl P).prod c
  have hx : x ∈ c.source := mem_chart_source A x
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hct : c.target = univ := by
    change (stereographic' (E := ℂ) 1 (-x)).target = univ
    exact stereographic'_target _
  have hcs : ContMDiff (𝓡 1) (𝓡 1) ∞ c.symm := by
    rw [← contMDiffOn_univ, ← hct]
    exact contMDiffOn_chart_symm
  let g : P × A → E := fun z ↦ F (z.1, c.symm z.2)
  have hg : ContDiff ℝ ∞ g := by
    have hm : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, A)) 𝓘(ℝ, E) ∞ g :=
      hF.comp (contMDiff_fst.prodMk (hcs.comp contMDiff_snd))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hm
    exact hm.contDiff
  have hgbase : Injective (fderiv ℝ (fun u ↦ g (p, u)) (c x)) := by
    have hci : IsDiffImmersionAt (𝓡 1) (𝓡 1) c.symm (c x) :=
      IsDiffImmersionAt.of_injective_of_finiteDimensional
        ((mdifferentiable_chart (I := 𝓡 1) x).symm.mfderiv_injective (c.map_source hx))
    have hb := (hemb p).isImmersion.isDiffImmersionAt (by simp) (c.symm (c x))
    have hd := hb.comp hci
    intro u w huw
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c x)).symm.injective
    apply hd.mfderiv_injective
    simpa only [g, Function.comp_def, mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using
      congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g (p, c x))).symm huw
  have hdAtlas : d ∈ IsManifold.maximalAtlas 𝓘(ℝ, P × A) ∞ (P × Circle) := by
    exact IsManifold.chart_mem_maximalAtlas (p, x)
  have hpd : (p, x) ∈ d.source := by simpa [d] using hx
  have hcTrack : Manifold.IsImmersionAt 𝓘(ℝ, P × A) 𝓘(ℝ, P × E) ∞
      ((fun z : P × Circle ↦ (z.1, F z)) ∘ d.symm) (d (p, x)) := by
    change Manifold.IsImmersionAt 𝓘(ℝ, P × A) 𝓘(ℝ, P × E) ∞
      (fun z : P × A ↦ (z.1, g z)) (p, c x)
    exact parameterTrack_isImmersionAt_of_injective_slice_fderiv hg p (c x) hgbase
  have htrack := isImmersionAt_of_source_chart d hdAtlas hpd hcTrack
  simpa only [modelWithCornersSelf_prod] using htrack

/-- The actual bundled smooth track, with no track-embedding witness among the inputs. -/
def circleParameterTrackEmbedding
    (F : P × Circle → E)
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, E) ∞ F)
    (hemb : ∀ p, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (fun x ↦ F (p, x))) :
    TauCeti.SmoothEmbedding (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, P × E) ∞ (P × Circle) (P × E) :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (fun z ↦ (z.1, F z))
    (isSmoothEmbedding_circle_parameterTrack hF hemb)

@[simp]
theorem circleParameterTrackEmbedding_apply
    (F : P × Circle → E)
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, E) ∞ F)
    (hemb : ∀ p, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (fun x ↦ F (p, x)))
    (z : P × Circle) : circleParameterTrackEmbedding F hF hemb z = (z.1, F z) := rfl

theorem isClosed_range_circleParameterTrackEmbedding
    (F : P × Circle → E)
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, E) ∞ F)
    (hemb : ∀ p, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (fun x ↦ F (p, x))) :
    IsClosed (range (circleParameterTrackEmbedding F hF hemb)) :=
  (isClosedEmbedding_parameterTrack hF.continuous (fun p ↦ (hemb p).isEmbedding.injective)).isClosed_range

end Circle

end KnotHolonomy.Unknotting.DiagramEquivalence

