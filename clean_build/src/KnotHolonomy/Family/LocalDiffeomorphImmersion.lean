import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Tactic

/-!
# A local diffeomorphism preserves strong immersion

The middle and target models are boundaryless. A genuine local diffeomorphism
provides both a partial inverse and a continuous linear equivalence between the
model vector spaces. Transporting the immersion's codomain chart by these maps,
and restricting its domain chart, constructs the actual strong immersion
witness for the composition. No derivative-injective converse or assumed
composition certificate is used. The circle/product and sphere models in the
boundary-torus application satisfy the boundaryless assumptions.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace KnotHolonomy.Family.LocalDiffeomorphImmersion
open Set Function Manifold
open scoped Topology Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E' E'' F : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' H'}
  {L : ModelWithCorners 𝕜 E'' H''}
  {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  [ChartedSpace H M] [ChartedSpace H' N] [ChartedSpace H'' P]

/-- A boundaryless model is an actual global diffeomorphism to its normed space. -/
def boundarylessModelDiffeomorph (I : ModelWithCorners 𝕜 E H) [I.Boundaryless] :
    Diffeomorph I 𝓘(𝕜, E) H E ∞ where
  toEquiv := I.toHomeomorph.toEquiv
  contMDiff_toFun := I.contMDiff
  contMDiff_invFun := by
    have h := I.contMDiffOn_symm (n := ∞)
    rw [I.range_eq_univ] at h
    exact contMDiffOn_univ.mp h

@[simp] theorem boundarylessModelDiffeomorph_apply (I : ModelWithCorners 𝕜 E H)
    [I.Boundaryless] (h : H) : boundarylessModelDiffeomorph I h = I h := rfl

@[simp] theorem boundarylessModelDiffeomorph_symm_apply (I : ModelWithCorners 𝕜 E H)
    [I.Boundaryless] (v : E) : (boundarylessModelDiffeomorph I).symm v = I.symm v := rfl

/-- Transport between two boundaryless model spaces, using an actual linear equivalence. -/
def modelTransport (J : ModelWithCorners 𝕜 E' H') (L : ModelWithCorners 𝕜 E'' H'')
    [J.Boundaryless] [L.Boundaryless] (e : E' ≃L[𝕜] E'') :
    Diffeomorph J L H' H'' ∞ :=
  (boundarylessModelDiffeomorph J).trans
    (e.toDiffeomorph.trans (boundarylessModelDiffeomorph L).symm)

@[simp] theorem modelTransport_apply [J.Boundaryless] [L.Boundaryless]
    (e : E' ≃L[𝕜] E'') (h : H') :
    modelTransport J L e h = L.symm (e (J h)) := rfl

theorem modelTransport_model [J.Boundaryless] [L.Boundaryless]
    (e : E' ≃L[𝕜] E'') (h : H') : L (modelTransport J L e h) = e (J h) := by
  rw [modelTransport_apply]
  exact L.right_inv (by rw [L.range_eq_univ]; exact mem_univ _)

/-- Left inverse with explicit partial-equivalence projections for reliable rewriting. -/
theorem partialDiffeomorph_left_inv (Φ : PartialDiffeomorph J L N P ∞)
    {y : N} (hy : y ∈ Φ.source) :
    Φ.symm.toPartialEquiv (Φ.toPartialEquiv y) = y := Φ.toPartialEquiv.left_inv hy

/-- The new actual codomain chart: local inverse, old chart, model transport. -/
def transportChart [J.Boundaryless] [L.Boundaryless]
    (Φ : PartialDiffeomorph J L N P ∞) (ψ : OpenPartialHomeomorph N H')
    (e : E' ≃L[𝕜] E'') : OpenPartialHomeomorph P H'' :=
  Φ.symm.toOpenPartialHomeomorph.trans
    (ψ.trans (modelTransport J L e).toHomeomorph.toOpenPartialHomeomorph)

theorem transportChart_extend_apply [J.Boundaryless] [L.Boundaryless]
    (Φ : PartialDiffeomorph J L N P ∞) (ψ : OpenPartialHomeomorph N H')
    (e : E' ≃L[𝕜] E'') (z : P) :
    (transportChart Φ ψ e).extend L z = e (J (ψ (Φ.symm z))) := by
  change L (modelTransport J L e (ψ (Φ.symm z))) = _
  exact modelTransport_model e _

/-- The transported chart is genuinely compatible with the target's smooth atlas. -/
theorem transportChart_mem_maximalAtlas [J.Boundaryless] [L.Boundaryless]
    [IsManifold L ∞ P] (Φ : PartialDiffeomorph J L N P ∞)
    (ψ : OpenPartialHomeomorph N H') (hψ : ψ ∈ IsManifold.maximalAtlas J ∞ N)
    (e : E' ≃L[𝕜] E'') :
    transportChart Φ ψ e ∈ IsManifold.maximalAtlas L ∞ P := by
  let T := modelTransport J L e
  apply (transportChart Φ ψ e).mem_maximalAtlas_of_contMDiffOn
  · intro z hz
    have hzΦ : z ∈ Φ.target := hz.1
    have hzψ : Φ.symm z ∈ ψ.source := hz.2.1
    have hΦ : ContMDiffAt L J ∞ Φ.symm z :=
      Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hzΦ)
    have hψ' : ContMDiffAt J J ∞ ψ (Φ.symm z) :=
      contMDiffAt_of_mem_maximalAtlas hψ hzψ
    have hT : ContMDiffAt J L ∞ T (ψ (Φ.symm z)) := T.contMDiffAt
    exact (hT.comp z (hψ'.comp z hΦ)).contMDiffWithinAt
  · intro z hz
    have hzψ : T.symm z ∈ ψ.target := hz.1.2
    have hzΦ : ψ.symm (T.symm z) ∈ Φ.source := hz.2
    have hT : ContMDiffAt L J ∞ T.symm z := T.symm.contMDiffAt
    have hψ' : ContMDiffAt J J ∞ ψ.symm (T.symm z) :=
      contMDiffAt_symm_of_mem_maximalAtlas hψ hzψ
    have hΦ : ContMDiffAt J L ∞ Φ (ψ.symm (T.symm z)) :=
      Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hzΦ)
    exact (hΦ.comp z (hψ'.comp z hT)).contMDiffWithinAt

/-- Preserve the strong immersion witness with the same explicit complement. -/
theorem immersionAtOfComplement_comp_localDiffeomorphAt [J.Boundaryless] [L.Boundaryless]
    [IsManifold L ∞ P] {f : M → N} {g : N → P} {x : M}
    (hf : IsImmersionAtOfComplement F I J ∞ f x)
    (hg : IsLocalDiffeomorphAt J L ∞ g (f x)) :
    IsImmersionAtOfComplement F I L ∞ (g ∘ f) x := by
  let e : E' ≃L[𝕜] E'' := hg.mfderivToContinuousLinearEquiv (by simp)
  obtain ⟨Φ, hΦx, heq⟩ := hg
  obtain ⟨s, hs, hsopen, hxs⟩ := mem_nhds_iff.mp
    (hf.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds hΦx))
  let d := hf.domChart.restr s
  let c := transportChart Φ hf.codChart e
  have hdsource : d.source = hf.domChart.source ∩ s := hf.domChart.restr_source' s hsopen
  have hxd : x ∈ d.source := by rw [hdsource]; exact ⟨hf.mem_domChart_source, hxs⟩
  have hdm : d ∈ IsManifold.maximalAtlas I ∞ M :=
    restr_mem_maximalAtlas (contDiffGroupoid ∞ I) hf.domChart_mem_maximalAtlas hsopen
  have hlocal : ImmersionAtProp F I J M N f d hf.codChart :=
    isLocalSourceTargetProperty_immersionAtProp.mono_source hsopen
      ⟨hf.equiv, hf.writtenInCharts⟩
  obtain ⟨e0, hnormal⟩ := hlocal
  have hsource : d.source ⊆ (g ∘ f) ⁻¹' c.source := by
    intro z hz
    rw [hdsource] at hz
    have hzΦ : f z ∈ Φ.source := hs hz.2
    have hzψ : f z ∈ hf.codChart.source := hf.source_subset_preimage_source hz.1
    change g (f z) ∈ Φ.target ∧
      Φ.symm (g (f z)) ∈ hf.codChart.source ∧
      hf.codChart (Φ.symm (g (f z))) ∈
        (modelTransport J L e).toHomeomorph.toOpenPartialHomeomorph.source
    rw [heq hzΦ, partialDiffeomorph_left_inv Φ hzΦ]
    exact ⟨Φ.toPartialEquiv.map_source hzΦ, hzψ, mem_univ _⟩
  apply IsImmersionAtOfComplement.mk_of_charts (e0.trans e) d c hxd (hsource hxd) hdm
    (transportChart_mem_maximalAtlas Φ hf.codChart hf.codChart_mem_maximalAtlas e) hsource
  intro u hu
  have hz : (d.extend I).symm u ∈ d.source := by
    have h := (d.extend I).map_target hu
    simpa only [OpenPartialHomeomorph.extend_source] using h
  have hzΦ : f ((d.extend I).symm u) ∈ Φ.source := hs ((hdsource ▸ hz).2)
  change (transportChart Φ hf.codChart e).extend L (g (f ((d.extend I).symm u))) =
    e (e0 (u, 0))
  rw [transportChart_extend_apply, heq hzΦ, partialDiffeomorph_left_inv Φ hzΦ]
  exact congrArg e (hnormal hu)

/-- An actual local diffeomorphism after an actual strong immersion is an immersion.
Boundaryless middle/target models cover the boundary-torus product/sphere use. -/
theorem immersionAt_comp_localDiffeomorphAt [J.Boundaryless] [L.Boundaryless]
    [IsManifold L ∞ P] {f : M → N} {g : N → P} {x : M}
    (hf : IsImmersionAt I J ∞ f x) (hg : IsLocalDiffeomorphAt J L ∞ g (f x)) :
    IsImmersionAt I L ∞ (g ∘ f) x := by
  obtain ⟨C, hC, hCspace, h⟩ := hf
  let _ := hC
  let _ := hCspace
  exact (immersionAtOfComplement_comp_localDiffeomorphAt h hg).isImmersionAt

/-- The same global complement works after local diffeomorphisms along the image. -/
theorem immersionOfComplement_comp_localDiffeomorphAt [J.Boundaryless] [L.Boundaryless]
    [IsManifold L ∞ P] {f : M → N} {g : N → P}
    (hf : IsImmersionOfComplement F I J ∞ f)
    (hg : ∀ x : M, IsLocalDiffeomorphAt J L ∞ g (f x)) :
    IsImmersionOfComplement F I L ∞ (g ∘ f) :=
  fun x => immersionAtOfComplement_comp_localDiffeomorphAt (hf x) (hg x)

/-- Global strong immersion follows without requiring `g` to be local-diffeomorphic
away from the image of `f`; the fixed complement is preserved. -/
theorem immersion_comp_localDiffeomorphAt [J.Boundaryless] [L.Boundaryless]
    [IsManifold L ∞ P] {f : M → N} {g : N → P}
    (hf : IsImmersion I J ∞ f)
    (hg : ∀ x : M, IsLocalDiffeomorphAt J L ∞ g (f x)) :
    IsImmersion I L ∞ (g ∘ f) := by
  obtain ⟨C, hC, hCspace, h⟩ := hf
  let _ := hC
  let _ := hCspace
  exact (immersionOfComplement_comp_localDiffeomorphAt h hg).isImmersion

end KnotHolonomy.Family.LocalDiffeomorphImmersion
