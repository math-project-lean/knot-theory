import KnotHolonomy.Unknotting.SphereChart
import TauCeti.KnotTheory.SmoothCircle
import KnotHolonomy.Unknotting.PolynomialCrossing

/-!
# Genuine smooth knot representatives at the crossing endpoints

Immersions are transported through smooth open partial homeomorphisms by
explicitly transporting their chart normal forms. The standard planar circle
is obtained from Tau Ceti's actual great-circle embedding by stereographic
projection. A global polynomial diffeomorphism then gives every nonzero slice
of the crossing family, and the inverse sphere chart places it in the actual
three-sphere. No converse from injective differential to immersion is assumed.
-/

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff

namespace KnotHolonomy.Unknotting.EndpointEmbedding

section Transport
variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace E' N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E') ∞ N]

private def transportChart (e : OpenPartialHomeomorph M N) (L : E ≃L[ℝ] E')
    (φ : OpenPartialHomeomorph M E) : OpenPartialHomeomorph N E' :=
  (e.symm.trans φ).trans L.toHomeomorph.toOpenPartialHomeomorph

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem transportChart_mem (e : OpenPartialHomeomorph M N) (L : E ≃L[ℝ] E')
    (he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ e.symm e.target)
    {φ : OpenPartialHomeomorph M E}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) :
    transportChart e L φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E') ∞ N := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · exact L.contDiff.contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hφ).comp
        (he'.mono (fun _ hx => hx.1.1)) (fun _ hx => hx.1.2))
  · exact he.comp ((contMDiffOn_symm_of_mem_maximalAtlas hφ).comp
      L.symm.contDiff.contMDiff.contMDiffOn (fun _ hx => hx.2.1))
      (fun _ hx => hx.2.2)

/-- Transport an immersion through smooth coordinates on an open subset of its target. -/
theorem isImmersion_postcompose (e : OpenPartialHomeomorph M N) (L : E ≃L[ℝ] E')
    (he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ e.symm e.target)
    {f : Circle → M} (hf : Manifold.IsImmersion (𝓡 1) 𝓘(ℝ, E) ∞ f)
    (hsource : ∀ x, f x ∈ e.source) :
    Manifold.IsImmersion (𝓡 1) 𝓘(ℝ, E') ∞ (e ∘ f) := by
  apply Manifold.IsImmersionOfComplement.isImmersion (F := hf.complement)
  intro x
  let h := hf.isImmersionOfComplement_complement x
  let ψ := transportChart e L h.codChart
  apply Manifold.IsImmersionAtOfComplement.mk_of_charts (h.equiv.trans L)
    h.domChart ψ h.mem_domChart_source
  · change e (f x) ∈ (e.symm.trans h.codChart).source ∩ _
    exact ⟨⟨e.map_source (hsource x), by simpa [e.left_inv (hsource x)] using h.mem_codChart_source⟩,
      mem_univ _⟩
  · exact h.domChart_mem_maximalAtlas
  · exact transportChart_mem e L he he' h.codChart_mem_maximalAtlas
  · intro y hy
    exact ⟨⟨e.map_source (hsource y), by
      simpa [e.left_inv (hsource y)] using h.source_subset_preimage_source hy⟩, mem_univ _⟩
  · intro y hy
    have hh := congrArg L (h.writtenInCharts hy)
    simpa [ψ, transportChart, mfld_simps, Function.comp_def, e.left_inv (hsource _)] using hh

end Transport

open SphereChart
open scoped RealInnerProductSpace

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- The usual unit circle in the first coordinate plane of coordinate three-space. -/
def standardCircle (z : Circle) : R3 := ![(z : ℂ).re, (z : ℂ).im, 0]

private def complexToThree : ℂ →ₗᵢ[ℝ] E3 where
  toLinearMap := Complex.reLm.smulRight (EuclideanSpace.single 0 1) +
    Complex.imLm.smulRight (EuclideanSpace.single 1 1)
  norm_map' z := by
    simp only [LinearMap.add_apply, LinearMap.smulRight_apply, Complex.reLm_coe, Complex.imLm_coe]
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [norm_smul, inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left]
    ring

private def poleCoordinates : (ℝ ∙ (northPole : E4))ᗮ ≃ₗᵢ[ℝ] E3 :=
  (OrthonormalBasis.fromOrthogonalSpanSingleton 3 (ne_zero_of_mem_unit_sphere northPole)).repr

private def equatorialPlane : ℂ →ₗᵢ[ℝ] E4 :=
  (ℝ ∙ (northPole : E4))ᗮ.subtypeₗᵢ.comp
    (poleCoordinates.symm.toLinearIsometry.comp complexToThree)

private theorem equatorialPlane_orthogonal (z : ℂ) :
    inner ℝ (northPole : E4) (equatorialPlane z) = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp (poleCoordinates.symm (complexToThree z)).2

private def equator : TauCeti.SmoothCircleEmbedding (𝓡 3) S3 :=
  TauCeti.SmoothCircleEmbedding.greatCircle equatorialPlane

private theorem equator_ne_pole (z : Circle) : equator z ≠ northPole := by
  intro hz
  have h := equatorialPlane_orthogonal (z : ℂ)
  have heq : equatorialPlane (z : ℂ) = (northPole : E4) := by
    simpa [equator, TauCeti.SmoothCircleEmbedding.coe_greatCircle_apply] using congrArg Subtype.val hz
  rw [heq] at h
  have hn : ‖(northPole : E4)‖ = 1 := norm_eq_of_mem_sphere northPole
  simp [hn] at h

private def halfCoordinates : E3 ≃L[ℝ] R3 where
  toFun x := (1 / 2 : ℝ) • euclideanCoordinates.symm x
  invFun x := euclideanCoordinates ((2 : ℝ) • x)
  map_add' x y := by simp [smul_add]
  map_smul' c x := by simp [smul_smul, mul_comm]
  left_inv x := by
    simp only [map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_smul]
    norm_num
  right_inv x := by simp [smul_smul]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def projection : OpenPartialHomeomorph S3 R3 :=
  (stereographic' 3 northPole).trans halfCoordinates.toHomeomorph.toOpenPartialHomeomorph

private theorem stereo_mem :
    stereographic' 3 northPole ∈ IsManifold.maximalAtlas (𝓡 3) ∞ S3 :=
  IsManifold.subset_maximalAtlas ⟨northPole, rfl⟩

private theorem projection_contMDiffOn :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, R3) ∞ projection projection.source :=
  halfCoordinates.contDiff.contMDiff.comp_contMDiffOn
    ((contMDiffOn_of_mem_maximalAtlas stereo_mem).mono (fun _ hx => hx.1))

private theorem projection_symm_contMDiffOn :
    ContMDiffOn 𝓘(ℝ, R3) (𝓡 3) ∞ projection.symm projection.target :=
  (contMDiffOn_symm_of_mem_maximalAtlas stereo_mem).comp
    halfCoordinates.symm.contDiff.contMDiff.contMDiffOn (fun _ _ => by simp)

private theorem equator_mem_projection_source (z : Circle) : equator z ∈ projection.source := by
  exact ⟨by simpa using equator_ne_pole z, mem_univ _⟩

private theorem stereographic_equator (z : Circle) :
    stereographic' 3 northPole (equator z) = (2 : ℝ) • complexToThree (z : ℂ) := by
  change poleCoordinates (stereoToFun (northPole : E4) (equatorialPlane (z : ℂ))) = _
  rw [stereoToFun_apply]
  have hp : (ℝ ∙ (northPole : E4))ᗮ.orthogonalProjectionOnto (equatorialPlane (z : ℂ)) =
      poleCoordinates.symm (complexToThree (z : ℂ)) :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _
  rw [hp]
  simp [innerSL_apply_apply, equatorialPlane_orthogonal]

private theorem projection_equator (z : Circle) : projection (equator z) = standardCircle z := by
  change halfCoordinates (stereographic' 3 northPole (equator z)) = _
  rw [stereographic_equator]
  change (1 / 2 : ℝ) • euclideanCoordinates.symm ((2 : ℝ) • complexToThree (z : ℂ)) = _
  simp only [map_smul, smul_smul]
  norm_num
  ext i
  change (complexToThree (z : ℂ)).ofLp i = standardCircle z i
  fin_cases i <;> simp [standardCircle, complexToThree]

/-- The standard planar circle is a genuine immersion, by stereographic transport of a great circle. -/
theorem standardCircle_isImmersion : Manifold.IsImmersion (𝓡 1) 𝓘(ℝ, R3) ∞ standardCircle := by
  have h := isImmersion_postcompose projection halfCoordinates projection_contMDiffOn
    projection_symm_contMDiffOn equator.isImmersion equator_mem_projection_source
  have heq : projection ∘ equator = standardCircle := funext projection_equator
  rwa [heq] at h

/-- A polynomial ambient diffeomorphism carrying the standard circle to a nonzero slice. -/
def polynomialDiffeomorph (h : ℝ) (hh : h ≠ 0) : R3 ≃ₘ[ℝ] R3 where
  toEquiv :=
    { toFun := fun x => ![2 * x 0 * x 1 + x 2, x 1, h * x 0]
      invFun := fun x => ![x 2 / h, x 1, x 0 - 2 * (x 2 / h) * x 1]
      left_inv := by
        intro x
        ext i
        fin_cases i <;> simp [hh]
      right_inv := by
        intro x
        ext i
        fin_cases i
        · simp
        · rfl
        · change h * (x 2 / h) = x 2
          field_simp }
  contMDiff_toFun := by
    apply ContDiff.contMDiff
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> dsimp <;> fun_prop
  contMDiff_invFun := by
    apply ContDiff.contMDiff
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> dsimp <;> fun_prop

/-- Every nonzero-height polynomial slice satisfies the actual chart normal-form definition of immersion. -/
theorem family_isImmersion {h : ℝ} (hh : h ≠ 0) :
    Manifold.IsImmersion (𝓡 1) 𝓘(ℝ, R3) ∞ (PolynomialCrossing.family h) := by
  have hf := standardCircle_isImmersion.comp_diffeomorph (polynomialDiffeomorph h hh)
  convert hf using 1
  funext z
  change PolynomialCrossing.family h z =
    ![2 * standardCircle z 0 * standardCircle z 1 + standardCircle z 2,
      standardCircle z 1, h * standardCircle z 0]
  ext i
  fin_cases i <;> simp [standardCircle, PolynomialCrossing.family]

private def inclusionChart : OpenPartialHomeomorph R3 S3 :=
  euclideanCoordinates.toHomeomorph.toOpenPartialHomeomorph.trans
    (stereographic' 3 northPole).symm

private theorem inclusionChart_contMDiffOn :
    ContMDiffOn 𝓘(ℝ, R3) (𝓡 3) ∞ inclusionChart inclusionChart.source := by
  exact embedding.contMDiff.contMDiffOn

private theorem inclusionChart_symm_contMDiffOn :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, R3) ∞ inclusionChart.symm inclusionChart.target :=
  euclideanCoordinates.symm.contDiff.contMDiff.comp_contMDiffOn
    ((contMDiffOn_of_mem_maximalAtlas stereo_mem).mono (fun _ hx => hx.1))

/-- Transport any genuine three-space immersion through the fixed sphere chart. -/
theorem embedding_comp_isImmersion {f : Circle → R3}
    (hf : Manifold.IsImmersion (𝓡 1) 𝓘(ℝ, R3) ∞ f) :
    Manifold.IsImmersion (𝓡 1) (𝓡 3) ∞ (embedding ∘ f) := by
  exact isImmersion_postcompose inclusionChart euclideanCoordinates
    inclusionChart_contMDiffOn inclusionChart_symm_contMDiffOn hf (fun _ => by simp [inclusionChart])

/-- A nonzero polynomial slice gives an actual smooth knot representative in `S³`. -/
def endpoint (h : ℝ) (hh : h ≠ 0) : TauCeti.SmoothCircleEmbedding (𝓡 3) S3 :=
  .ofIsSmoothEmbedding (embedding ∘ PolynomialCrossing.family h)
    ⟨embedding_comp_isImmersion (family_isImmersion hh),
      embedding.isEmbedding.comp (PolynomialCrossing.family_isClosedEmbedding hh).isEmbedding⟩

@[simp] theorem endpoint_apply (h : ℝ) (hh : h ≠ 0) (z : Circle) :
    endpoint h hh z = embedding (PolynomialCrossing.family h z) := rfl
end KnotHolonomy.Unknotting.EndpointEmbedding





