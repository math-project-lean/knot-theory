import Mathlib.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# A smooth Euclidean chart in the three-sphere

This file bundles the inverse of Mathlib's stereographic chart as an actual
smooth embedding. The domain uses the ordinary function-space coordinates
`Fin 3 → ℝ`, so polynomial crossing families can be transported to `S³`.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace KnotHolonomy.Unknotting.SphereChart

abbrev R3 := Fin 3 → ℝ
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev S3 := Metric.sphere (0 : E4) 1

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Change from ordinary coordinate functions to Euclidean normed coordinates. -/
def euclideanCoordinates : R3 ≃L[ℝ] E3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm

/-- Inverse stereographic coordinates with arbitrary omitted pole. -/
def chartMap (pole : S3) (x : R3) : S3 :=
  (stereographic' 3 pole).symm (euclideanCoordinates x)

private theorem chartMap_mem_source (pole : S3) (x : R3) :
    chartMap pole x ∈ (stereographic' 3 pole).source :=
  (stereographic' 3 pole).map_target (by simp)

private theorem chart_mem_maximalAtlas (pole : S3) :
    stereographic' 3 pole ∈ IsManifold.maximalAtlas (𝓡 3) ∞ S3 := by
  apply IsManifold.subset_maximalAtlas
  exact ⟨pole, rfl⟩

/-- In stereographic coordinates the map is a linear isomorphism, hence an immersion. -/
theorem chartMap_isImmersion (pole : S3) :
    Manifold.IsImmersion 𝓘(ℝ, R3) (𝓡 3) ∞ (chartMap pole) := by
  apply Manifold.IsImmersionOfComplement.isImmersion (F := PUnit.{1})
  intro x
  apply Manifold.IsImmersionAtOfComplement.mk_of_charts
    ((ContinuousLinearEquiv.prodUnique ℝ R3 PUnit.{1}).trans euclideanCoordinates)
    (chartAt R3 x) (stereographic' 3 pole)
    (mem_chart_source R3 x) (chartMap_mem_source pole x)
    (IsManifold.chart_mem_maximalAtlas x) (chart_mem_maximalAtlas pole)
  · intro y _
    exact chartMap_mem_source pole y
  · intro y _
    simp [chartMap, chartAt_self_eq, mfld_simps,
      (stereographic' 3 pole).right_inv (by simp : euclideanCoordinates y ∈ _)]

/-- The inverse chart is a topological embedding on all of `ℝ³`. -/
theorem chartMap_isEmbedding (pole : S3) : IsEmbedding (chartMap pole) := by
  exact ((stereographic' 3 pole).symm.isOpenEmbedding (by simp)).isEmbedding.comp
    euclideanCoordinates.toHomeomorph.isEmbedding

/-- The inverse stereographic chart, bundled as a smooth embedding of `ℝ³` into `S³`. -/
def embeddingAt (pole : S3) : TauCeti.SmoothEmbedding 𝓘(ℝ, R3) (𝓡 3) ∞ R3 S3 :=
  .ofIsSmoothEmbedding (chartMap pole)
    ⟨chartMap_isImmersion pole, chartMap_isEmbedding pole⟩

@[simp] theorem embeddingAt_apply (pole : S3) (x : R3) :
    embeddingAt pole x = chartMap pole x := rfl

/-- The ambient Euclidean realization of an inverse stereographic chart. -/
def ambientMap (pole : S3) (x : R3) : E4 := embeddingAt pole x

/-- Inverse stereographic coordinates are smooth as a map into ambient `ℝ⁴`. -/
theorem ambientMap_contDiff (pole : S3) : ContDiff ℝ ∞ (ambientMap pole) := by
  exact (contMDiff_coe_sphere.comp (embeddingAt pole).contMDiff).contDiff

/-- Its ordinary Fréchet derivative is injective at every point. -/
theorem ambientMap_fderiv_injective (pole : S3) (x : R3) :
    Injective (fderiv ℝ (ambientMap pole) x) := by
  have h : Injective (mvfderiv 𝓘(ℝ, R3) (ambientMap pole) x) := by
    change Injective (mvfderiv 𝓘(ℝ, R3)
      ((Subtype.val : S3 → E4) ∘ (embeddingAt pole)) x)
    rw [mvfderiv_comp x
      ((contMDiff_coe_sphere (m := ∞) (embeddingAt pole x)).mdifferentiableAt (by simp))
      (((embeddingAt pole).contMDiff x).mdifferentiableAt (by simp))]
    exact (injective_mvfderiv_subtypeVal_sphere (embeddingAt pole x)).comp
      ((embeddingAt pole).isImmersion.mfderiv_injective (by simp) x)
  rw [mvfderiv_eq_fderiv] at h
  intro a b hab
  have ht := h (a₁ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm a)
    (a₂ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm b) (by simpa using hab)
  exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.injective ht

/-- Any linearly independent family of crossing directions stays independent in ambient `ℝ⁴`. -/
theorem ambientMap_fderiv_linearIndependent {ι : Type*} (pole : S3) (x : R3)
    {v : ι → R3} (hv : LinearIndependent ℝ v) :
    LinearIndependent ℝ (fun i => fderiv ℝ (ambientMap pole) x (v i)) := by
  exact hv.map' (fderiv ℝ (ambientMap pole) x).toLinearMap
    (LinearMap.ker_eq_bot.mpr (ambientMap_fderiv_injective pole x))
/-- The omitted pole can be chosen explicitly as the first unit coordinate vector. -/
def northPole : S3 := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- A fixed smooth embedding of coordinate `ℝ³` into the actual unit three-sphere. -/
def embedding : TauCeti.SmoothEmbedding 𝓘(ℝ, R3) (𝓡 3) ∞ R3 S3 :=
  embeddingAt northPole

end KnotHolonomy.Unknotting.SphereChart

