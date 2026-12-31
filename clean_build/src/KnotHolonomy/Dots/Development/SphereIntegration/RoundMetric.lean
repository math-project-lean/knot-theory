import KnotHolonomy.Dots.Development.SphereIntegration.EuclideanMetric

/-! The actual round tangent pairing is defined by the genuine derivative of
the existing sphere inclusion into Euclidean E4. This adds no manifold or norm
instance; the chart Gram formula is proved using the actual manifold chain
rule and explicit vector-space tangent conversion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Module Manifold
open scoped InnerProductSpace Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType

local instance : Fact (finrank ℝ E4 = 3 + 1) := ⟨by simp [E4]⟩

/-- The actual derivative of the fixed sphere's inclusion into ambient E4. -/
def sphereAmbientTangent (p : S3) : TangentSpace (𝓡 3) p →L[ℝ] E4 :=
  mvfderiv (𝓡 3) (fun q : S3 => (q : E4)) p

theorem sphereAmbientTangent_injective (p : S3) : Injective (sphereAmbientTangent p) :=
  injective_mvfderiv_subtypeVal_sphere p

/-- The genuine induced round pairing, rather than the arbitrary model-chart
norm on Mathlib's tangent-space representation. -/
def sphereRoundInner (p : S3) (u v : TangentSpace (𝓡 3) p) : ℝ :=
  ⟪sphereAmbientTangent p u, sphereAmbientTangent p v⟫_ℝ

theorem sphereRoundInner_symm (p : S3) (u v : TangentSpace (𝓡 3) p) :
    sphereRoundInner p u v = sphereRoundInner p v u := real_inner_comm _ _

theorem sphereRoundInner_self_nonneg (p : S3) (u : TangentSpace (𝓡 3) p) :
    0 ≤ sphereRoundInner p u u := real_inner_self_nonneg

theorem sphereRoundInner_self_pos (p : S3) (u : TangentSpace (𝓡 3) p) (hu : u ≠ 0) :
    0 < sphereRoundInner p u u := by
  apply real_inner_self_pos.mpr
  intro h
  apply hu
  exact (sphereAmbientTangent_injective p) (h.trans (map_zero (sphereAmbientTangent p)).symm)

/-- The actual manifold tangent map followed by the actual sphere inclusion
has precisely the proved ordinary ambient derivative. -/
theorem sphereAmbientTangent_rotatedChart (p : S3) (x u : R3) :
    sphereAmbientTangent (rotatedChart p x)
      (mfderiv 𝓘(ℝ, R3) (𝓡 3) (rotatedChart p) x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)) =
      fderiv ℝ (rotatedAmbientMap p) x u := by
  have hc := mvfderiv_comp x
    ((contMDiff_coe_sphere (m := ∞) (n := 3)).mdifferentiable (by simp) (rotatedChart p x))
    ((rotatedChart_contMDiff p).mdifferentiable (by simp) x)
  change mvfderiv 𝓘(ℝ, R3) (rotatedAmbientMap p) x =
    (sphereAmbientTangent (rotatedChart p x)).comp
      (mfderiv 𝓘(ℝ, R3) (𝓡 3) (rotatedChart p) x) at hc
  have h := congrArg (fun L : TangentSpace 𝓘(ℝ, R3) x →L[ℝ] E4 =>
    L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)) hc
  rw [mvfderiv_eq_fderiv] at h
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] using h.symm

/-- The proved coordinate Gram identity is the pullback of the genuine round
metric on the actual tangent spaces, with their explicit tangent conversion. -/
theorem sphereRoundInner_rotatedChart (p : S3) (x u v : R3) :
    sphereRoundInner (rotatedChart p x)
      (mfderiv 𝓘(ℝ, R3) (𝓡 3) (rotatedChart p) x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u))
      (mfderiv 𝓘(ℝ, R3) (𝓡 3) (rotatedChart p) x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)) =
      (4 / (OrientedSphereChart.squaredRadius x + 4)) ^ 2 * ∑ i : Fin 3, u i * v i := by
  simp only [sphereRoundInner, sphereAmbientTangent_rotatedChart]
  exact rotatedChart_derivative_inner p x u v

end KnotHolonomy.Dots.Development.SphereIntegration
