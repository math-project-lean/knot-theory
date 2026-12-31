import KnotHolonomy.Dots.Development.SphereIntegration.TubeLongitudeCover
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-! A genuine angular source lift and its exact pullback of the true-speed cone frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Dots.Development.SingularAnalysis

def tubeLongitudeCover (s : Circle) (q : ℝ × E2) : Source :=
  (DiagramReparametrization.angularCurve s q.1, q.2)

theorem tubeLongitudeCover_contMDiff (s : Circle) :
    ContMDiff 𝓘(ℝ, ℝ × E2) sourceModel ∞ (tubeLongitudeCover s) :=
  by
    have hf : ContMDiff 𝓘(ℝ, ℝ × E2) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × E2 → ℝ) := contDiff_fst.contMDiff
    have hn : ContMDiff 𝓘(ℝ, ℝ × E2) 𝓘(ℝ, E2) ∞ (Prod.snd : ℝ × E2 → E2) := contDiff_snd.contMDiff
    exact ((DiagramReparametrization.angularCurve_contMDiff s).comp hf).prodMk hn

/-- The actual derivative of the angular lift; its first coordinate is angle, not arclength. -/
theorem tubeLongitudeCover_mfderiv (s : Circle) (q : ℝ × E2)
    (u : ℝ × E2) :
    mfderiv 𝓘(ℝ, ℝ × E2) sourceModel (tubeLongitudeCover s) q ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm u) =
      (u.1 • DiagramReparametrization.angularDirection (tubeLongitudeCover s q).1, u.2) := by
  have hf : MDifferentiableAt 𝓘(ℝ, ℝ × E2) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × E2 → ℝ) q :=
    differentiableAt_fst.mdifferentiableAt
  have hn : MDifferentiableAt 𝓘(ℝ, ℝ × E2) 𝓘(ℝ, E2) (Prod.snd : ℝ × E2 → E2) q :=
    differentiableAt_snd.mdifferentiableAt
  have hc := ((DiagramReparametrization.angularCurve_contMDiff s).mdifferentiable (by simp) q.1).comp q hf
  change mfderiv 𝓘(ℝ, ℝ × E2) sourceModel
    (fun w => ((DiagramReparametrization.angularCurve s ∘ Prod.fst) w, Prod.snd w)) q
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm u) = _
  rw [mfderiv_prodMk hc hn]
  change (mfderiv 𝓘(ℝ, ℝ × E2) (𝓡 1) (DiagramReparametrization.angularCurve s ∘ Prod.fst) q ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm u),
    mfderiv 𝓘(ℝ, ℝ × E2) 𝓘(ℝ, E2) Prod.snd q ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm u)) = _
  rw [mfderiv_comp_apply q ((DiagramReparametrization.angularCurve_contMDiff s).mdifferentiable (by simp) q.1) hf]
  have hfst : mfderiv 𝓘(ℝ, ℝ × E2) 𝓘(ℝ, ℝ) Prod.fst q ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm u) = u.1 := by
    rw [mfderiv_eq_fderiv]
    simp only [fderiv_fst]
    rfl
  have hsnd : mfderiv 𝓘(ℝ, ℝ × E2) 𝓘(ℝ, E2) Prod.snd q ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm u) = u.2 := by
    rw [mfderiv_eq_fderiv]
    simp only [fderiv_snd]
    rfl
  rw [hfst, hsnd, tubeAngularCurve_mfderiv]
  rfl

/-- Pointwise invertibility is proved from the nonzero actual angular tangent and unchanged normal factor. -/
theorem tubeLongitudeCover_mfderiv_isInvertible (s : Circle) (q : ℝ × E2) :
    (mfderiv 𝓘(ℝ, ℝ × E2) sourceModel (tubeLongitudeCover s) q).IsInvertible := by
  have hi : Injective (mfderiv 𝓘(ℝ, ℝ × E2) sourceModel (tubeLongitudeCover s) q) := by
    intro u v huv
    have he (w : TangentSpace 𝓘(ℝ, ℝ × E2) q) :
        mfderiv 𝓘(ℝ, ℝ × E2) sourceModel (tubeLongitudeCover s) q w =
        (((NormedSpace.fromTangentSpace (𝕜 := ℝ) q) w).1 •
          DiagramReparametrization.angularDirection (tubeLongitudeCover s q).1,
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q) w).2) := by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using
        tubeLongitudeCover_mfderiv s q ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q) w)
    rw [he, he] at huv
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) q).injective
    apply Prod.ext
    · have h := congrArg (fun z => tubeLongitudeForm (tubeLongitudeCover s q).1 z.1) huv
      simpa only [map_smul, tubeLongitudeForm_angularDirection, smul_eq_mul, mul_one] using h
    · have h := congrArg (fun z : TangentSpace sourceModel (tubeLongitudeCover s q) => z.2) huv
      exact h
  let e := (LinearMap.linearEquivOfInjective
    (mfderiv 𝓘(ℝ, ℝ × E2) sourceModel (tubeLongitudeCover s) q).toLinearMap hi
    (by
      change finrank ℝ (ℝ × E2) = finrank ℝ (EuclideanSpace ℝ (Fin 1) × E2)
      simp)).toContinuousLinearEquiv
  exact ⟨e, rfl⟩

/-- The actual angular lift turns the longitudinal unit vector into inverse true speed, leaving normal cone vectors literal. -/
theorem tubeLongitudeCover_frame_pullback (K : Representative) (nu : ℝ) (s : Circle)
    (q : ℝ × E2) (i : Fin 3) :
    VectorField.mpullback 𝓘(ℝ, ℝ × E2) sourceModel (tubeLongitudeCover s)
      (fun x => tubeConeSourceFrame K nu x i) q =
      ![((tubeLongitudinalSpeed K (tubeLongitudeCover s q).1)⁻¹, (0 : E2)),
        (0, NormalCone.radialUnit q.2), (0, NormalCone.coneAngularUnit nu q.2)] i := by
  apply (tubeLongitudeCover_mfderiv_isInvertible s q).inverse_apply_eq.mpr
  change tubeConeSourceFrame K nu (tubeLongitudeCover s q) i =
    mfderiv 𝓘(ℝ, ℝ × E2) sourceModel (tubeLongitudeCover s) q
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm
        (![((tubeLongitudinalSpeed K (tubeLongitudeCover s q).1)⁻¹, (0 : E2)),
          (0, NormalCone.radialUnit q.2), (0, NormalCone.coneAngularUnit nu q.2)] i))
  rw [tubeLongitudeCover_mfderiv]
  fin_cases i <;> simp [tubeConeSourceFrame, tubeLongitudeCover]

end KnotHolonomy.Dots.Development.SphereIntegration
