import KnotHolonomy.Dots.Development.SphereIntegration.TubeArclengthSpatialChart

/-! Exact differential of the inverse arclength chart and native coefficient differentiation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Unknotting.DiagramEquivalence

theorem tubeArclengthSourceParam_mfderiv (K : Representative) (c : Circle) (q : ℝ × E2)
    (u : ℝ × E2) :
    mfderiv 𝓘(ℝ, ℝ × E2) sourceModel (tubeArclengthSourceParam K c) q
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm u) =
      (u.1 • ((tubeLongitudinalSpeed K ((tubeArclengthChart K c).symm q.1))⁻¹ •
        DiagramReparametrization.angularDirection ((tubeArclengthChart K c).symm q.1)), u.2) := by
  have hf : MDifferentiableAt 𝓘(ℝ, ℝ × E2) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × E2 → ℝ) q :=
    differentiableAt_fst.mdifferentiableAt
  have hn : MDifferentiableAt 𝓘(ℝ, ℝ × E2) 𝓘(ℝ, E2) (Prod.snd : ℝ × E2 → E2) q :=
    differentiableAt_snd.mdifferentiableAt
  have hi := (tubeArclengthChart_symm_contMDiff K c).mdifferentiable (by simp) q.1
  have hc := hi.comp q hf
  change mfderiv 𝓘(ℝ, ℝ × E2) sourceModel
    (fun w => (((tubeArclengthChart K c).symm ∘ Prod.fst) w, Prod.snd w)) q
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm u) = _
  rw [mfderiv_prodMk hc hn]
  change (mfderiv 𝓘(ℝ, ℝ × E2) (𝓡 1) ((tubeArclengthChart K c).symm ∘ Prod.fst) q
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm u),
    mfderiv 𝓘(ℝ, ℝ × E2) 𝓘(ℝ, E2) Prod.snd q
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm u)) = _
  rw [mfderiv_comp_apply q hi hf]
  have hfst : mfderiv 𝓘(ℝ, ℝ × E2) 𝓘(ℝ, ℝ) Prod.fst q
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm u) = u.1 := by
    rw [mfderiv_eq_fderiv]
    simp only [fderiv_fst]
    rfl
  have hsnd : mfderiv 𝓘(ℝ, ℝ × E2) 𝓘(ℝ, E2) Prod.snd q
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm u) = u.2 := by
    rw [mfderiv_eq_fderiv]
    simp only [fderiv_snd]
    rfl
  rw [hfst, hsnd]
  apply Prod.ext
  · calc
      _ = mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (tubeArclengthChart K c).symm q.1 (u.1 • (1 : ℝ)) := by simp
      _ = u.1 • mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (tubeArclengthChart K c).symm q.1 1 := map_smul _ _ _
      _ = _ := by rw [tubeArclengthChart_symm_mfderiv_one]
  · rfl

theorem tubeArclengthSourceParam_frame (K : Representative) (c : Circle) (q : ℝ × E2) (i : Fin 3) :
    mfderiv 𝓘(ℝ, ℝ × E2) sourceModel (tubeArclengthSourceParam K c) q
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm
        (![((1 : ℝ), (0 : E2)), (0, EuclideanSpace.single 0 1), (0, EuclideanSpace.single 1 1)] i)) =
      tubeCartesianSourceFrame K (tubeArclengthSourceParam K c q) i := by
  rw [tubeArclengthSourceParam_mfderiv]
  fin_cases i <;> simp [tubeCartesianSourceFrame, tubeArclengthSourceParam]

/-- Actual inverse-chart differential from ordinary Spatial coordinate vectors to genuine native fields. -/
theorem tubeArclengthSpatialChart_symm_frame (K : Representative) (c : Circle)
    (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) sourceModel (tubeArclengthSpatialChart K c).symm v
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) v).symm (EuclideanSpace.single i 1)) =
      tubeCartesianSourceFrame K ((tubeArclengthSpatialChart K c).symm v) i := by
  have hi := (arclengthSpatialCoordinates.symm.differentiableAt (x := v)).mdifferentiableAt
  have hp := (tubeArclengthSourceParam_contMDiff K c).mdifferentiable (by simp)
    (arclengthSpatialCoordinates.symm v)
  have h := mfderiv_comp_apply v hp hi
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) v).symm (EuclideanSpace.single i 1))
  rw [mfderiv_eq_fderiv, arclengthSpatialCoordinates.symm.fderiv] at h
  have hb : arclengthSpatialCoordinates.symm (EuclideanSpace.single i 1) =
      ![((1 : ℝ), (0 : E2)), (0, EuclideanSpace.single 0 1), (0, EuclideanSpace.single 1 1)] i := by
    apply arclengthSpatialCoordinates.injective
    rw [ContinuousLinearEquiv.apply_symm_apply, arclengthSpatialCoordinates_basis]
  change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) sourceModel (tubeArclengthSpatialChart K c).symm v
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) v).symm (EuclideanSpace.single i 1)) =
    mfderiv 𝓘(ℝ, ℝ × E2) sourceModel (tubeArclengthSourceParam K c) (arclengthSpatialCoordinates.symm v)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (arclengthSpatialCoordinates.symm v)).symm
        (arclengthSpatialCoordinates.symm (EuclideanSpace.single i 1))) at h
  rw [hb, tubeArclengthSourceParam_frame] at h
  exact h

/-- Literal ordinary coordinate differentiation equals differentiation along the true native unit frame. -/
theorem tubeArclengthSpatialChart_fderiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : Representative) (c : Circle) (f : Source → V) (v : EuclideanSpace ℝ (Fin 3))
    (hf : MDifferentiableAt sourceModel 𝓘(ℝ, V) f ((tubeArclengthSpatialChart K c).symm v)) (i : Fin 3) :
    fderiv ℝ (f ∘ (tubeArclengthSpatialChart K c).symm) v (EuclideanSpace.single i 1) =
      mvfderiv sourceModel f ((tubeArclengthSpatialChart K c).symm v)
        (tubeCartesianSourceFrame K ((tubeArclengthSpatialChart K c).symm v) i) := by
  have h := mvfderiv_comp_apply v hf
    ((tubeArclengthSpatialChart_symm_contMDiff K c).mdifferentiable (by simp) v)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) v).symm (EuclideanSpace.single i 1))
  rw [tubeArclengthSpatialChart_symm_frame, mvfderiv_eq_fderiv] at h
  exact h

end KnotHolonomy.Dots.Development.SphereIntegration
