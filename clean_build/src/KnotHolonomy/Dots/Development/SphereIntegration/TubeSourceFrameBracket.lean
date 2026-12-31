import KnotHolonomy.Dots.Development.SphereIntegration.TubeLongitudeCoverFrame
import KnotHolonomy.Dots.Development.SphereIntegration.TubeLiftFrameBracket

/-! Transfer of the calculated product brackets through the literal angular cover. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Unknotting.DiagramEquivalence

/-- The actual variable coefficient after angular lifting. -/
def tubeLiftSpeed (K : Representative) (s : Circle) (t : ℝ) : ℝ :=
  (tubeLongitudinalSpeed K (DiagramReparametrization.angularCurve s t))⁻¹

theorem tubeLiftSpeed_contDiff (K : Representative) (s : Circle) :
    ContDiff ℝ ∞ (tubeLiftSpeed K s) :=
  (((tubeLongitudinalSpeed_contMDiff K).inv₀ (fun z => (tubeLongitudinalSpeed_pos K z).ne')).comp
    (DiagramReparametrization.angularCurve_contMDiff s)).contDiff

/-- Exact native source bracket recovered from the ordinary lifted frame bracket. -/
theorem tubeConeSourceFrame_bracket_cover (K : Representative) (nu : ℝ) (s : Circle)
    (q : ℝ × E2) (hq : q.2 ≠ 0) (i j : Fin 3) :
    VectorField.mlieBracket sourceModel (fun x => tubeConeSourceFrame K nu x i)
      (fun x => tubeConeSourceFrame K nu x j) (tubeLongitudeCover s q) =
    mfderiv 𝓘(ℝ, ℝ × E2) sourceModel (tubeLongitudeCover s) q
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm
        (VectorField.lieBracket ℝ (tubeLiftFrame (tubeLiftSpeed K s) nu i)
          (tubeLiftFrame (tubeLiftSpeed K s) nu j) q)) := by
  have hp (k : Fin 3) : VectorField.mpullback 𝓘(ℝ, ℝ × E2) sourceModel (tubeLongitudeCover s)
      (fun x => tubeConeSourceFrame K nu x k) =
      (fun w => (NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm (tubeLiftFrame (tubeLiftSpeed K s) nu k w)) := by
    funext w
    exact tubeLongitudeCover_frame_pullback K nu s w k
  have h := VectorField.mpullback_mlieBracket
    ((tubeConeSourceFrame_contMDiffAt K nu (show (tubeLongitudeCover s q).2 ≠ 0 from hq) i).mdifferentiableAt (by simp))
    ((tubeConeSourceFrame_contMDiffAt K nu (show (tubeLongitudeCover s q).2 ≠ 0 from hq) j).mdifferentiableAt (by simp))
    (tubeLongitudeCover_contMDiff s q) (by simp : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω))
  rw [hp i, hp j] at h
  have hl : VectorField.mlieBracket 𝓘(ℝ, ℝ × E2)
      (fun w => (NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm (tubeLiftFrame (tubeLiftSpeed K s) nu i w))
      (fun w => (NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm (tubeLiftFrame (tubeLiftSpeed K s) nu j w)) q =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm
        (VectorField.lieBracket ℝ (tubeLiftFrame (tubeLiftSpeed K s) nu i)
          (tubeLiftFrame (tubeLiftSpeed K s) nu j) q) := by
    change VectorField.mlieBracketWithin 𝓘(ℝ, ℝ × E2) _ _ univ q = _
    rw [VectorField.mlieBracketWithin_eq_lieBracketWithin, VectorField.lieBracketWithin_univ]
    rfl
  rw [hl] at h
  exact (tubeLongitudeCover_mfderiv_isInvertible s q).inverse_apply_eq.mp h

/-- Actual source longitude-radial bracket, with variable knot speed. -/
theorem tubeConeSourceFrame_longitude_radial (K : Representative) (nu : ℝ)
    (x : Source) (hx : x.2 ≠ 0) :
    VectorField.mlieBracket sourceModel (fun q => tubeConeSourceFrame K nu q 0)
      (fun q => tubeConeSourceFrame K nu q 1) x = 0 := by
  have h := tubeConeSourceFrame_bracket_cover K nu x.1 (0, x.2) hx 0 1
  rw [tubeLiftFrame_longitude_radial _ _ _ ((tubeLiftSpeed_contDiff K x.1).differentiable (by simp) 0) hx,
    map_zero, map_zero] at h
  have hzero : tubeLongitudeCover x.1 (0, x.2) = x := by
    change (DiagramReparametrization.angularCurve x.1 0, x.2) = x
    rw [DiagramReparametrization.angularCurve_zero]
  rw [hzero] at h
  exact h

/-- Actual source longitude-angular bracket, with variable knot speed. -/
theorem tubeConeSourceFrame_longitude_angular (K : Representative) (nu : ℝ)
    (x : Source) (hx : x.2 ≠ 0) :
    VectorField.mlieBracket sourceModel (fun q => tubeConeSourceFrame K nu q 0)
      (fun q => tubeConeSourceFrame K nu q 2) x = 0 := by
  have h := tubeConeSourceFrame_bracket_cover K nu x.1 (0, x.2) hx 0 2
  rw [tubeLiftFrame_longitude_angular _ _ _ ((tubeLiftSpeed_contDiff K x.1).differentiable (by simp) 0) hx,
    map_zero, map_zero] at h
  have hzero : tubeLongitudeCover x.1 (0, x.2) = x := by
    change (DiagramReparametrization.angularCurve x.1 0, x.2) = x
    rw [DiagramReparametrization.angularCurve_zero]
  rw [hzero] at h
  exact h

/-- The actual source polar correction is precisely minus inverse radius times its angular unit field. -/
theorem tubeConeSourceFrame_radial_angular (K : Representative) (nu : ℝ)
    (x : Source) (hx : x.2 ≠ 0) :
    VectorField.mlieBracket sourceModel (fun q => tubeConeSourceFrame K nu q 1)
      (fun q => tubeConeSourceFrame K nu q 2) x = -‖x.2‖⁻¹ • tubeConeSourceFrame K nu x 2 := by
  have h := tubeConeSourceFrame_bracket_cover K nu x.1 (0, x.2) hx 1 2
  rw [tubeLiftFrame_radial_angular _ _ _ hx, map_smul, map_smul, tubeLongitudeCover_mfderiv] at h
  have hzero : tubeLongitudeCover x.1 (0, x.2) = x := by
    change (DiagramReparametrization.angularCurve x.1 0, x.2) = x
    rw [DiagramReparametrization.angularCurve_zero]
  rw [hzero] at h
  simpa [tubeLiftFrame, tubeConeSourceFrame] using h

end KnotHolonomy.Dots.Development.SphereIntegration
