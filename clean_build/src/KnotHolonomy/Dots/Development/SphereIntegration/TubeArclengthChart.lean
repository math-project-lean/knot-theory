import KnotHolonomy.Dots.Development.SphereIntegration.TubeArclengthInverse
import KnotHolonomy.Dots.Development.SphereIntegration.TubeLongitudeAngleChart
import KnotHolonomy.Dots.Development.SphereIntegration.TubeLongitudeForm

/-! A genuine positive native arclength chart and its exact unit-longitude tangent transport. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Module Manifold
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Unknotting.DiagramEquivalence

def tubeArclengthChart (K : Representative) (c : Circle) : OpenPartialHomeomorph Circle ℝ :=
  (tubeLongitudeAngleChart c).transHomeomorph (tubeArclengthHomeomorph K c)

theorem tubeArclengthChart_apply (K : Representative) (c s : Circle) :
    tubeArclengthChart K c s = tubeArclength K c (tubeLongitudeAngle c s) := rfl

theorem tubeArclengthChart_symm_apply (K : Representative) (c : Circle) (r : ℝ) :
    (tubeArclengthChart K c).symm r =
      DiagramReparametrization.angularCurve c ((tubeArclengthHomeomorph K c).symm r) := rfl

theorem tubeArclengthChart_source (K : Representative) (c : Circle) :
    (tubeArclengthChart K c).source = tubeLongitudeArc c := rfl

theorem tubeArclengthChart_target (K : Representative) (c : Circle) :
    (tubeArclengthChart K c).target =
      Ioo (tubeArclength K c (-(Real.pi / 2))) (tubeArclength K c (Real.pi / 2)) := by
  change (tubeArclengthHomeomorph K c).symm ⁻¹' Ioo (-(Real.pi / 2)) (Real.pi / 2) = _
  rw [← tubeArclength_image_Ioo K c]
  ext r
  constructor
  · intro hr
    exact ⟨(tubeArclengthHomeomorph K c).symm r, hr, (tubeArclengthHomeomorph K c).apply_symm_apply r⟩
  · rintro ⟨t, ht, rfl⟩
    change (tubeArclengthHomeomorph K c).symm (tubeArclengthHomeomorph K c t) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)
    rw [(tubeArclengthHomeomorph K c).symm_apply_apply]
    exact ht

theorem tubeArclengthChart_self (K : Representative) (c : Circle) : tubeArclengthChart K c c = 0 := by
  rw [tubeArclengthChart_apply, tubeLongitudeAngle, inv_mul_cancel]
  simp only [Circle.coe_one, Complex.arg_one, tubeArclength_zero]

theorem tubeArclengthChart_contMDiffAt (K : Representative) (c : Circle) {s : Circle}
    (hs : s ∈ (tubeArclengthChart K c).source) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (tubeArclengthChart K c) s :=
  (tubeArclength_contDiff K c).contDiffAt.contMDiffAt.comp s (tubeLongitudeAngle_contMDiffAt c hs)

theorem tubeArclengthChart_symm_contMDiff (K : Representative) (c : Circle) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (tubeArclengthChart K c).symm :=
  (DiagramReparametrization.angularCurve_contMDiff c).comp
    (contMDiff_iff_contDiff.mpr (tubeArclengthInverse_contDiff K c))

/-- The actual inverse arclength chart sends +1 to the existing positive unit-longitude vector. -/
theorem tubeArclengthChart_symm_mfderiv_one (K : Representative) (c : Circle) (r : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (tubeArclengthChart K c).symm r 1 =
      (tubeLongitudinalSpeed K ((tubeArclengthChart K c).symm r))⁻¹ •
        DiagramReparametrization.angularDirection ((tubeArclengthChart K c).symm r) := by
  have hi : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (tubeArclengthHomeomorph K c).symm r :=
    ((tubeArclengthInverse_contDiff K c).differentiable (by simp) r).mdifferentiableAt
  have h := mfderiv_comp_apply r
    ((DiagramReparametrization.angularCurve_contMDiff c).mdifferentiable (by simp)
      ((tubeArclengthHomeomorph K c).symm r)) hi (1 : ℝ)
  have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (tubeArclengthHomeomorph K c).symm r 1 =
      (tubeAngularSpeed K c ((tubeArclengthHomeomorph K c).symm r))⁻¹ := by
    rw [mfderiv_eq_fderiv]
    exact (tubeArclengthInverse_hasDerivAt K c r).deriv
  rw [hd, tubeAngularCurve_mfderiv] at h
  exact h

/-- The genuine native chart differential sends speed^-1 times angularDirection to +1. -/
theorem tubeArclengthChart_unitLongitude (K : Representative) (c : Circle) {s : Circle}
    (hs : s ∈ (tubeArclengthChart K c).source) :
    mvfderiv (𝓡 1) (tubeArclengthChart K c) s
      ((tubeLongitudinalSpeed K s)⁻¹ • DiagramReparametrization.angularDirection s) = 1 := by
  let e := tubeArclengthChart K c
  have hr : e s ∈ e.target := e.map_source hs
  have he : e ∘ e.symm =ᶠ[𝓝 (e s)] id := e.eventually_right_inverse hr
  have h := mvfderiv_comp_apply_of_eq (I := 𝓡 1) (I' := 𝓘(ℝ, ℝ)) (e s)
    ((tubeArclengthChart_contMDiffAt K c hs).mdifferentiableAt (by simp))
    ((tubeArclengthChart_symm_contMDiff K c).mdifferentiable (by simp) (e s))
    (e.left_inv hs) (1 : ℝ)
  rw [tubeArclengthChart_symm_mfderiv_one] at h
  have hd : mvfderiv 𝓘(ℝ, ℝ) (e ∘ e.symm) (e s) 1 = 1 := by
    rw [mvfderiv_eq_fderiv, he.fderiv_eq]
    simp
    rfl
  rw [hd, e.left_inv hs] at h
  exact h.symm

end KnotHolonomy.Dots.Development.SphereIntegration
