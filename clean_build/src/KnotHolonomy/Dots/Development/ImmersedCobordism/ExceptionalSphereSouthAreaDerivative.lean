import KnotHolonomy.Dots.Development.ImmersedCobordism.ExceptionalSphereAreaDerivative

/-! # Genuine south-chart area derivative and its outward orientation -/
noncomputable section
open Set Function Manifold
open scoped ContDiff Manifold
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def sphereFlipContinuousLinearMap : BlowupE3 →L[ℝ] BlowupE3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![
      PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0,
      -PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1,
      -PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2])

theorem sphereFlipContinuousLinearMap_apply (v : BlowupE3) :
    sphereFlipContinuousLinearMap v = sphereFlipVector v := by
  ext i
  fin_cases i <;> simp [sphereFlipContinuousLinearMap, sphereFlipVector]

def southSphereAreaDifferential (z : ℂ) : ℂ →L[ℝ] BlowupE3 :=
  sphereFlipContinuousLinearMap.comp (northSphereAreaDifferential z)

theorem southSphere_hasFDerivAt_all (z : ℂ) :
    HasFDerivAt (fun w : ℂ => (southSphere w).val) (southSphereAreaDifferential z) z := by
  have he : (fun w : ℂ => (southSphere w).val) =
      sphereFlipContinuousLinearMap ∘ (fun w : ℂ => (northSphere w).val) := by
    funext w
    exact (sphereFlipContinuousLinearMap_apply _).symm
  rw [he]
  exact sphereFlipContinuousLinearMap.hasFDerivAt.comp z (northSphere_hasFDerivAt_all z)

/-- The fixed south-chart reflection preserves ambient three-dimensional orientation. -/
theorem sphereFlip_outward_det (a b c : BlowupE3) :
    Matrix.det (fun i j : Fin 3 =>
      (![sphereFlipVector a, sphereFlipVector b, sphereFlipVector c] j) i) =
        Matrix.det (fun i j : Fin 3 => (![a,b,c] j) i) := by
  simp [Matrix.det_fin_three, sphereFlipVector]

theorem southSphere_outward_area_det (z v w : ℂ) :
    Matrix.det (fun i j : Fin 3 =>
      (![(southSphere z).val,
        fderiv ℝ (fun a : ℂ => (southSphere a).val) z v,
        fderiv ℝ (fun a : ℂ => (southSphere a).val) z w] j) i) =
      4 * (v.re * w.im - v.im * w.re) / (1 + Complex.normSq z)^2 := by
  rw [(southSphere_hasFDerivAt_all z).fderiv]
  have hs : (southSphere z).val = sphereFlipVector (northSphere z).val := rfl
  rw [hs]
  simp only [southSphereAreaDifferential, ContinuousLinearMap.comp_apply, sphereFlipContinuousLinearMap_apply]
  rw [sphereFlip_outward_det, ← (northSphere_hasFDerivAt_all z).fderiv]
  exact northSphere_outward_area_det z v w


end KnotHolonomy.Dots.Development.ImmersedCobordism
