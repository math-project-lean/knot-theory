import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeGram
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Smooth actual Gram coefficients and determinant volume coefficient,
extracted from the globally smooth native metric and its genuine frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Module Manifold Bundle
open scoped InnerProductSpace Manifold ContDiff Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

/-- Polarization of the constructed symmetric native bilinear pairing. -/
theorem patchedConeInner_polarization (K : Representative) (nu : ℝ) (p : Complement K)
    (u v : TangentSpace (𝓡 3) p) :
    patchedConeInner K nu p u v = (patchedConeInner K nu p (u + v) (u + v) -
      patchedConeInner K nu p u u - patchedConeInner K nu p v v) / 2 := by
  rw [patchedConeInner_add_left, patchedConeInner_add_right, patchedConeInner_add_right,
    patchedConeInner_symmetric K nu p v u]
  ring

/-- Smoothness of every actual round-frame Gram coefficient. -/
theorem patchedConeGram_entry_contMDiff (K : Representative) (nu : ℝ) (z₀ : Circle)
    (i j : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun p : Complement K => patchedConeGram K nu z₀ p i j) := by
  have hi := complementRoundFrame_contMDiff K z₀ (Pi.single i 1)
  have hj := complementRoundFrame_contMDiff K z₀ (Pi.single j 1)
  have hq := patchedConeInner_quadratic_contMDiff K nu
  have hsum := hq.comp (hi.add_section hj)
  have hii := hq.comp hi
  have hjj := hq.comp hj
  have h := ((hsum.sub hii).sub hjj).div_const 2
  convert h using 1
  funext p
  rw [patchedConeGram_apply, patchedConeInner_polarization]
  rfl

/-- The whole Gram matrix is smooth in the existing finite Pi matrix topology. -/
theorem patchedConeGram_contMDiff (K : Representative) (nu : ℝ) (z₀ : Circle) :
    ContMDiff (𝓡 3) 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) ∞ (patchedConeGram K nu z₀) := by
  apply contMDiff_pi_space.mpr
  intro i
  apply contMDiff_pi_space.mpr
  intro j
  exact patchedConeGram_entry_contMDiff K nu z₀ i j

theorem patchedConeGram_det_contMDiff (K : Representative) (nu : ℝ) (z₀ : Circle) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun p : Complement K => (patchedConeGram K nu z₀ p).det) := by
  have h (i j : Fin 3) := patchedConeGram_entry_contMDiff K nu z₀ i j
  simp_rw [Matrix.det_fin_three]
  exact (((((h 0 0 |>.mul (h 1 1) |>.mul (h 2 2)).sub
    (h 0 0 |>.mul (h 1 2) |>.mul (h 2 1))).sub
    (h 0 1 |>.mul (h 1 0) |>.mul (h 2 2))).add
    (h 0 1 |>.mul (h 1 2) |>.mul (h 2 0))).add
    (h 0 2 |>.mul (h 1 0) |>.mul (h 2 1))).sub
    (h 0 2 |>.mul (h 1 1) |>.mul (h 2 0))

/-- Actual positive square-root Gram determinant relative to the native round frame. -/
def patchedConeVolumeRatio (K : Representative) (nu : ℝ) (z₀ : Circle) (p : Complement K) : ℝ :=
  Real.sqrt (patchedConeGram K nu z₀ p).det

theorem patchedConeVolumeRatio_pos (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) : 0 < patchedConeVolumeRatio K nu z₀ p :=
  Real.sqrt_pos.mpr (patchedConeGram_det_pos K hnu z₀ p)

theorem patchedConeVolumeRatio_contMDiff (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (patchedConeVolumeRatio K nu z₀) := by
  intro p
  exact (Real.contDiffAt_sqrt (patchedConeGram_det_pos K hnu z₀ p).ne').contMDiffAt.comp p
    (patchedConeGram_det_contMDiff K nu z₀ p)

end KnotHolonomy.Dots.Development.SphereIntegration
