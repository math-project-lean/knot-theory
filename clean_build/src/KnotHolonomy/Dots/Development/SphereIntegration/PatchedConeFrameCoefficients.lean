import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeCoefficientMetric
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeGramRegularity

/-! Smooth Gram–Schmidt coefficients for the actual patched metric. Every
normalizing denominator is proved positive from that metric, not assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Metric Manifold
open scoped Matrix Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

/-- Smooth matrix pairing with genuinely varying coefficient vectors. -/
theorem patchedConeCoefficient_pair_contMDiff (K : Representative) (nu : ℝ) (z₀ : Circle)
    (u v : Complement K → R3) (hu : ContMDiff (𝓡 3) 𝓘(ℝ, R3) ∞ u)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, R3) ∞ v) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun p => patchedConeCoefficientBilin K nu z₀ p (u p) (v p)) := by
  simp only [patchedConeCoefficientBilin, Matrix.toBilin'_apply]
  apply contMDiff_finsetSum
  intro i _
  apply contMDiff_finsetSum
  intro j _
  exact ((contMDiff_pi_space.mp hu i).mul (patchedConeGram_entry_contMDiff K nu z₀ i j)).mul
    (contMDiff_pi_space.mp hv j)

theorem gsThreeSecond_native_contMDiff (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) : ContMDiff (𝓡 3) 𝓘(ℝ, R3) ∞
      (fun p : Complement K => gsThreeSecond (patchedConeCoefficientBilin K nu z₀ p)) := by
  have hn := patchedConeCoefficient_pair_contMDiff K nu z₀
    (fun _ => gsThreeFirst) (fun _ => (Pi.single 1 1 : R3)) contMDiff_const contMDiff_const
  have hd := patchedConeCoefficient_pair_contMDiff K nu z₀
    (fun _ => gsThreeFirst) (fun _ => gsThreeFirst) contMDiff_const contMDiff_const
  have hz (p : Complement K) : patchedConeCoefficientBilin K nu z₀ p gsThreeFirst gsThreeFirst ≠ 0 :=
    (patchedConeCoefficientBilin_posDef K hnu z₀ p _ (gsThreeRaw_ne_zero (patchedConeCoefficientBilin K nu z₀ p) 0)).ne'
  exact contMDiff_const.sub ((hn.div₀ hd hz).smul contMDiff_const)

theorem gsThreeThird_native_contMDiff (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) : ContMDiff (𝓡 3) 𝓘(ℝ, R3) ∞
      (fun p : Complement K => gsThreeThird (patchedConeCoefficientBilin K nu z₀ p)) := by
  have h1 := gsThreeSecond_native_contMDiff K hnu z₀
  have hn0 := patchedConeCoefficient_pair_contMDiff K nu z₀
    (fun _ => gsThreeFirst) (fun _ => (Pi.single 2 1 : R3)) contMDiff_const contMDiff_const
  have hd0 := patchedConeCoefficient_pair_contMDiff K nu z₀
    (fun _ => gsThreeFirst) (fun _ => gsThreeFirst) contMDiff_const contMDiff_const
  have hz0 (p : Complement K) : patchedConeCoefficientBilin K nu z₀ p gsThreeFirst gsThreeFirst ≠ 0 :=
    (patchedConeCoefficientBilin_posDef K hnu z₀ p _ (gsThreeRaw_ne_zero (patchedConeCoefficientBilin K nu z₀ p) 0)).ne'
  have hn1 := patchedConeCoefficient_pair_contMDiff K nu z₀ _
    (fun _ => (Pi.single 2 1 : R3)) h1 contMDiff_const
  have hd1 := patchedConeCoefficient_pair_contMDiff K nu z₀ _ _ h1 h1
  have hz1 (p : Complement K) : patchedConeCoefficientBilin K nu z₀ p
      (gsThreeSecond (patchedConeCoefficientBilin K nu z₀ p))
      (gsThreeSecond (patchedConeCoefficientBilin K nu z₀ p)) ≠ 0 :=
    (patchedConeCoefficientBilin_posDef K hnu z₀ p _ (gsThreeRaw_ne_zero (patchedConeCoefficientBilin K nu z₀ p) 1)).ne'
  exact (contMDiff_const.sub ((hn0.div₀ hd0 hz0).smul contMDiff_const)).sub
    ((hn1.div₀ hd1 hz1).smul h1)

theorem gsThreeRaw_native_contMDiff (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, R3) ∞
      (fun p : Complement K => gsThreeRaw (patchedConeCoefficientBilin K nu z₀ p) i) := by
  fin_cases i
  · exact contMDiff_const
  · exact gsThreeSecond_native_contMDiff K hnu z₀
  · exact gsThreeThird_native_contMDiff K hnu z₀

theorem gsThreeLength_native_contMDiff (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun p : Complement K => gsThreeLength (patchedConeCoefficientBilin K nu z₀ p) i) := by
  have hr := gsThreeRaw_native_contMDiff K hnu z₀ i
  have hp := patchedConeCoefficient_pair_contMDiff K nu z₀ _ _ hr hr
  intro p
  exact (Real.contDiffAt_sqrt
    (patchedConeCoefficientBilin_posDef K hnu z₀ p _ (gsThreeRaw_ne_zero (patchedConeCoefficientBilin K nu z₀ p) i)).ne').contMDiffAt.comp p (hp p)

theorem gsThreeNormalized_native_contMDiff (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, R3) ∞
      (fun p : Complement K => gsThreeNormalized (patchedConeCoefficientBilin K nu z₀ p) i) := by
  have hi := (gsThreeLength_native_contMDiff K hnu z₀ i).inv₀
    (fun p => (gsThreeLength_pos _ (patchedConeCoefficientBilin_posDef K hnu z₀ p) i).ne')
  exact hi.smul (gsThreeRaw_native_contMDiff K hnu z₀ i)

end KnotHolonomy.Dots.Development.SphereIntegration
