import AxisIntegral036
import UniformPair036

noncomputable section

set_option autoImplicit false
set_option Elab.async false

namespace Knot036.Chart

open Gaussian Real MeasureTheory
open KnotHolonomy.ContractRevision20261109.SourceHeatFourierBridge

theorem virtual_moment (θ : ℝ) (q : ℕ) (M : CurvatureArray) (F : Fin 6 → Hue) (L : Hue)
    (x y c : ℝ) (hs : sin (θ / 2) ≠ 0) (hm : M 3 0 = M 0 3)
    (hx : M 0 0 = -2 * π * x) (hy : M 0 3 = -2 * π * y)
    (hL : L.trace - 3 = 2 * cos (q * θ) - 2)
    (hF : Matrix.trace (L * F 0) = -8 * π * sin (q * θ) * c) :
    spinAverage (-θ) M F L = spinAverage θ M 0 1 + sectorDensity q θ x y c := by
  let Xm := axisX M F L (cos (-θ)) (sin (-θ))
  let Ym := axisY M L (sin (-θ))
  let Xb := axisX M 0 1 (cos θ) (sin θ)
  let Yb := axisY M 1 (sin θ)
  let X := Xm - Xb
  let Y := -Ym - Yb
  have hOne : (1 : Hue).trace = 3 := by rw [Matrix.trace_one]; norm_num
  have hZero : Matrix.trace ((1 : Hue) * (0 : Hue)) = 0 := by simp
  have hL' : L.trace = (2 * cos (q * θ) - 2) + 3 := sub_eq_iff_eq_add.mp hL
  have hX : X = 2 * (1 - cos θ) * (-2 * π * x + -2 * π * y) * (2 * cos (q * θ) - 2) +
      (-4 * sin θ) * (8 * π * sin (q * θ) * c) := by
    dsimp only [X, Xm, Xb, axisX]
    rw [Real.cos_neg, Real.sin_neg, hx, hy, hF, hOne, Pi.zero_apply, hZero, hL']
    ring
  have hY : Y = 2 * sin θ * (-2 * π * y) * (2 * cos (q * θ) - 2) := by
    dsimp only [Y, Ym, Yb, axisY]
    rw [Real.sin_neg, hm, hy, hOne, hL']
    ring
  have hsNeg : sin ((-θ) / 2) ≠ 0 := by simpa only [neg_div, Real.sin_neg, neg_ne_zero] using hs
  have hTwo : (-sin (θ / 2)) ^ 2 = sin (θ / 2) ^ 2 := by ring
  have hFour : (-sin (θ / 2)) ^ 4 = sin (θ / 2) ^ 4 := by ring
  have hDiff : spinAverage (-θ) M F L - spinAverage θ M 0 1 =
      ∫ z, normalTerm θ X Y z := by
    change ((∫ z, normalTerm (-θ) Xm Ym z) - ∫ z, normalTerm θ Xb Yb z) =
      ∫ z, normalTerm θ X Y z
    rw [(normalTerm_integral (-θ) Xm Ym hsNeg).2, (normalTerm_integral θ Xb Yb hs).2,
      (normalTerm_integral θ X Y hs).2]
    simp only [neg_div, Real.sin_neg, hTwo, hFour, X, Y]
    ring
  have hExact := hDiff.trans (sector_moments q θ x y c X Y hs hX hY)
  linarith only [hExact]

#print axioms virtual_moment

end Knot036.Chart
