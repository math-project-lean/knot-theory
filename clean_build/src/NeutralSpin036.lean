import SectorFinitePart
import CovariantDeck036
import SignedChart
import RecoverParallel036
import SymbolTransport036
import FamilyTurns036
import SplitAction036
import KadFrame
import ColourDirection
import EraseColour
import DeckTensor036
import ActualResidual036
import PureOutput
import K036GapIncoming
import K036GapOutgoing
import TargetRealize
import OffFubini036
import AxisLimit036
import SumRotation036

noncomputable section

open scoped BigOperators Matrix

namespace Knot036.Chart

open Gaussian Real
open KnotHolonomy.ContractRevision20261109.SourceHeatFourierBridge

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem neutral_spin (θ : ℝ) (M : CurvatureArray) (hs : Real.sin (θ / 2) ≠ 0)
    (hm : M 3 0 = M 0 3) :
    spinAverage θ M 0 1 =
      (-3 / 2 : ℝ) * (tangentValue M + (Real.sin (θ / 2) ^ 2)⁻¹ * normalValue M) := by
  have hTrace : (1 : Hue).trace = 3 := by rw [Matrix.trace_one]; norm_num
  have hCos : 1 - cos θ = 2 * sin (θ / 2) ^ 2 := by
    rw [show cos θ = cos (2 * (θ / 2)) by ring_nf, Real.cos_two_mul']
    linarith only [Real.sin_sq_add_cos_sq (θ / 2)]
  have hSin : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    rw [← Real.sin_two_mul, show 2 * (θ / 2) = θ by ring]
  have hCosSq : cos (θ / 2) ^ 2 = 1 - sin (θ / 2) ^ 2 := by
    linarith only [Real.sin_sq_add_cos_sq (θ / 2)]
  have hSinSq : sin θ ^ 2 = 4 * sin (θ / 2) ^ 2 * (1 - sin (θ / 2) ^ 2) := by
    calc
      _ = (2 * sin (θ / 2) * cos (θ / 2)) ^ 2 :=
        congrArg (fun q : ℝ => q ^ 2) hSin
      _ = 4 * sin (θ / 2) ^ 2 * cos (θ / 2) ^ 2 := by ring
      _ = _ := by rw [hCosSq]
  have hX : axisX M 0 1 (cos θ) (sin θ) =
      12 * sin (θ / 2) ^ 2 * (M 0 0 + M 0 3) := by
    simp only [axisX, hTrace, hCos, Pi.zero_apply, mul_zero, Matrix.trace_zero, add_zero]
    ring
  have hY : sin θ / 2 * axisY M 1 (sin θ) =
      12 * sin (θ / 2) ^ 2 * (1 - sin (θ / 2) ^ 2) * M 0 3 := by
    rw [axisY, hTrace, hm]
    calc
      _ = 3 * sin θ ^ 2 * M 0 3 := by ring
      _ = _ := by rw [hSinSq]; ring
  rw [spinAverage, (normalTerm_integral θ _ _ hs).2, hX, hY, tangentValue, normalValue]
  field_simp [Real.pi_ne_zero, hs] <;> ring

theorem neutral_clear {n : ℕ} [NeZero n] (hn : 0 < n) (M : CurvatureArray)
    (hm : M 3 0 = M 0 3)
    (hs : (∑ k ∈ Finset.univ.erase (0 : ZMod n), (Real.sin (turnAngle n k / 2) ^ 2)⁻¹) =
      ((n : ℝ) ^ 2 - 1) / 3) :
    clearAverage n M =
      -3 / 2 * (1 - (n : ℝ)⁻¹) * tangentValue M -
        1 / 2 * (1 - ((n : ℝ) ^ 2)⁻¹) * ((n : ℝ) * normalValue M) := by
  let K := Finset.univ.erase (0 : ZMod n)
  let w : ZMod n → ℝ := fun k => (Real.sin (turnAngle n k / 2) ^ 2)⁻¹
  have hCardNat : K.card = n - 1 := by
    change (Finset.univ.erase (0 : ZMod n)).card = _
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod n)), Finset.card_univ, ZMod.card]
  have hCard : (K.card : ℝ) = (n : ℝ) - 1 := by
    rw [hCardNat, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hTerms :
      (∑ k ∈ K, spinAverage (turnAngle n k) M 0 1) =
        ∑ k ∈ K, (-3 / 2 : ℝ) * (tangentValue M + w k * normalValue M) := by
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hk₀ : k ≠ 0 := (Finset.mem_erase.mp hk).1
    have ht := turn_small k hk₀
    exact neutral_spin (turnAngle n k) M (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne' hm
  change (n : ℝ)⁻¹ * (∑ k ∈ K, spinAverage (turnAngle n k) M 0 1) = _
  rw [hTerms, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.sum_mul, hCard]
  have hW : (∑ k ∈ K, w k) = ((n : ℝ) ^ 2 - 1) / 3 := hs
  rw [hW]
  have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp [hn₀] <;> ring

#print axioms neutral_spin
#print axioms neutral_clear

end Knot036.Chart

end

