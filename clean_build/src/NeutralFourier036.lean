import SectorFinitePart
import SquareContinuous
import SquareBound
import CovariantDeck036
import NativeBlend
import LocalChange
import SignedChart
import SaturatedSets
import LocalCoefficient
import SeriesDiagonal
import SeriesSector
import CoupledConjugate
import SpinProperties
import SymbolTransport036
import RecoverParallel036
import TravelRay036
import AxisMoments036
import OrbitFourier036
import FamilyTurns036
import SplitAction036
import KadFrame
import ColourDirection
import LocalCurvature
import EraseColour
import BlockTwist
import FrameJacobian036
import GermFrame036
import AxisPlane036
import AxisEnvelope036
import SpinValue036
import DeckTensor036
import SpinTriangle036
import ActualResidual036
import PlainOff
import MixedPanel
import PanelAlgebra
import PulseTube
import IntegralIndex
import WaveFamily
import OutgoingWindow
import PostedDerivative
import IncomingMass
import WaveCut
import K036PhysicalAlgebra
import OutsideRule
import OriginalProjection
import CapGapOutside
import RetainedEndIntegral
import OutgoingWeighted
import IncomingProjected
import IncomingWeighted
import OutgoingProjected
import OutgoingZone
import IncomingZone
import OrdinaryProjected
import FlatSlots
import TargetMatch
import OutgoingCentre
import OutgoingSlots
import IncomingSlots
import PhysicalTargetBack
import IncomingReadPair
import RetainedClosedOutside
import OrdinarySlots
import PureOutput
import AddedBridge
import CapDiagonal
import OutgoingReadPair

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

open scoped BigOperators

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261109 SourceFiniteFourier SourceHeatFourierBridge

private theorem neutral_root_exp (n k : ℕ) :
    deckRoot n ^ k = Complex.exp ((deckAngle n k : ℂ) * Complex.I) := by
  rw [deckRoot_pow_eq_exp, deckAngle]
  apply congrArg Complex.exp
  push_cast
  ring

private theorem neutral_exp_pow (θ : ℝ) (q : ℕ) :
    (Complex.exp ((θ : ℂ) * Complex.I)) ^ q =
      Complex.exp (((((q : ℝ) * θ : ℝ)) : ℂ) * Complex.I) := by
  rw [← Complex.exp_nat_mul]
  apply congrArg Complex.exp
  push_cast
  ring

private theorem neutral_exp_pair (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) + (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ =
      ((2 * Real.cos θ : ℝ) : ℂ) := by
  rw [← Complex.exp_neg, show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  apply Complex.ext
  · rw [Complex.add_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Complex.ofReal_re, two_mul]
  · rw [Complex.add_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Complex.ofReal_im, add_neg_cancel]

private theorem neutral_csc_at (q : ℕ) (θ : ℝ) (hs : Real.sin (θ / 2) ≠ 0) :
    cscCoefficient q (Complex.exp ((θ : ℂ) * Complex.I)) =
      (((1 - Real.cos ((q : ℝ) * θ)) / Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) := by
  let z := Complex.exp ((θ : ℂ) * Complex.I)
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hPair : z ^ q + z⁻¹ ^ q = ((2 * Real.cos ((q : ℝ) * θ) : ℝ) : ℂ) := by
    rw [inv_pow]
    change (Complex.exp ((θ : ℂ) * Complex.I)) ^ q +
      ((Complex.exp ((θ : ℂ) * Complex.I)) ^ q)⁻¹ = _
    rw [neutral_exp_pow, neutral_exp_pair]
  have hNum : 2 - z ^ q - z⁻¹ ^ q = ((2 * (1 - Real.cos ((q : ℝ) * θ)) : ℝ) : ℂ) := by
    calc
      _ = 2 - (z ^ q + z⁻¹ ^ q) := by ring
      _ = _ := by rw [hPair]; push_cast <;> ring
  have hCos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    calc
      _ = Real.cos (2 * (θ / 2)) := congrArg Real.cos (by ring)
      _ = _ := Real.cos_two_mul' _
  have hDenR : 2 - 2 * Real.cos θ = 4 * Real.sin (θ / 2) ^ 2 := by
    rw [hCos]
    nlinarith only [Real.sin_sq_add_cos_sq (θ / 2)]
  have hDen : (1 - z) * (1 - z⁻¹) = ((4 * Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) := by
    have hPair0 : z + z⁻¹ = ((2 * Real.cos θ : ℝ) : ℂ) := neutral_exp_pair θ
    calc
      _ = 1 - (z + z⁻¹) + z * z⁻¹ := by ring
      _ = 2 - (z + z⁻¹) := by rw [mul_inv_cancel₀ hz]; ring
      _ = _ := by rw [hPair0]; exact_mod_cast hDenR
  have hsC : (Real.sin (θ / 2) : ℂ) ≠ 0 := by exact_mod_cast hs
  change cscCoefficient q z = _
  rw [cscCoefficient, hNum, hDen]
  push_cast
  field_simp [hsC] <;> ring

private theorem neutral_index {n : ℕ} [NeZero n] {k : ℕ} (hk : k ∈ nonIdentity n) :
    0 < k ∧ k < n ∧ (k : ZMod n) ≠ 0 ∧ (k : ZMod n).val = k := by
  change k ∈ (Finset.range n).erase 0 at hk
  have hk0 := (Finset.mem_erase.mp hk).1
  have hkn := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
  have hv : (k : ZMod n).val = k := ZMod.val_natCast_of_lt hkn
  refine ⟨Nat.pos_of_ne_zero hk0, hkn, ?_, hv⟩
  intro h
  apply hk0
  rw [← hv, h, ZMod.val_zero]

private theorem neutral_sum_linear (m : ℕ) :
    (∑ q ∈ Finset.range m, (q : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m hm =>
      rw [Finset.sum_range_succ, hm]
      push_cast
      ring

private theorem neutral_sum_polynomial (m : ℕ) :
    (∑ q ∈ Finset.range m, 2 * (q : ℝ) * ((m : ℝ) - q)) =
      (m : ℝ) * ((m : ℝ) ^ 2 - 1) / 3 := by
  induction m with
  | zero => simp
  | succ m hm =>
      rw [Finset.sum_range_succ]
      push_cast
      have hStep (q : ℕ) : 2 * (q : ℝ) * ((m : ℝ) + 1 - q) =
          2 * (q : ℝ) * ((m : ℝ) - q) + 2 * (q : ℝ) := by ring
      simp_rw [hStep, Finset.sum_add_distrib]
      rw [hm, ← Finset.mul_sum, neutral_sum_linear]
      ring

theorem neutral_fourier {n : ℕ} [NeZero n] (hn : 0 < n) :
    (∑ k ∈ Finset.univ.erase (0 : ZMod n), (Real.sin (turnAngle n k / 2) ^ 2)⁻¹) =
      ((n : ℝ) ^ 2 - 1) / 3 := by
  let φ (q k : ℕ) : ℝ := (1 - Real.cos ((q : ℝ) * deckAngle n k)) /
    Real.sin (deckAngle n k / 2) ^ 2
  let d (k : ℕ) : ℝ := (Real.sin (deckAngle n k / 2) ^ 2)⁻¹
  have hSin (k : ℕ) (hk : k ∈ nonIdentity n) : Real.sin (deckAngle n k / 2) ≠ 0 := by
    obtain ⟨_, _, hk0, hkval⟩ := neutral_index hk
    have ht := turn_small (k : ZMod n) hk0
    rw [val_angle, hkval] at ht
    exact (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
  have hSumK (q : ℕ) (hq : q ∈ Finset.range n) :
      (∑ k ∈ nonIdentity n, φ q k) = 2 * (q : ℝ) * ((n : ℝ) - q) := by
    by_cases hq0 : q = 0
    · subst q
      simp [φ]
    have hS := (finite_sector_sums (deckRoot_isPrimitiveRoot hn) (Nat.pos_of_ne_zero hq0)
      (Finset.mem_range.mp hq)).2.1
    apply Complex.ofReal_injective
    push_cast
    calc
      _ = ∑ k ∈ nonIdentity n, cscCoefficient q (deckRoot n ^ k) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [neutral_root_exp]
        exact (neutral_csc_at q (deckAngle n k) (hSin k hk)).symm
      _ = _ := hS
  have hSumQ (k : ℕ) (hk : k ∈ nonIdentity n) :
      (∑ q ∈ Finset.range n, φ q k) = (n : ℝ) * d k := by
    obtain ⟨hk0,hkn,_,_⟩ := neutral_index hk
    have hCos : (∑ q ∈ Finset.range n, Real.cos ((q : ℝ) * deckAngle n k)) = 0 := by
      have hC := congrArg (fun z : ℂ => Complex.reCLM z)
        (sum_character_eq_zero (deckRoot_isPrimitiveRoot hn) hk0 hkn)
      simpa only [map_sum, Complex.reCLM_apply, Complex.zero_re, neutral_root_exp, neutral_exp_pow,
        Complex.exp_ofReal_mul_I_re] using hC
    simp_rw [φ, div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hCos]
    simp [d,div_eq_mul_inv]
  have hTotal : (n : ℝ) * (∑ k ∈ nonIdentity n, d k) =
      (n : ℝ) * (((n : ℝ) ^ 2 - 1) / 3) := by
    calc
      _ = ∑ k ∈ nonIdentity n, (n : ℝ) * d k := Finset.mul_sum _ _ _
      _ = ∑ k ∈ nonIdentity n, ∑ q ∈ Finset.range n, φ q k :=
        Finset.sum_congr rfl (fun k hk => (hSumQ k hk).symm)
      _ = ∑ q ∈ Finset.range n, ∑ k ∈ nonIdentity n, φ q k := Finset.sum_comm
      _ = ∑ q ∈ Finset.range n, 2 * (q : ℝ) * ((n : ℝ) - q) :=
        Finset.sum_congr rfl hSumK
      _ = _ := (neutral_sum_polynomial n).trans (by ring)
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  calc
    _ = ∑ k ∈ nonIdentity n, d k := by
      classical
      refine Finset.sum_bij (fun (k : ZMod n) _ => k.val) ?_ ?_ ?_ ?_
      · intro k hk
        exact val_nonidentity k (Finset.mem_erase.mp hk).1
      · intro i _ j _ hij
        exact ZMod.val_injective n hij
      · intro k hk
        obtain ⟨_,_,hk0,hkv⟩ := neutral_index hk
        exact ⟨(k : ZMod n), Finset.mem_erase.mpr ⟨hk0, Finset.mem_univ _⟩, hkv⟩
      · intro k _
        rw [val_angle]
    _ = _ := mul_left_cancel₀ hnR hTotal

#print axioms neutral_fourier

end Knot036.Chart
