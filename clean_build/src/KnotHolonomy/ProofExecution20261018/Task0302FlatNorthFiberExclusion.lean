import KnotHolonomy.ProofExecution20261018.Task0302StandardPhaseCarrierPieces
import KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator

/-!
# Whole flat-Bowl exclusion from the actual positive-z fibre

The same internally chosen physical width and common collar are used here.
On the genuine caps the standard band at graph height zero is exactly the
height-zero graph ribbon. In the middle, equality of both horizontal
coordinates would put the actual flattened phase band into the whole
flattened original Bowl, contradicting the supplied projection gap.

The difference is SECOND (flat Bowl) minus FIRST (standard band). No Bowl
contribution, finite fibre count, or local degree is assumed or computed.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.FlatNorthFiberExclusion

open KnotHolonomy.Handoff20261011
open IntegralHurewiczSphereEquator
open KnotHolonomy.Geometry KnotHolonomy.Family
open DoubleTwistSeifertNegativeBowl
open ReferenceGraphRibbon ActualPhaseOneRibbon
open BowlVerticalFlattening PhaseProjectionBowlAvoidance
open CollaredPhaseHomotopy StandardPhaseCarrierPieces PhaseComparisonData

local notation "R3" => Fin 3 → ℝ

/-- Exact normalization criterion for the literal original third-coordinate pole. -/
theorem normalized_eq_standardNorthPole_iff (D : TargetLinkingGaussMap.E3)
    (hD : D ≠ 0) :
    ‖D‖⁻¹ • D = (standardNorthPoleZ : TargetLinkingGaussMap.E3) ↔
      D 0 = 0 ∧ D 1 = 0 ∧ 0 < D 2 := by
  have hnorth : (standardNorthPoleZ : TargetLinkingGaussMap.E3) =
      WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ) := by
    ext i
    fin_cases i <;> simp [standardNorthPoleZ, EuclideanSpace.basisFun_apply]
  rw [hnorth]
  let n : TargetLinkingGaussMap.E3 := WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ)
  change ‖D‖⁻¹ • D = n ↔ D 0 = 0 ∧ D 1 = 0 ∧ 0 < D 2
  have hi : 0 < ‖D‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hD)
  constructor
  · intro he
    have h0 := congrArg (fun v : TargetLinkingGaussMap.E3 => v 0) he
    have h1 := congrArg (fun v : TargetLinkingGaussMap.E3 => v 1) he
    have h2 := congrArg (fun v : TargetLinkingGaussMap.E3 => v 2) he
    change ‖D‖⁻¹ * D 0 = 0 at h0
    change ‖D‖⁻¹ * D 1 = 0 at h1
    change ‖D‖⁻¹ * D 2 = 1 at h2
    refine ⟨(mul_eq_zero.mp h0).resolve_left hi.ne',
      (mul_eq_zero.mp h1).resolve_left hi.ne', ?_⟩
    by_contra hn
    have hnp : ‖D‖⁻¹ * D 2 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hi.le (le_of_not_gt hn)
    linarith
  · rintro ⟨h0, h1, h2⟩
    have hsingle : n = PiLp.single 2 (2 : Fin 3) (1 : ℝ) := by
      ext i
      fin_cases i <;> simp [n]
    have hn : ‖n‖ = 1 := by simp only [hsingle, PiLp.norm_single, norm_one]
    have hv : D = D 2 • n := by
      ext i
      fin_cases i <;> simp [n, h0, h1]
    have hnorm : ‖D‖ = D 2 := by
      calc
        ‖D‖ = ‖D 2 • n‖ := congrArg norm hv
        _ = D 2 := by rw [norm_smul, hn, Real.norm_eq_abs, abs_of_pos h2, mul_one]
    calc
      ‖D‖⁻¹ • D = (D 2)⁻¹ • (D 2 • n) := by
        rw [hnorm]
        exact congrArg (fun v : TargetLinkingGaussMap.E3 => (D 2)⁻¹ • v) hv
      _ = n := by rw [smul_smul, inv_mul_cancel₀ h2.ne', one_smul]

variable (m : ℕ) (hm : 0 < m) (η : ℝ) (hη : 0 < η)

local notation "w" => chosenWidth m hm η hη

/-- The genuine common cap is a literal graph-height-zero point at the same width. -/
theorem standardBand_collar_height_zero (t : unitInterval)
    (ht : (t : ℝ) ≤ commonCollar m hm ∨ 1 - commonCollar m hm ≤ (t : ℝ)) :
    standardBand m hm 0 t (w : ℝ) 2 = 0 := by
  rw [standardBand_collar_eq_graphRibbon m hm η hη 0 t ht]
  simp [graphRibbon]

/-- In the compact middle, even both horizontal coordinates cannot agree with
an arbitrary point of the whole flattened original Bowl. -/
theorem standardBand_middle_xy_ne_flatBowl (t : unitInterval) (p : R3)
    (hp : p ∈ negativeBowlSet m hm)
    (hta : commonCollar m hm ≤ (t : ℝ))
    (htb : (t : ℝ) ≤ 1 - commonCollar m hm) :
    ¬ ((verticalScale 0 p - standardBand m hm 0 t (w : ℝ)) 0 = 0 ∧
      (verticalScale 0 p - standardBand m hm 0 t (w : ℝ)) 1 = 0) := by
  rintro ⟨hx, hy⟩
  apply chosenWidth_avoids_flatBowl m hm η hη (collaredStandardLoop m hm t) t hta htb
  refine ⟨p, hp, ?_⟩
  have hx' : p 0 = standardBand m hm 0 t (w : ℝ) 0 := by
    apply sub_eq_zero.mp
    simpa only [Pi.sub_apply, verticalScale, Matrix.cons_val_zero] using hx
  have hy' : p 1 = standardBand m hm 0 t (w : ℝ) 1 := by
    apply sub_eq_zero.mp
    simpa only [Pi.sub_apply, verticalScale, Matrix.cons_val_one,
      Matrix.cons_val_zero] using hy
  ext i
  fin_cases i
  · simpa [flatPhaseBand, verticalScale, standardBand] using hx'
  · simpa [flatPhaseBand, verticalScale, standardBand] using hy'
  · simp [flatPhaseBand, verticalScale]

/-- The actual SECOND-minus-FIRST difference cannot point north when SECOND
is any point of the whole flat original Bowl. Every time, including both
endpoints and their closed collars, is covered internally. -/
theorem flatBowl_sub_standardBand_not_north (t : unitInterval) (p : R3)
    (hp : p ∈ negativeBowlSet m hm) :
    ¬ ((verticalScale 0 p - standardBand m hm 0 t (w : ℝ)) 0 = 0 ∧
      (verticalScale 0 p - standardBand m hm 0 t (w : ℝ)) 1 = 0 ∧
      0 < (verticalScale 0 p - standardBand m hm 0 t (w : ℝ)) 2) := by
  by_cases ht : (t : ℝ) ≤ commonCollar m hm ∨ 1 - commonCollar m hm ≤ (t : ℝ)
  · rintro ⟨_, _, hz⟩
    have hband := standardBand_collar_height_zero m hm η hη t ht
    have hflat : verticalScale 0 p 2 = 0 := by simp [verticalScale]
    simp only [Pi.sub_apply, hband, hflat, sub_self, lt_self_iff_false] at hz
  · have hta : commonCollar m hm ≤ (t : ℝ) :=
      le_of_lt (lt_of_not_ge (fun h => ht (Or.inl h)))
    have htb : (t : ℝ) ≤ 1 - commonCollar m hm :=
      le_of_lt (lt_of_not_ge (fun h => ht (Or.inr h)))
    rintro ⟨hx, hy, _⟩
    exact standardBand_middle_xy_ne_flatBowl m hm η hη t p hp hta htb ⟨hx, hy⟩

end KnotHolonomy.ProofExecution20261018.Task0302.FlatNorthFiberExclusion
