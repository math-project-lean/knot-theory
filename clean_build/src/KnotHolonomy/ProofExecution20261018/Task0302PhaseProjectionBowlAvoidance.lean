import KnotHolonomy.ProofExecution20261018.Task0302UniformPhaseBowlAvoidance
import KnotHolonomy.ProofExecution20261018.Task0302BowlVerticalFlattening

/-!
# The actual small phase strip also avoids the whole Bowl in xy projection

The genuine slit has a planar projection gap from the original five-cell
Bowl carrier. Compactness extends this gap to every transverse unit phase
of the original finite-width strip on a compact middle interval. This
stronger projection statement applies to every vertical Bowl scale,
including scale zero, and can exclude mixed Bowl fibres for the north pole.
It does not assert a complete fibre classification or a Gauss degree.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.PhaseProjectionBowlAvoidance

open KnotHolonomy.Geometry KnotHolonomy.Family
open DoubleTwistSeifertNegativeBowl
open BowlSlitBinding ActualFoldStraightening ReferenceGraphRibbon
open BowlVerticalFlattening UniformPhaseBowlAvoidance

local notation "R3" => Fin 3 → ℝ
variable (m : ℕ) (hm : 0 < m)

private theorem flat_continuous : Continuous (verticalScale 0 : R3 → R3) :=
  (verticalScale_joint_smooth.continuous).comp
    (continuous_const.prodMk continuous_id)

def flatBowl : Set R3 := verticalScale 0 '' negativeBowlSet m hm

theorem flatBowl_isCompact : IsCompact (flatBowl m hm) :=
  (negativeBowlSet_isCompact m hm).image flat_continuous

theorem flatBowl_isClosed : IsClosed (flatBowl m hm) := (flatBowl_isCompact m hm).isClosed

/-- Actual finite-width xy coordinates, included in the actual height-zero plane. -/
def flatPhaseBand (z : Circle) (t : unitInterval) (y : ℝ) : R3 :=
  verticalScale 0 (phaseBand m hm 0 z t y)

theorem flatPhaseBand_joint_continuous :
    Continuous (fun q : Circle × unitInterval × ℝ => flatPhaseBand m hm q.1 q.2.1 q.2.2) := by
  have hQ : Continuous (fun q : Circle × unitInterval × ℝ =>
      ((0 : ℝ), q.1, q.2.1, q.2.2)) := by fun_prop
  have hP : Continuous (fun q : Circle × unitInterval × ℝ =>
      phaseBand m hm 0 q.1 q.2.1 q.2.2) :=
    Continuous.comp
      (g := fun q : ℝ × Circle × unitInterval × ℝ =>
        phaseBand m hm q.1 q.2.1 q.2.2.1 q.2.2.2)
      (f := fun q : Circle × unitInterval × ℝ => ((0 : ℝ), q.1, q.2.1, q.2.2))
      (phaseBand_joint_continuous m hm) hQ
  exact Continuous.comp (g := (verticalScale 0 : R3 → R3))
    (f := fun q : Circle × unitInterval × ℝ => phaseBand m hm 0 q.1 q.2.1 q.2.2)
    flat_continuous hP

theorem flatPhaseBand_zero (z : Circle) (t : unitInterval) :
    flatPhaseBand m hm z t 0 = originalZeroSlitStrip m hm ((t : ℝ), 0) := by
  unfold flatPhaseBand
  rw [phaseBand_zero, graphRibbon_zero]
  exact verticalScale_originalZeroSlitStrip m hm 0 t 0
    (by simpa using (slitHalfWidth_pos m hm).le)

theorem verticalScale_zero_phaseBand (κ : ℝ) (z : Circle) (t : unitInterval) (y : ℝ) :
    verticalScale 0 (phaseBand m hm κ z t y) = flatPhaseBand m hm z t y := by
  ext i
  fin_cases i <;> simp [flatPhaseBand, verticalScale, phaseBand]

theorem verticalScale_zero_comp (ρ : ℝ) (p : R3) :
    verticalScale 0 (verticalScale ρ p) = verticalScale 0 p := by
  ext i
  fin_cases i <;> simp [verticalScale]

private def middleParameters (a : ℝ) : Set (Circle × unitInterval) :=
  {q | a ≤ (q.2 : ℝ) ∧ (q.2 : ℝ) ≤ 1 - a}

private theorem middleParameters_isCompact (a : ℝ) : IsCompact (middleParameters a) := by
  have ht : Continuous (fun q : Circle × unitInterval => (q.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  exact ((isClosed_le continuous_const ht).inter
    (isClosed_le ht continuous_const)).isCompact

/-- The actual planar slit gap supplies one positive width for every phase.
No desired projection avoidance or Bowl contribution is an input. -/
theorem exists_uniform_flatPhaseBand_avoids_flatBowl (a : ℝ) (ha : 0 < a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (z : Circle) (t : unitInterval) (y : ℝ),
      a ≤ (t : ℝ) → (t : ℝ) ≤ 1 - a → |y| < ε →
        flatPhaseBand m hm z t y ∉ flatBowl m hm := by
  have hQ : Continuous (fun q : (Circle × unitInterval) × ℝ =>
      (q.1.1, q.1.2, q.2)) := by fun_prop
  have hF : Continuous (fun q : (Circle × unitInterval) × ℝ =>
      flatPhaseBand m hm q.1.1 q.1.2 q.2) :=
    Continuous.comp
      (g := fun q : Circle × unitInterval × ℝ => flatPhaseBand m hm q.1 q.2.1 q.2.2)
      (f := fun q : (Circle × unitInterval) × ℝ => (q.1.1, q.1.2, q.2))
      (flatPhaseBand_joint_continuous m hm) hQ
  have hzero : ∀ q ∈ middleParameters a, flatPhaseBand m hm q.1 q.2 0 ∉ flatBowl m hm := by
    intro q hq
    rw [flatPhaseBand_zero]
    apply originalZeroSlitStrip_interior_not_mem_verticalBowl m hm 0 (q.2 : ℝ) 0
    · exact ⟨ha.trans_le hq.1, hq.2.trans_lt (by linarith)⟩
    · simpa using (slitHalfWidth_pos m hm).le
  obtain ⟨ε, hε, hsep⟩ := exists_uniform_width_of_compact
    (middleParameters a) (middleParameters_isCompact a)
    (flatBowl m hm) (flatBowl_isClosed m hm)
    (fun q : (Circle × unitInterval) × ℝ => flatPhaseBand m hm q.1.1 q.1.2 q.2) hF hzero
  exact ⟨ε, hε, fun z t y hta htb hy => hsep (z, t) y ⟨hta, htb⟩ hy⟩

/-- Projection avoidance excludes the whole vertically scaled Bowl at every
real scale and every graph height, since vertical scaling preserves xy. -/
theorem exists_uniform_phaseBand_avoids_verticalBowl (a : ℝ) (ha : 0 < a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (κ ρ : ℝ) (z : Circle) (t : unitInterval) (y : ℝ),
      a ≤ (t : ℝ) → (t : ℝ) ≤ 1 - a → |y| < ε →
        phaseBand m hm κ z t y ∉ verticalScale ρ '' negativeBowlSet m hm := by
  obtain ⟨ε, hε, hsep⟩ := exists_uniform_flatPhaseBand_avoids_flatBowl m hm a ha
  refine ⟨ε, hε, ?_⟩
  intro κ ρ z t y hta htb hy
  rintro ⟨p, hp, he⟩
  apply hsep z t y hta htb hy
  refine ⟨p, hp, ?_⟩
  have h := congrArg (verticalScale 0) he
  rw [verticalScale_zero_comp, verticalScale_zero_phaseBand] at h
  exact h

end KnotHolonomy.ProofExecution20261018.Task0302.PhaseProjectionBowlAvoidance
