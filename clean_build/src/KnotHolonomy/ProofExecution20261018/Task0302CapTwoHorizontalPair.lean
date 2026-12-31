import KnotHolonomy.ProofExecution20261018.Task0302CapTwoScalarRoot

/-! Actual cap2 raw point at y=0 and a unique full-closed-cap/core horizontal pair.
The pair predicate imposes no radial or active condition on a competitor. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
namespace KnotHolonomy.ProofExecution20261018.Task0302.CapTwoHorizontalPair
open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine DoubleTwistSeifertPositiveBandSurface
open DoubleTwistSeifertCarrierEndTrimming DoubleTwistSeifertPositivePortMotion
open DoubleTwistSeifertGlobalPortSources OffDiagonalTenShear
variable (m : ℕ) (hm : 0 < m)

private theorem endClock_two_deriv_zero : deriv (endClock m hm 2) 0 = 0 := by
  have he : (fun y : ℝ => endClock m hm 2 (-y)) = endClock m hm 2 := by
    funext y
    rw [endClock_formula, endClock_formula, capGap_even]
  have hd : deriv (endClock m hm 2) 0 = -deriv (endClock m hm 2) 0 := by
    calc
      _ = deriv (fun y : ℝ => endClock m hm 2 (-y)) 0 := by rw [he]
      _ = _ := by simpa only [neg_zero] using deriv_comp_neg (endClock m hm 2) (0 : ℝ)
  linarith

/-- Original generated normal, original raw time, and every real epsilon. -/
theorem capTwo_rawNormalOffset_zero (ε : ℝ) :
    KnotHolonomy.Handoff20261011.TargetSeifertPairing.rawNormalOffset m hm (-ε)
      (bowlInclusion m hm (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
        (portSource m hm 2 0))) = ![portX m hm 2 0 + ε, -2, 0] := by
  have h0 : (0 : ℝ) ∈ Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2) := by
    constructor <;> linarith [endRadius_pos m hm (2 : Fin 4)]
  simpa [endClock_two_deriv_zero m hm] using
    PortTwoCoordinates.capTwo_rawNormalOffset_coordinates m hm ε 0 h0

/-- All original closed-cap/core horizontal pairs are uniquely determined and point upward. -/
theorem exists_unique_capTwo_horizontal_pair : ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioo 0 δ,
    (∃! q : ℝ × unitInterval,
      q.1 ∈ Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2) ∧
        let p := KnotHolonomy.Handoff20261011.TargetSeifertPairing.rawNormalOffset m hm (-ε)
          (bowlInclusion m hm (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
            (portSource m hm 2 q.1)))
        let c := portTwoShearRemoval m hm 1
          (physicalCorePath m hm 1 q.2 : DoubleTwistSeifertPositiveBandSurface.Space)
        p 0 = c 0 ∧ p 1 = c 1) ∧
    (∀ q : ℝ × unitInterval,
      q.1 ∈ Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2) →
        let p := KnotHolonomy.Handoff20261011.TargetSeifertPairing.rawNormalOffset m hm (-ε)
          (bowlInclusion m hm (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
            (portSource m hm 2 q.1)))
        let c := portTwoShearRemoval m hm 1
          (physicalCorePath m hm 1 q.2 : DoubleTwistSeifertPositiveBandSurface.Space)
        p 0 = c 0 → p 1 = c 1 → 0 < (c - p) 2) := by
  obtain ⟨δClock, hδClock, hClock⟩ := CapTwoClock.exists_capTwo_horizontal_clock_annulus m hm
  refine ⟨min δClock (rootRadius m hm), lt_min hδClock (rootRadius_pos m hm), ?_⟩
  intro ε hε
  have hεClock : ε ∈ Ioo 0 δClock := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have hερ : ε ∈ Ioo 0 (rootRadius m hm) := ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩
  let p : ℝ → DoubleTwistSeifertPositiveBandSurface.Space := fun y =>
    KnotHolonomy.Handoff20261011.TargetSeifertPairing.rawNormalOffset m hm (-ε)
      (bowlInclusion m hm (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
        (portSource m hm 2 y)))
  let c : unitInterval → DoubleTwistSeifertPositiveBandSurface.Space := fun t =>
    portTwoShearRemoval m hm 1
      (physicalCorePath m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space)
  let P : ℝ × unitInterval → Prop := fun q =>
    q.1 ∈ Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2) ∧
      p q.1 0 = c q.2 0 ∧ p q.1 1 = c q.2 1
  change (∃! q : ℝ × unitInterval, P q) ∧
    ∀ q : ℝ × unitInterval,
      q.1 ∈ Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2) →
      p q.1 0 = c q.2 0 → p q.1 1 = c q.2 1 → 0 < (c q.2 - p q.1) 2
  have hlocal (q : ℝ × unitInterval) (hq : P q) : q.1 = 0 ∧
      (lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth) * (q.2 : ℝ) ∈
        Ioo (rootRadius m hm / 2) (rootRadius m hm) ∧ 0 < (c q.2 - p q.1) 2 := by
    change q.1 ∈ Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2) ∧
      p q.1 0 = c q.2 0 ∧ p q.1 1 = c q.2 1 at hq
    rcases hq with ⟨hy, hp0, hp1⟩
    have hl := hClock ε hεClock q.1 hy q.2 hp0 hp1
    rcases hl with ⟨hy0, hactive, hlo, hhi, hangle, heps, hvec, hpos⟩
    exact ⟨hy0, ⟨hlo, hhi⟩, hpos⟩
  have hpzero : p 0 = ![portX m hm 2 0 + ε, -2, 0] := capTwo_rawNormalOffset_zero m hm ε
  have hp00 : p 0 0 = portX m hm 2 0 + ε :=
    congrArg (fun v : DoubleTwistSeifertPositiveBandSurface.Space => v 0) hpzero
  have hp01 : p 0 1 = -2 :=
    congrArg (fun v : DoubleTwistSeifertPositiveBandSurface.Space => v 1) hpzero
  have hp02 : p 0 2 = 0 :=
    congrArg (fun v : DoubleTwistSeifertPositiveBandSurface.Space => v 2) hpzero
  have h0 : (0 : ℝ) ∈ Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2) := by
    constructor <;> linarith [endRadius_pos m hm (2 : Fin 4)]
  obtain ⟨t, ht, hunique⟩ := CapTwoScalarRoot.exists_unique_capTwo_core_level m hm ε hερ
  change (lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth) * (t : ℝ) ∈
      Ioo (rootRadius m hm / 2) (rootRadius m hm) ∧
    c t 0 = portX m hm 2 0 + ε ∧ c t 1 = -2 ∧ 0 < c t 2 at ht
  constructor
  · refine ⟨(0, t), ⟨h0, hp00.trans ht.2.1.symm, hp01.trans ht.2.2.1.symm⟩, ?_⟩
    intro q hq
    have hl := hlocal q hq
    have hpx : p q.1 0 = portX m hm 2 0 + ε :=
      (congrArg (fun y : ℝ => p y 0) hl.1).trans hp00
    have hpy : p q.1 1 = -2 :=
      (congrArg (fun y : ℝ => p y 1) hl.1).trans hp01
    have hpz : p q.1 2 = 0 :=
      (congrArg (fun y : ℝ => p y 2) hl.1).trans hp02
    have hcx : c q.2 0 = portX m hm 2 0 + ε := hq.2.1.symm.trans hpx
    have hcy : c q.2 1 = -2 := hq.2.2.symm.trans hpy
    have hcz : 0 < c q.2 2 := by
      have hd := hl.2.2
      change 0 < c q.2 2 - p q.1 2 at hd
      simpa only [hpz, sub_zero] using hd
    have hqt : q.2 = t := hunique q.2 ⟨hl.2.1, hcx, hcy, hcz⟩
    exact Prod.ext hl.1 hqt
  · intro q hy hp0 hp1
    exact (hlocal q ⟨hy, hp0, hp1⟩).2.2

#check capTwo_rawNormalOffset_zero
#check exists_unique_capTwo_horizontal_pair
#print axioms capTwo_rawNormalOffset_zero
#print axioms exists_unique_capTwo_horizontal_pair
#print capTwo_rawNormalOffset_zero
#print exists_unique_capTwo_horizontal_pair
end KnotHolonomy.ProofExecution20261018.Task0302.CapTwoHorizontalPair
