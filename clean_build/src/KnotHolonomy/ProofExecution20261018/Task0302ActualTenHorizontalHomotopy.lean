import KnotHolonomy.ProofExecution20261018.Task0302CapTwoHorizontalPair

/-! Actual cap2 horizontal difference and its direct puncture-preserving straightline homotopy.
No ordered-clock orientation, relative homology map, degree, or numeric10 is asserted here. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
open scoped ContDiff
namespace KnotHolonomy.ProofExecution20261018.Task0302.ActualTenHorizontalHomotopy
open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine DoubleTwistSeifertPositiveBandSurface
open DoubleTwistSeifertCarrierEndTrimming DoubleTwistSeifertPositivePortMotion
open DoubleTwistSeifertGlobalPortSources OffDiagonalTenShear

private theorem cutoff_bounds (ρ s : ℝ) :
    0 ≤ DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ s ∧
      DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ s ≤ 1 := by
  dsimp [DoubleTwistSeifertGlobalPortRotation.radialCutoff]
  constructor <;> linarith [Real.smoothTransition.le_one ((s - ρ^2 / 4) / (3 * ρ^2 / 4)),
    Real.smoothTransition.nonneg ((s - ρ^2 / 4) / (3 * ρ^2 / 4))]

private theorem cutoff_cos_pos (ρ : ℝ) (hρ : 0 < ρ) (r : ℝ) (hr : ρ / 2 < r) :
    0 < Real.cos ((Real.pi / 2) * DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (r^2)) := by
  have hr0 : 0 < r := by linarith
  have hD : 0 < 3 * ρ^2 / 4 := by positivity
  have hprod : 0 < (r - ρ / 2) * (r + ρ / 2) := mul_pos (by linarith) (by linarith)
  have hu : 0 < (r^2 - ρ^2 / 4) / (3 * ρ^2 / 4) :=
    div_pos (by nlinarith [hprod]) hD
  have hST := Real.smoothTransition.pos_of_pos hu
  have hψ := cutoff_bounds ρ (r^2)
  have hψlt : DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (r^2) < 1 := by
    dsimp [DoubleTwistSeifertGlobalPortRotation.radialCutoff]
    linarith [hST]
  have hupper : (Real.pi / 2) * DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (r^2) <
      Real.pi / 2 := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hψlt (by positivity : 0 < Real.pi / 2)
  have hlower : 0 ≤ (Real.pi / 2) * DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (r^2) :=
    mul_nonneg (by positivity) hψ.1
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hupper⟩

private theorem actual_scalar_strictMono (ρ : ℝ) (hρ : 0 < ρ) :
    StrictMonoOn (fun r : ℝ => r * Real.cos (-(Real.pi / 2) *
      DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (r^2))) (Icc (ρ / 2) ρ) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have hb0 : 0 ≤ b := by linarith [hb.1]
  have hprod : 0 ≤ (b - a) * (b + a) := mul_nonneg (by linarith) (by linarith)
  have hsq : a^2 ≤ b^2 := by nlinarith [hprod]
  have harg : (a^2 - ρ^2 / 4) / (3 * ρ^2 / 4) ≤
      (b^2 - ρ^2 / 4) / (3 * ρ^2 / 4) :=
    div_le_div_of_nonneg_right (sub_le_sub_right hsq _) (by positivity)
  have hST := Real.smoothTransition.monotone harg
  have hψ : DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (b^2) ≤
      DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (a^2) := by
    dsimp [DoubleTwistSeifertGlobalPortRotation.radialCutoff]
    linarith [hST]
  have hA := cutoff_bounds ρ (a^2)
  have hB := cutoff_bounds ρ (b^2)
  have hA0 : 0 ≤ (Real.pi / 2) * DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (a^2) :=
    mul_nonneg (by positivity) hA.1
  have hB0 : 0 ≤ (Real.pi / 2) * DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (b^2) :=
    mul_nonneg (by positivity) hB.1
  have hA1 : (Real.pi / 2) * DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (a^2) ≤ Real.pi / 2 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hA.2 (by positivity : 0 ≤ Real.pi / 2)
  have hB1 : (Real.pi / 2) * DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (b^2) ≤ Real.pi / 2 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hB.2 (by positivity : 0 ≤ Real.pi / 2)
  have horder := mul_le_mul_of_nonneg_left hψ (by positivity : 0 ≤ Real.pi / 2)
  have hcos : Real.cos ((Real.pi / 2) * DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (a^2)) ≤
      Real.cos ((Real.pi / 2) * DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (b^2)) :=
    Real.antitoneOn_cos ⟨hB0, by linarith [Real.pi_pos]⟩ ⟨hA0, by linarith [Real.pi_pos]⟩ horder
  have hcosb := cutoff_cos_pos ρ hρ b (lt_of_le_of_lt ha.1 hab)
  have hmul := (mul_le_mul_of_nonneg_left hcos ha0).trans_lt
    (mul_lt_mul_of_pos_right hab hcosb)
  simpa only [neg_mul, Real.cos_neg] using hmul

private theorem endClock_two_deriv_zero (m : ℕ) (hm : 0 < m) :
    deriv (endClock m hm 2) 0 = 0 := by
  have he : (fun y : ℝ => endClock m hm 2 (-y)) = endClock m hm 2 := by
    funext y
    rw [endClock_formula, endClock_formula, capGap_even]
  have hd : deriv (endClock m hm 2) 0 = -deriv (endClock m hm 2) 0 := by
    calc
      _ = deriv (fun y : ℝ => endClock m hm 2 (-y)) 0 := by rw [he]
      _ = _ := by simpa only [neg_zero] using deriv_comp_neg (endClock m hm 2) (0 : ℝ)
  linarith

private theorem convex_scalar_ne_zero (a b τ : ℝ) (hab : 0 < a * b)
    (hτ : τ ∈ Icc (0 : ℝ) 1) : (1 - τ) * a + τ * b ≠ 0 := by
  rcases mul_pos_iff.mp hab with h | h
  · by_cases ht : τ < 1
    · have h₁ := mul_pos (by linarith : 0 < 1 - τ) h.1
      have h₂ := mul_nonneg hτ.1 h.2.le
      linarith
    · have ht1 : τ = 1 := by linarith [hτ.2]
      simpa only [ht1, sub_self, zero_mul, one_mul, zero_add] using ne_of_gt h.2
  · by_cases ht : τ < 1
    · have h₁ := mul_neg_of_pos_of_neg (by linarith : 0 < 1 - τ) h.1
      have h₂ := mul_nonpos_of_nonneg_of_nonpos hτ.1 h.2.le
      linarith
    · have ht1 : τ = 1 := by linarith [hτ.2]
      simpa only [ht1, sub_self, zero_mul, one_mul, zero_add] using ne_of_lt h.2

private theorem actual_core_xy (m : ℕ) (hm : 0 < m) (u : unitInterval)
    (hu : (lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth) * (u : ℝ) ∈
      Icc (rootRadius m hm / 2) (rootRadius m hm)) :
    let r := (lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth) * (u : ℝ)
    let c := portTwoShearRemoval m hm 1
      (physicalCorePath m hm 1 u : DoubleTwistSeifertPositiveBandSurface.Space)
    c 0 = portX m hm 2 0 + r * Real.cos (-(Real.pi / 2) *
      DoubleTwistSeifertGlobalPortRotation.radialCutoff (rootRadius m hm) (r^2)) ∧
      c 1 = -2 := by
  have hc := CapTwoActiveInterval.portTwoRemoved_physicalCore1_interval_coordinates m hm u hu
  dsimp only at hc
  rcases hc with ⟨hθ, hc⟩
  rw [hθ] at hc
  constructor
  · simpa only [Matrix.cons_val_zero] using congrArg
      (fun v : DoubleTwistSeifertPositiveBandSurface.Space => v 0) hc
  · have h1 := congrArg (fun v : DoubleTwistSeifertPositiveBandSurface.Space => v 1) hc
    change portTwoShearRemoval m hm 1
      (physicalCorePath m hm 1 u : DoubleTwistSeifertPositiveBandSurface.Space) 1 = -2 at h1
    exact h1

private theorem actual_horizontal_xy (m : ℕ) (hm : 0 < m) (ε y : ℝ)
    (hy : y ∈ Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2))
    (u : unitInterval)
    (hu : (lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth) * (u : ℝ) ∈
      Icc (rootRadius m hm / 2) (rootRadius m hm)) :
    let r := (lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth) * (u : ℝ)
    let d := deriv (endClock m hm 2) y
    let k := Real.sqrt (1 + d^2)
    let p := KnotHolonomy.Handoff20261011.TargetSeifertPairing.rawNormalOffset m hm (-ε)
      (bowlInclusion m hm (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
        (portSource m hm 2 y)))
    let c := portTwoShearRemoval m hm 1
      (physicalCorePath m hm 1 u : DoubleTwistSeifertPositiveBandSurface.Space)
    (c - p) 0 = portX m hm 2 0 + r * Real.cos (-(Real.pi / 2) *
      DoubleTwistSeifertGlobalPortRotation.radialCutoff (rootRadius m hm) (r^2)) -
        (portX m hm 2 y + ε / k) ∧
      (c - p) 1 = -(y - ε * d / k) := by
  have hc := actual_core_xy m hm u hu
  have hp := PortTwoCoordinates.capTwo_rawNormalOffset_coordinates m hm ε y hy
  dsimp only at hc ⊢
  constructor
  · change (portTwoShearRemoval m hm 1
      (physicalCorePath m hm 1 u : DoubleTwistSeifertPositiveBandSurface.Space)) 0 - (KnotHolonomy.Handoff20261011.TargetSeifertPairing.rawNormalOffset m hm (-ε)
      (bowlInclusion m hm (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
        (portSource m hm 2 y)))) 0 = _
    rw [hc.1, hp]
    rfl
  · change (portTwoShearRemoval m hm 1
      (physicalCorePath m hm 1 u : DoubleTwistSeifertPositiveBandSurface.Space)) 1 - (KnotHolonomy.Handoff20261011.TargetSeifertPairing.rawNormalOffset m hm (-ε)
      (bowlInclusion m hm (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
        (portSource m hm 2 y)))) 1 = _
    rw [hc.2, hp]
    change -2 - (-2 + y - ε * deriv (endClock m hm 2) y /
      Real.sqrt (1 + (deriv (endClock m hm 2) y)^2)) =
      -(y - ε * deriv (endClock m hm 2) y / Real.sqrt (1 + (deriv (endClock m hm 2) y)^2))
    ring

/-- The two original scalars have the signs needed for a direct straightline homotopy. -/
theorem exists_actual_scalar_signs (m : ℕ) (hm : 0 < m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioo 0 δ,
      let ρ := rootRadius m hm
      let f := fun r : ℝ => r * Real.cos (-(Real.pi / 2) *
        DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (r^2))
      let h := fun y : ℝ => y - ε * deriv (endClock m hm 2) y /
        Real.sqrt (1 + (deriv (endClock m hm 2) y)^2)
      ∃ rstar : ℝ, rstar ∈ Ioo (ρ / 2) ρ ∧ f rstar = ε ∧ h 0 = 0 ∧
        (∀ y ∈ Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2),
          y ≠ 0 → 0 < y * h y) ∧
        (∀ r ∈ Icc (ρ / 2) ρ, r ≠ rstar → 0 < (r - rstar) * (f r - ε)) := by
  obtain ⟨δY, hδY, hY⟩ := CapTwoYRoot.exists_capTwo_y_root_zero m hm
  let δ := min δY (rootRadius m hm)
  have hδ : 0 < δ := lt_min hδY (rootRadius_pos m hm)
  refine ⟨δ, hδ, ?_⟩
  intro ε hε
  have hεY : ε ∈ Ioo 0 δY := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
  have hερ : ε ∈ Ioo 0 (rootRadius m hm) :=
    ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩
  obtain ⟨rstar, hrstar, _⟩ := CapTwoScalarRoot.exists_unique_radial_scalar_root
    (rootRadius m hm) (rootRadius_pos m hm) ε hερ
  refine ⟨rstar, hrstar.1, hrstar.2, ?_, ?_, ?_⟩
  · simp only [endClock_two_deriv_zero m hm, mul_zero, zero_div, sub_self]
  · intro y hy hyne
    let a := deriv (endClock m hm 2) y / Real.sqrt (1 + (deriv (endClock m hm 2) y)^2)
    have he (τ : ℝ) : y - τ * deriv (endClock m hm 2) y /
        Real.sqrt (1 + (deriv (endClock m hm 2) y)^2) = y - τ * a := by
      dsimp [a]
      ring
    by_contra hbad
    have hbad' : y * (y - ε * a) ≤ 0 := by
      change ¬ 0 < y * (y - ε * deriv (endClock m hm 2) y /
        Real.sqrt (1 + (deriv (endClock m hm 2) y)^2)) at hbad
      rw [he ε] at hbad
      exact le_of_not_gt hbad
    let F : ℝ → ℝ := fun τ => -y * (y - τ * a)
    have hF : Continuous F := by fun_prop
    have hF0 : F 0 < 0 := by
      dsimp [F]
      nlinarith [sq_pos_of_ne_zero hyne]
    have hFε : 0 ≤ F ε := by dsimp [F]; nlinarith [hbad']
    obtain ⟨τ, hτ, hFτ⟩ := intermediate_value_Icc hε.1.le hF.continuousOn ⟨hF0.le, hFε⟩
    have hτne : τ ≠ 0 := by
      intro hz
      rw [hz] at hFτ
      exact (ne_of_lt hF0) hFτ
    have hτpos : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hτne)
    have hz : y - τ * deriv (endClock m hm 2) y /
        Real.sqrt (1 + (deriv (endClock m hm 2) y)^2) = 0 := by
      rw [he τ]
      change -y * (y - τ * a) = 0 at hFτ
      exact (mul_eq_zero.mp hFτ).resolve_left (neg_ne_zero.mpr hyne)
    exact hyne (hY τ ⟨hτpos, lt_of_le_of_lt hτ.2 hεY.2⟩ y hy hz)
  · intro r hr hrne
    have hs : rstar ∈ Icc (rootRadius m hm / 2) (rootRadius m hm) :=
      ⟨hrstar.1.1.le, hrstar.1.2.le⟩
    have hmono := actual_scalar_strictMono (rootRadius m hm) (rootRadius_pos m hm)
    rcases lt_trichotomy r rstar with hlt | heq | hgt
    · have hf := hmono hr hs hlt
      dsimp only at hf
      rw [hrstar.2] at hf
      exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr hf)
    · exact (hrne heq).elim
    · have hf := hmono hs hr hgt
      dsimp only at hf
      rw [hrstar.2] at hf
      exact mul_pos (sub_pos.mpr hgt) (sub_pos.mpr hf)

/-- The literal actual horizontal difference has a continuous straightline puncture homotopy. -/
theorem exists_actual_horizontal_homotopy (m : ℕ) (hm : 0 < m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioo 0 δ,
      let ρ := rootRadius m hm
      let Δ := lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth
      let f := fun r : ℝ => r * Real.cos (-(Real.pi / 2) *
        DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (r^2))
      let p := fun y : ℝ => KnotHolonomy.Handoff20261011.TargetSeifertPairing.rawNormalOffset m hm (-ε)
        (bowlInclusion m hm (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
          (portSource m hm 2 y)))
      let c := fun u : unitInterval => portTwoShearRemoval m hm 1
        (physicalCorePath m hm 1 u : DoubleTwistSeifertPositiveBandSurface.Space)
      ∃ rstar : ℝ, rstar ∈ Ioo (ρ / 2) ρ ∧ f rstar = ε ∧
        let H := fun z : ℝ × (ℝ × unitInterval) =>
          ![(1 - z.1) * (c z.2.2 - p z.2.1) 0 + z.1 * (Δ * (z.2.2 : ℝ) - rstar),
            (1 - z.1) * (c z.2.2 - p z.2.1) 1 + z.1 * (-z.2.1)]
        ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ
          (Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2) ×ˢ
            {u : unitInterval | Δ * (u : ℝ) ∈ Icc (ρ / 2) ρ})) ∧
        (∀ (y : ℝ) (u : unitInterval),
          H (0, (y, u)) = ![(c u - p y) 0, (c u - p y) 1] ∧
          H (1, (y, u)) = ![Δ * (u : ℝ) - rstar, -y]) ∧
        ∀ τ ∈ Icc (0 : ℝ) 1,
          ∀ y ∈ Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2),
          ∀ u : unitInterval, Δ * (u : ℝ) ∈ Icc (ρ / 2) ρ →
          (H (τ, (y, u)) = 0 ↔ y = 0 ∧ Δ * (u : ℝ) = rstar) := by
  obtain ⟨δ, hδ, hsign⟩ := exists_actual_scalar_signs m hm
  refine ⟨δ, hδ, ?_⟩
  intro ε hε
  let ρ := rootRadius m hm
  let Δ := lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth
  let f := fun r : ℝ => r * Real.cos (-(Real.pi / 2) *
    DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (r^2))
  let p := fun y : ℝ => KnotHolonomy.Handoff20261011.TargetSeifertPairing.rawNormalOffset m hm (-ε)
    (bowlInclusion m hm (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
      (portSource m hm 2 y)))
  let c := fun u : unitInterval => portTwoShearRemoval m hm 1
    (physicalCorePath m hm 1 u : DoubleTwistSeifertPositiveBandSurface.Space)
  obtain ⟨rstar, hrstar, hroot, hzero, hY, hR⟩ := hsign ε hε
  change f rstar = ε at hroot
  refine ⟨rstar, hrstar, hroot, ?_⟩
  let H := fun z : ℝ × (ℝ × unitInterval) =>
    ![(1 - z.1) * (c z.2.2 - p z.2.1) 0 + z.1 * (Δ * (z.2.2 : ℝ) - rstar),
      (1 - z.1) * (c z.2.2 - p z.2.1) 1 + z.1 * (-z.2.1)]
  let d := deriv (endClock m hm 2)
  let k := fun y : ℝ => Real.sqrt (1 + (d y)^2)
  let G := fun z : ℝ × (ℝ × unitInterval) =>
    ![(1 - z.1) * (portX m hm 2 0 + f (Δ * (z.2.2 : ℝ)) -
        (portX m hm 2 z.2.1 + ε / k z.2.1)) + z.1 * (Δ * (z.2.2 : ℝ) - rstar),
      (1 - z.1) * (-(z.2.1 - ε * d z.2.1 / k z.2.1)) + z.1 * (-z.2.1)]
  have hxy (y : ℝ) (hy : y ∈ Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2))
      (u : unitInterval) (hu : Δ * (u : ℝ) ∈ Icc (ρ / 2) ρ) :
      (c u - p y) 0 = portX m hm 2 0 + f (Δ * (u : ℝ)) - (portX m hm 2 y + ε / k y) ∧
        (c u - p y) 1 = -(y - ε * d y / k y) :=
    actual_horizontal_xy m hm ε y hy u hu
  have hG : Continuous G := by
    have hd : Continuous d :=
      (contDiff_infty_iff_deriv.mp (endClock_smooth m hm 2)).2.continuous
    have hf : Continuous f := by
      have hcut : Continuous (fun r : ℝ =>
          DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (r^2)) :=
        (DoubleTwistSeifertGlobalPortRotation.radialCutoff_smooth ρ).continuous.comp'
          (continuous_id.pow 2)
      exact continuous_id.mul (Real.continuous_cos.comp' (continuous_const.mul hcut))
    have ht : Continuous (fun z : ℝ × (ℝ × unitInterval) => z.1) := continuous_fst
    have hy : Continuous (fun z : ℝ × (ℝ × unitInterval) => z.2.1) :=
      continuous_fst.comp' continuous_snd
    have hu : Continuous (fun z : ℝ × (ℝ × unitInterval) => (z.2.2 : ℝ)) :=
      continuous_subtype_val.comp' (continuous_snd.comp' continuous_snd)
    have hΔ : Continuous (fun _ : ℝ × (ℝ × unitInterval) => Δ) := continuous_const
    have hεc : Continuous (fun _ : ℝ × (ℝ × unitInterval) => ε) := continuous_const
    have h1 : Continuous (fun _ : ℝ × (ℝ × unitInterval) => (1 : ℝ)) := continuous_const
    have hX : Continuous (fun _ : ℝ × (ℝ × unitInterval) => portX m hm 2 0) := continuous_const
    have hrs : Continuous (fun _ : ℝ × (ℝ × unitInterval) => rstar) := continuous_const
    have hr := hΔ.mul hu
    have hfr := hf.comp' hr
    have hdy := hd.comp' hy
    have hk : Continuous (fun z : ℝ × (ℝ × unitInterval) => k z.2.1) :=
      Real.continuous_sqrt.comp' (continuous_const.add (hdy.pow 2))
    have hkne (z : ℝ × (ℝ × unitInterval)) : k z.2.1 ≠ 0 := by
      dsimp [k]
      positivity
    have hpx := (portX_smooth m hm 2).continuous.comp' hy
    have hpxraw := hpx.add (hεc.div hk hkne)
    have hhy := hy.sub ((hεc.mul hdy).div hk hkne)
    have hx := ((h1.sub ht).mul ((hX.add hfr).sub hpxraw)).add (ht.mul (hr.sub hrs))
    have hv := ((h1.sub ht).mul hhy.neg).add (ht.mul hy.neg)
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun z : ℝ × (ℝ × unitInterval) =>
        (1 - z.1) * (portX m hm 2 0 + f (Δ * (z.2.2 : ℝ)) -
          (portX m hm 2 z.2.1 + ε / k z.2.1)) + z.1 * (Δ * (z.2.2 : ℝ) - rstar))
      exact hx
    · change Continuous (fun z : ℝ × (ℝ × unitInterval) =>
        (1 - z.1) * (-(z.2.1 - ε * d z.2.1 / k z.2.1)) + z.1 * (-z.2.1))
      exact hv
  refine ⟨?_, ?_, ?_⟩
  · apply hG.continuousOn.congr
    intro z hz
    have hcoords := hxy z.2.1 hz.2.1 z.2.2 hz.2.2
    ext i
    fin_cases i
    · change (1 - z.1) * (c z.2.2 - p z.2.1) 0 + z.1 * (Δ * (z.2.2 : ℝ) - rstar) =
        (1 - z.1) * (portX m hm 2 0 + f (Δ * (z.2.2 : ℝ)) -
          (portX m hm 2 z.2.1 + ε / k z.2.1)) + z.1 * (Δ * (z.2.2 : ℝ) - rstar)
      rw [hcoords.1]
    · change (1 - z.1) * (c z.2.2 - p z.2.1) 1 + z.1 * (-z.2.1) =
        (1 - z.1) * (-(z.2.1 - ε * d z.2.1 / k z.2.1)) + z.1 * (-z.2.1)
      rw [hcoords.2]
  · intro y u
    constructor
    · ext i
      fin_cases i
      · change (1 - (0 : ℝ)) * (c u - p y) 0 + 0 * (Δ * (u : ℝ) - rstar) = (c u - p y) 0
        ring
      · change (1 - (0 : ℝ)) * (c u - p y) 1 + 0 * (-y) = (c u - p y) 1
        ring
    · ext i
      fin_cases i
      · change (1 - (1 : ℝ)) * (c u - p y) 0 + 1 * (Δ * (u : ℝ) - rstar) = Δ * (u : ℝ) - rstar
        ring
      · change (1 - (1 : ℝ)) * (c u - p y) 1 + 1 * (-y) = -y
        ring
  · intro τ hτ y hy u hu
    have hcoords := hxy y hy u hu
    have hcore := actual_core_xy m hm u hu
    have hraw0 : p 0 = ![portX m hm 2 0 + ε, -2, 0] :=
      CapTwoHorizontalPair.capTwo_rawNormalOffset_zero m hm ε
    have hcore0 : c u 0 = portX m hm 2 0 + f (Δ * (u : ℝ)) := hcore.1
    have hcore1 : c u 1 = -2 := hcore.2
    have hDx (hy0 : y = 0) : (c u - p y) 0 = f (Δ * (u : ℝ)) - ε := by
      subst y
      change c u 0 - p 0 0 = f (Δ * (u : ℝ)) - ε
      rw [hraw0, hcore0]
      change portX m hm 2 0 + f (Δ * (u : ℝ)) - (portX m hm 2 0 + ε) =
        f (Δ * (u : ℝ)) - ε
      ring
    have hDy0 (hy0 : y = 0) : (c u - p y) 1 = 0 := by
      subst y
      change c u 1 - p 0 1 = 0
      rw [hraw0, hcore1]
      change (-2 : ℝ) - (-2) = 0
      ring
    constructor
    · intro hz
      have hy0 : y = 0 := by
        by_contra hyne
        have hys := hY y hy hyne
        have hab : 0 < (c u - p y) 1 * (-y) := by
          rw [hcoords.2]
          change 0 < (-(y - ε * deriv (endClock m hm 2) y /
            Real.sqrt (1 + (deriv (endClock m hm 2) y)^2))) * (-y)
          nlinarith [hys]
        have hn := convex_scalar_ne_zero ((c u - p y) 1) (-y) τ hab hτ
        apply hn
        have hv := congrArg (fun v : Fin 2 → ℝ => v 1) hz
        change (1 - τ) * (c u - p y) 1 + τ * (-y) = 0 at hv
        exact hv
      refine ⟨hy0, ?_⟩
      by_contra hrne
      have hrs := hR (Δ * (u : ℝ)) hu hrne
      have hab : 0 < (c u - p y) 0 * (Δ * (u : ℝ) - rstar) := by
        rw [hDx hy0]
        nlinarith [hrs]
      have hn := convex_scalar_ne_zero ((c u - p y) 0) (Δ * (u : ℝ) - rstar) τ hab hτ
      apply hn
      have hv := congrArg (fun v : Fin 2 → ℝ => v 0) hz
      change (1 - τ) * (c u - p y) 0 + τ * (Δ * (u : ℝ) - rstar) = 0 at hv
      exact hv
    · rintro ⟨hy0, hrr⟩
      change Δ * (u : ℝ) = rstar at hrr
      have hx0 : (c u - p y) 0 = 0 := by rw [hDx hy0, hrr, hroot, sub_self]
      have hy0' := hDy0 hy0
      ext i
      fin_cases i
      · change (1 - τ) * (c u - p y) 0 + τ * (Δ * (u : ℝ) - rstar) = 0
        rw [hx0, hrr]
        ring
      · change (1 - τ) * (c u - p y) 1 + τ * (-y) = 0
        rw [hy0', hy0]
        ring

#check exists_actual_scalar_signs
#print axioms exists_actual_scalar_signs
#check exists_actual_horizontal_homotopy
#print axioms exists_actual_horizontal_homotopy
#print exists_actual_scalar_signs
#print exists_actual_horizontal_homotopy
end KnotHolonomy.ProofExecution20261018.Task0302.ActualTenHorizontalHomotopy
