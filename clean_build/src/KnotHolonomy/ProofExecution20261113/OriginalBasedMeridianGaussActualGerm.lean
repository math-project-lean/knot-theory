import KnotHolonomy.ProofExecution20261113.OriginalBasedMeridianGaussNegativePhysicalRay

/-! The actual negative ray of the literal ordered B−A based meridian. The two
period-one quotient clocks are inverted on their interior and the Euclidean
normalization is cancelled in the negative physical third-coordinate chart.
No choice of sign or substitute Gauss map enters this construction. -/
noncomputable section
open Set Function
open scoped Topology unitInterval
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

open KnotHolonomy.Family.SmoothTwistBox (Space)
open KnotHolonomy.Family.DoubleTwistLayout
open KnotHolonomy.Family.DoubleTwistIntervals
open KnotHolonomy.Family.DoubleTwistComplementCover
open KnotHolonomy.Family.DoubleTwistCutMeridians (planeSpatialMap planeSpatialMap_base)
open KnotHolonomy.Family.DoubleTwistComplementInfinity
open KnotHolonomy.Topology.FourPuncturedPlane
open KnotHolonomy.Handoff20261011.TargetLinkingGaussMap
open KnotHolonomy.ProofExecution20261113.OriginalOutgoingGaussCoordinateAddsOnItsActualComplement
open KnotHolonomy.ProofExecution20261113.OriginalBasedMeridianGaussNegativePhysicalRay
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

namespace KnotHolonomy.ProofExecution20261113.OriginalBasedMeridianGaussActualGerm

private def based (m : ℕ) : Path (coverBasePoint m) (coverBasePoint m) :=
  ((meridianLoop 0).map (planeSpatialMap m).continuous).cast
    (planeSpatialMap_base m).symm (planeSpatialMap_base m).symm

private def clockQuotient : OpenPartialHomeomorph (ℝ × ℝ) Torus :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) 0).prod
    (AddCircle.openPartialHomeomorphCoe (1 : ℝ) 0)

private def angle (t : ℝ) : ℝ := 8 * Real.pi * (t - 11 / 16)

private def clockDomain (m : ℕ) : Set (ℝ × ℝ) :=
  ((((clockQuotient.source ∩
    {p | |period m * p.1 - cutClock m 0| < 1/2}) ∩
    {p | (1/2 : ℝ) < p.2}) ∩ {p | p.2 < (3/4 : ℝ)}) ∩
    ((angle ∘ Prod.snd) ⁻¹' Ioo (-(Real.pi / 2)) (Real.pi / 2)))

private theorem clockDomain_open (m : ℕ) : IsOpen (clockDomain m) := by
  have hs : Continuous (fun p : ℝ × ℝ => period m * p.1 - cutClock m 0) :=
    (continuous_const.mul continuous_fst).sub continuous_const
  have ha : Continuous (angle ∘ (Prod.snd : ℝ × ℝ → ℝ)) :=
    continuous_const.mul (continuous_snd.sub continuous_const)
  exact ((((clockQuotient.open_source.inter (isOpen_lt hs.abs continuous_const)).inter
    (isOpen_lt continuous_const continuous_snd)).inter
    (isOpen_lt continuous_snd continuous_const)).inter (isOpen_Ioo.preimage ha))

private def rawAt (m : ℕ) (p : ℝ × ℝ) : Space :=
  ![cutClock m 0 - period m * p.1, (1/4) * Real.sin (angle p.2),
    -(1/4) * Real.cos (angle p.2)]

private def physical (v : Sphere2) : Space :=
  (versionCoordinates .positive).symm (v : E3)

private def depth (v : Sphere2) : ℝ := -(physical v 2)

private def negativeHalf : Set Sphere2 := {v | 0 < depth v}

private def ratios (v : Sphere2) : ℝ × ℝ :=
  (physical v 0 / depth v, physical v 1 / depth v)

private theorem physical_continuous : Continuous physical :=
  (versionCoordinates .positive).symm.continuous.comp continuous_subtype_val

private theorem depth_continuous : Continuous depth :=
  ((continuous_apply (2 : Fin 3)).comp physical_continuous).neg

private theorem negativeHalf_open : IsOpen negativeHalf :=
  isOpen_lt continuous_const depth_continuous

private theorem ratios_continuousOn : ContinuousOn ratios negativeHalf := by
  have h (i : Fin 3) : ContinuousOn (fun v => physical v i) negativeHalf :=
    ((continuous_apply i).comp physical_continuous).continuousOn
  have d : ∀ v ∈ negativeHalf, depth v ≠ 0 := fun _ hv => (show 0 < depth _ from hv).ne'
  exact ((h 0).div depth_continuous.continuousOn d).prodMk
    ((h 1).div depth_continuous.continuousOn d)

private def undoClock (m : ℕ) (v : Sphere2) : ℝ × ℝ :=
  let a := Real.arctan (ratios v).2
  ((cutClock m 0 - (ratios v).1 * Real.cos a / 4) / period m,
    11 / 16 + a / (8 * Real.pi))

private theorem undoClock_continuousOn (m : ℕ) : ContinuousOn (undoClock m) negativeHalf := by
  have ha : ContinuousOn (fun v => Real.arctan (ratios v).2) negativeHalf :=
    Real.continuous_arctan.comp_continuousOn ratios_continuousOn.snd
  have hcos : ContinuousOn (fun v => Real.cos (Real.arctan (ratios v).2)) negativeHalf :=
    Real.continuous_cos.comp_continuousOn ha
  unfold undoClock
  exact ((continuousOn_const.sub ((ratios_continuousOn.fst.mul hcos).div_const _)).div_const _).prodMk
    (continuousOn_const.add (ha.div_const _))

private abbrev ClockFormula (m : ℕ) : Prop :=
  ∀ s t : unitInterval, |period m * (s : ℝ) - cutClock m 0| < 1/2 →
    (1/2 : ℝ) < (t : ℝ) → (t : ℝ) ≤ 3/4 →
    let w : Space := ![cutClock m 0 - period m * (s : ℝ),
      (1/4) * Real.cos (2 * Real.pi * (4 * (t : ℝ) - 2)),
      (1/4) * Real.sin (2 * Real.pi * (4 * (t : ℝ) - 2))]
    (orderedGauss m (based m) (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle)) : E3) =
      ‖versionCoordinates .positive w‖⁻¹ • versionCoordinates .positive w

private theorem actual_physical_at_clock (m : ℕ) (hformula : ClockFormula m) (p : ℝ × ℝ) (hp : p ∈ clockDomain m) :
    physical (orderedGauss m (based m) (clockQuotient p)) =
      ‖versionCoordinates .positive (rawAt m p)‖⁻¹ • rawAt m p := by
  rcases hp with ⟨⟨⟨⟨hpq, hcollar⟩, htL⟩, htU⟩, _⟩
  change (p.1 ∈ Ioo 0 (0 + 1)) ∧ (p.2 ∈ Ioo 0 (0 + 1)) at hpq
  simp only [zero_add] at hpq
  have hl := hformula
    (⟨p.1, hpq.1.1.le, hpq.1.2.le⟩ : unitInterval)
    (⟨p.2, hpq.2.1.le, hpq.2.2.le⟩ : unitInterval)
    hcollar htL htU.le
  change (orderedGauss m (based m) (clockQuotient p) : E3) = _ at hl
  have hphase : 2 * Real.pi * (4 * p.2 - 2) =
      (angle p.2 - Real.pi / 2) + 2 * Real.pi := by
    unfold angle
    ring
  change (orderedGauss m (based m) (clockQuotient p) : E3) =
    ‖versionCoordinates .positive (![cutClock m 0 - period m * p.1,
      (1/4) * Real.cos (2 * Real.pi * (4 * p.2 - 2)),
      (1/4) * Real.sin (2 * Real.pi * (4 * p.2 - 2))] : Space)‖⁻¹ •
      versionCoordinates .positive (![cutClock m 0 - period m * p.1,
        (1/4) * Real.cos (2 * Real.pi * (4 * p.2 - 2)),
        (1/4) * Real.sin (2 * Real.pi * (4 * p.2 - 2))] : Space) at hl
  rw [hphase, Real.cos_add_two_pi, Real.sin_add_two_pi,
    Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two] at hl
  have hw : (![cutClock m 0 - period m * p.1, (1/4) * Real.sin (angle p.2),
      (1/4) * -Real.cos (angle p.2)] : Space) = rawAt m p := by
    funext i
    fin_cases i <;> norm_num [rawAt]
  rw [hw] at hl
  unfold physical
  rw [hl, map_smul, ContinuousLinearEquiv.symm_apply_apply]

private theorem actual_ratios_at_clock (m : ℕ) (hformula : ClockFormula m) (p : ℝ × ℝ) (hp : p ∈ clockDomain m) :
    let v := orderedGauss m (based m) (clockQuotient p)
    v ∈ negativeHalf ∧
      ratios v = (4 * (cutClock m 0 - period m * p.1) / Real.cos (angle p.2),
        Real.tan (angle p.2)) := by
  let v := orderedGauss m (based m) (clockQuotient p)
  let w := rawAt m p
  let k := ‖versionCoordinates .positive w‖⁻¹
  have hc := Real.cos_pos_of_mem_Ioo (show angle p.2 ∈ Ioo _ _ from hp.2)
  have hwi : w 2 = -(1/4) * Real.cos (angle p.2) := rfl
  have hw : w ≠ 0 := by
    intro he
    have hz := congrFun he (2 : Fin 3)
    change w 2 = 0 at hz
    rw [hwi] at hz
    linarith
  have hk : 0 < k := by
    apply inv_pos.mpr (norm_pos_iff.mpr _)
    intro hz
    exact hw ((versionCoordinates .positive).injective
      (hz.trans (map_zero (versionCoordinates .positive)).symm))
  have h := actual_physical_at_clock m hformula p hp
  change physical v = k • w at h
  have hd : depth v = k * (Real.cos (angle p.2) / 4) := by
    unfold depth
    rw [h]
    change -(k * (w 2)) = _
    rw [hwi]
    ring
  have hx : physical v 0 = k * (cutClock m 0 - period m * p.1) := by
    rw [h]
    rfl
  have hy : physical v 1 = k * ((1/4) * Real.sin (angle p.2)) := by
    rw [h]
    rfl
  refine ⟨?_, ?_⟩
  · change 0 < depth v
    rw [hd]
    exact mul_pos hk (div_pos hc (by norm_num))
  · apply Prod.ext
    · change physical v 0 / depth v = _
      rw [hx, hd]
      field_simp [hk.ne', hc.ne']
    · change physical v 1 / depth v = _
      rw [hy, hd, Real.tan_eq_sin_div_cos]
      field_simp [hk.ne', hc.ne']

private theorem negative_ratios_inj {u v : Sphere2} (hu : u ∈ negativeHalf)
    (hv : v ∈ negativeHalf) (hr : ratios u = ratios v) : u = v := by
  have hu' : 0 < depth u := hu
  have hv' : 0 < depth v := hv
  let c := depth u / depth v
  have hc : 0 < c := div_pos hu' hv'
  have hx := congrArg Prod.fst hr
  have hy := congrArg Prod.snd hr
  change physical u 0 / depth u = physical v 0 / depth v at hx
  change physical u 1 / depth u = physical v 1 / depth v at hy
  have hvec : (u : E3) = c • (v : E3) := by
    apply (versionCoordinates .positive).symm.injective
    rw [map_smul]
    change physical u = c • physical v
    funext i
    fin_cases i
    · change physical u 0 = (depth u / depth v) * physical v 0
      field_simp [hu'.ne', hv'.ne'] at hx ⊢
      nlinarith only [hx]
    · change physical u 1 = (depth u / depth v) * physical v 1
      field_simp [hu'.ne', hv'.ne'] at hy ⊢
      nlinarith only [hy]
    · change physical u 2 = (depth u / depth v) * physical v 2
      unfold depth
      have hz : physical v 2 ≠ 0 := by
        intro hh
        exact hv'.ne' (by simp [depth, hh])
      field_simp [hz]
  have hn (v : Sphere2) : ‖(v : E3)‖ = 1 := by
    simp
  have hcc := congrArg norm hvec
  change ‖(u : E3)‖ = ‖c • (v : E3)‖ at hcc
  rw [hn, norm_smul, Real.norm_eq_abs, abs_of_pos hc, hn, mul_one] at hcc
  apply Subtype.ext
  simpa only [← hcc, one_smul] using hvec

private theorem undo_actual_clock (m : ℕ) (hformula : ClockFormula m) (p : ℝ × ℝ) (hp : p ∈ clockDomain m) :
    undoClock m (orderedGauss m (based m) (clockQuotient p)) = p := by
  have hr := (actual_ratios_at_clock m hformula p hp).2
  have hh : angle p.2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := hp.2
  have hc := (Real.cos_pos_of_mem_Ioo hh).ne'
  unfold undoClock
  rw [hr]
  simp only [Real.arctan_tan hh.1 hh.2]
  apply Prod.ext
  · change (cutClock m 0 - (4 * (cutClock m 0 - period m * p.1) /
      Real.cos (angle p.2)) * Real.cos (angle p.2) / 4) / period m = p.1
    field_simp [hc, (period_pos m).ne']
    ring
  · change 11 / 16 + angle p.2 / (8 * Real.pi) = p.2
    unfold angle
    field_simp [Real.pi_ne_zero]
    ring

private theorem actual_undo_clock (m : ℕ) (hformula : ClockFormula m) (v : Sphere2) (hv : v ∈ negativeHalf)
    (hp : undoClock m v ∈ clockDomain m) :
    orderedGauss m (based m) (clockQuotient (undoClock m v)) = v := by
  let p := undoClock m v
  have hr := actual_ratios_at_clock m hformula p hp
  apply negative_ratios_inj hr.1 hv
  rw [hr.2]
  have ha : angle p.2 = Real.arctan (ratios v).2 := by
    change angle (11 / 16 + Real.arctan (ratios v).2 / (8 * Real.pi)) = _
    unfold angle
    field_simp [Real.pi_ne_zero]
    ring
  apply Prod.ext
  · change 4 * (cutClock m 0 - period m * p.1) / Real.cos (angle p.2) = _
    rw [ha]
    change 4 * (cutClock m 0 - period m *
      ((cutClock m 0 - (ratios v).1 * Real.cos (Real.arctan (ratios v).2) / 4) /
        period m)) / Real.cos (Real.arctan (ratios v).2) = _
    field_simp [(Real.cos_arctan_pos _).ne', (period_pos m).ne']
    ring
  · change Real.tan (angle p.2) = (ratios v).2
    rw [ha, Real.tan_arctan]

private def actualGerm (m : ℕ) (hformula : ClockFormula m) : OpenPartialHomeomorph Torus Sphere2 where
  toFun := orderedGauss m (based m)
  invFun := clockQuotient ∘ undoClock m
  source := clockQuotient.target ∩ clockQuotient.symm ⁻¹' clockDomain m
  target := negativeHalf ∩ undoClock m ⁻¹' clockDomain m
  map_source' := by
    intro q hq
    have h := actual_ratios_at_clock m hformula (clockQuotient.symm q) hq.2
    have hh := undo_actual_clock m hformula (clockQuotient.symm q) hq.2
    rw [clockQuotient.right_inv hq.1] at h hh
    refine ⟨h.1, ?_⟩
    change undoClock m (orderedGauss m (based m) q) ∈ clockDomain m
    rw [hh]
    exact hq.2
  map_target' := by
    intro v hv
    have hclock : undoClock m v ∈ clockQuotient.source := hv.2.1.1.1.1
    exact ⟨clockQuotient.map_source hclock, by
      change clockQuotient.symm (clockQuotient (undoClock m v)) ∈ clockDomain m
      rw [clockQuotient.left_inv hclock]
      exact hv.2⟩
  left_inv' := by
    intro q hq
    have h := undo_actual_clock m hformula (clockQuotient.symm q) hq.2
    rw [clockQuotient.right_inv hq.1] at h
    change clockQuotient (undoClock m (orderedGauss m (based m) q)) = q
    rw [h, clockQuotient.right_inv hq.1]
  right_inv' := fun _ hv => actual_undo_clock m hformula _ hv.1 hv.2
  continuousOn_toFun := (orderedGauss m (based m)).continuous.continuousOn
  continuousOn_invFun := by
    apply clockQuotient.continuousOn.comp ((undoClock_continuousOn m).mono inter_subset_left)
    exact fun _ hv => hv.2.1.1.1.1
  open_source := clockQuotient.symm.continuousOn.isOpen_inter_preimage
    clockQuotient.open_target (clockDomain_open m)
  open_target := (undoClock_continuousOn m).isOpen_inter_preimage
    negativeHalf_open (clockDomain_open m)

private theorem center_mem (m : ℕ) :
    (cutClock m 0 / period m, (11/16 : ℝ)) ∈ clockDomain m := by
  let c : ℝ × ℝ := (cutClock m 0 / period m, (11/16 : ℝ))
  have hclock : 0 < cutClock m 0 := by
    have h := width_ge_two m
    norm_num [cutClock]
    linarith
  have hc1 : c.1 ∈ Ioo 0 1 :=
    ⟨div_pos hclock (period_pos m), (div_lt_one (period_pos m)).2 (cutClock_mem_Ico m 0).2⟩
  have hq : c ∈ clockQuotient.source := by
    change (c.1 ∈ Ioo 0 (0 + 1)) ∧ (c.2 ∈ Ioo 0 (0 + 1))
    rw [zero_add]
    exact ⟨hc1, by norm_num [c]⟩
  refine ⟨⟨⟨⟨hq, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · change |period m * (cutClock m 0 / period m) - cutClock m 0| < (1/2 : ℝ)
    have he : period m * (cutClock m 0 / period m) = cutClock m 0 := by
      field_simp [(period_pos m).ne']
    rw [he, sub_self, abs_zero]
    norm_num
  · norm_num [c]
  · norm_num [c]
  · change angle (11/16) ∈ Ioo _ _
    simpa [angle] using (show (0 : ℝ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)

theorem original_based_meridian_actual_germ :
  ∀ (m : ℕ),
    let γ := ((meridianLoop 0).map (planeSpatialMap m).continuous).cast
      (planeSpatialMap_base m).symm (planeSpatialMap_base m).symm
    let r : Torus :=
      ((((cutClock m 0 / period m : ℝ)) : LoopCircle), (((11/16 : ℝ)) : LoopCircle))
    ∃ e : OpenPartialHomeomorph Torus Sphere2,
      r ∈ e.source ∧ ∀ p : Torus, e p = orderedGauss m γ p := by
  intro m
  let c : ℝ × ℝ := (cutClock m 0 / period m, 11/16)
  have h : c ∈ clockDomain m := center_mem m
  have hq : c ∈ clockQuotient.source := h.1.1.1.1
  refine ⟨actualGerm m (original_based_meridian_negative_ray_unique m).2.2.1, ?_, fun _ => rfl⟩
  change clockQuotient c ∈ clockQuotient.target ∩ clockQuotient.symm ⁻¹' clockDomain m
  exact ⟨clockQuotient.map_source hq, by
    change clockQuotient.symm (clockQuotient c) ∈ clockDomain m
    rwa [clockQuotient.left_inv hq]⟩

end KnotHolonomy.ProofExecution20261113.OriginalBasedMeridianGaussActualGerm
