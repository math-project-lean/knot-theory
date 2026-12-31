import KnotHolonomy.ProofExecution20261018.Task0302OldAxis

/-! An upper x bound for the entire actual closed shear-removed physical core0.
Only the original independent port motion and its selected inverse shear are
used. No north avoidance, perturbed separation, boundary coverage or Gauss
integer is asserted. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
namespace KnotHolonomy.ProofExecution20261018.Task0302.CoreUpper
open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine DoubleTwistSeifertPositiveBandSurface
open DoubleTwistSeifertPositivePortMotion DoubleTwistSeifertGlobalPortSources
open DoubleTwistSeifertCarrierEndTrimming DoubleTwistSeifertOuterPlanarCarrier
open DoubleTwistSeifertBandLocalGeometry DoubleTwistSeifertPositiveBandPreparation
open DoubleTwistCrossingIndex DoubleTwistLayout CapShearRemoval
variable (m : ℕ) (hm : 0 < m)

private theorem removal_off_active (τ : ℝ) (w : DoubleTwistSeifertPositiveBandSurface.Space)
    (hw : w ∉ activeTube m hm 1) : capShearRemoval m hm τ w = w := by
  have hn : frameInverse m hm 1 (attachingSides 1) w ∉ rawActiveTube m hm 1 :=
    fun h => hw ((mem_activeTube_iff m hm 1 w).mpr h)
  change frame m hm 1 (attachingSides 1) (rawShearInverse m hm 1 ((τ + 1) / 2)
    (frameInverse m hm 1 (attachingSides 1) w)) = w
  rw [(rawShear_off_tube m hm 1 ((τ + 1) / 2) _ hn).2, frame_frameInverse]

private theorem final_not_active (v : DoubleTwistSeifertPositiveBandSurface.Space)
    (hv : v ∉ activeTube m hm 1) : positivePortMap m hm (1, v) ∉ activeTube m hm 1 := by
  let T : Times := fun _ => 1
  let w := independentPortMap m hm (T, v)
  change w ∉ activeTube m hm 1
  intro hw
  have hi := independent_inverse_on_reserved m hm T 1 w (activeTube_subset_reserved m hm 1 hw)
  have hl : independentPortInverse m hm (T, w) = v := independent_inverse_left m hm T v
  have he : portInverse m hm 1 1 w = v := hi.symm.trans hl
  have ha := (port_active_invariant m hm 1 1 w hw).2
  exact hv (he ▸ ha)

private theorem removal_final_fixed (v : DoubleTwistSeifertPositiveBandSurface.Space)
    (hv : v ∉ activeTube m hm 1) :
    capShearRemoval m hm 1 (positivePortMap m hm (1, v)) = positivePortMap m hm (1, v) :=
  removal_off_active m hm 1 _ (final_not_active m hm v hv)

private theorem port_clocks :
    portX m hm 1 0 = 1 + firstWidthClock m hm zeroWidth ∧
      portX m hm 3 0 = 1 + lastWidthClock m hm zeroWidth := by
  constructor
  · have hy : capY (firstRadius m hm) (firstRadius_pos m hm) zeroWidth = 0 :=
      capY_zero (firstRadius m hm) (firstRadius_pos m hm)
    have hc : endClock m hm (firstCapIndex 0) 0 = firstWidthClock m hm zeroWidth := by
      change endClock m hm (firstCapIndex 0) 0 =
        OrientedCrossingSmoothing.actualInverse m (endRoot m hm (firstCapIndex 0))
          (OrientedCrossingSmoothing.capGap (firstRadius m hm) (firstRadius m hm / 2)
            (capY (firstRadius m hm) (firstRadius_pos m hm) zeroWidth))
      rw [endClock_formula, firstEndRadius_eq, hy]
    have hc1 : endClock m hm 1 0 = firstWidthClock m hm zeroWidth := by
      simpa only [firstCapIndex, Matrix.cons_val_zero] using hc
    unfold endClock at hc1
    rw [endBox_eq_vector] at hc1
    norm_num [physicalTranslation] at hc1
    linarith
  · have hy : capY (lastRadius m hm) (lastRadius_pos m hm) zeroWidth = 0 :=
      capY_zero (lastRadius m hm) (lastRadius_pos m hm)
    have hc : endClock m hm (lastCapIndex 0) 0 = lastWidthClock m hm zeroWidth := by
      change endClock m hm (lastCapIndex 0) 0 =
        OrientedCrossingSmoothing.actualInverse m (endRoot m hm (lastCapIndex 0))
          (OrientedCrossingSmoothing.capGap (lastRadius m hm) (lastRadius m hm / 2)
            (capY (lastRadius m hm) (lastRadius_pos m hm) zeroWidth))
      rw [endClock_formula, lastEndRadius_eq, hy]
    have hc3 : endClock m hm 3 0 = lastWidthClock m hm zeroWidth := by
      simpa only [lastCapIndex, Matrix.cons_val_zero] using hc
    unfold endClock at hc3
    rw [endBox_eq_vector] at hc3
    norm_num [physicalTranslation] at hc3
    linarith

private theorem port_bounds : portX m hm 1 0 ≤ portX m hm 3 0 ∧
    portX m hm 3 0 + rootRadius m hm < 2 * width m + 7 := by
  have hb := widthClock_bounds m hm zeroWidth
  have hab : firstWidthClock m hm zeroWidth ≤ lastWidthClock m hm zeroWidth :=
    (hb.2.1.trans (hb.2.2.1.trans hb.2.2.2.1)).le
  have hB : lastWidthClock m hm zeroWidth < 2 * (m : ℝ) := by
    linarith [hb.2.2.2.2, coarseUpper_quarter m hm]
  have hw : width m = 2 * (m : ℝ) + 2 := rfl
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [(port_clocks m hm).1, (port_clocks m hm).2]
  constructor
  · linarith
  · linarith [rootRadius_le_eighth m hm]

private theorem port_y_zero (a : Fin 4) (ha : a = 1 ∨ a = 3) : portY m hm a = 0 := by
  change physicalTranslation m (endBox m hm a) 1 = 0
  rw [endBox_eq_vector]
  rcases ha with rfl | rfl <;> norm_num [physicalTranslation]

private theorem reserve_x_upper (a : Fin 4) (w : DoubleTwistSeifertPositiveBandSurface.Space)
    (ha : a = 1 ∨ a = 3) (hy : w 1 = 0)
    (hw : w ∈ DoubleTwistSeifertGlobalPortSeparation.reservedTube m hm a (rootRadius m hm)) :
    w 0 ≤ portX m hm a 0 + rootRadius m hm := by
  have hpy := port_y_zero m hm a ha
  have hρ := rootRadius_pos m hm
  have hr := hw.2
  dsimp [DoubleTwistSeifertGlobalPortSeparation.physicalRadiusSq] at hr
  simp only [hy, hpy, sub_zero] at hr
  have hx : |w 0 - portX m hm a 0| ≤ rootRadius m hm :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg (w 2)], by nlinarith [sq_nonneg (w 2)]⟩
  linarith [(abs_le.mp hx).2]

private theorem core_seed_active_labels (x : DoubleTwistSeifertPositiveBandSurface.E2)
    (hx : x ∈ trimmedBandSource m hm) (a : Fin 4)
    (ha : familyRibbon m hm 0 (positiveHeight m hm) x ∈ activeTube m hm a) : a = 1 ∨ a = 3 := by
  have hb := (bandPort_box_clock m hm a 0 x hx ha).1
  rw [endBox_eq_vector] at hb
  fin_cases a
  · norm_num at hb
  · exact Or.inl rfl
  · norm_num at hb
  · exact Or.inr rfl

private theorem seed_clock_upper (t : unitInterval) :
    (bandRectangleHomeomorph m hm (t, zeroWidth) : DoubleTwistSeifertPositiveBandSurface.E2) 0 ≤
      lastWidthClock m hm zeroWidth := by
  have hr : (bandRectangleHomeomorph m hm (t, zeroWidth) :
      DoubleTwistSeifertPositiveBandSurface.E2) = bandRectanglePoint m hm (t, zeroWidth) :=
    bandRectangleHomeomorph_formula m hm (t, zeroWidth)
  rw [hr, bandRectanglePoint_clock]
  have hb := widthClock_bounds m hm zeroWidth
  have hab : firstWidthClock m hm zeroWidth ≤ lastWidthClock m hm zeroWidth :=
    (hb.2.1.trans (hb.2.2.1.trans hb.2.2.2.1)).le
  have hmul := mul_le_of_le_one_right (sub_nonneg.mpr hab) t.property.2
  linarith

/-- Every closed original physical core0 clock satisfies the actual upper x
bound, strictly below the old-axis vertical line, after the selected shear removal. -/
theorem shearRemoved_physicalCore0_x_upper (t : unitInterval) :
    capShearRemoval m hm 1 (physicalCorePath m hm 0 t : DoubleTwistSeifertPositiveBandSurface.Space) 0 ≤
        portX m hm 3 0 + rootRadius m hm ∧
      portX m hm 3 0 + rootRadius m hm < 2 * DoubleTwistLayout.width m + 7 := by
  let x : DoubleTwistSeifertPositiveBandSurface.E2 := bandRectangleHomeomorph m hm (t, zeroWidth)
  let v := familyRibbon m hm 0 (positiveHeight m hm) x
  let w : DoubleTwistSeifertPositiveBandSurface.Space := physicalCorePath m hm 0 t
  have hx : x ∈ trimmedBandSource m hm := (bandRectangleHomeomorph m hm (t, zeroWidth)).property
  have hw : w = positivePortMap m hm (1, v) := rfl
  have hy : capShearRemoval m hm 1 w 1 = 0 :=
    (ShearRemovedCore.shearRemoved_physicalCore0_halfplane m hm t).2.1
  refine ⟨?_, (port_bounds m hm).2⟩
  by_cases h1 : v ∈ activeTube m hm 1
  · have hraw := (mem_activeTube_iff m hm 1 v).mp h1
    have hrot := (rawRotation_invariant m hm 1 1 _ hraw).1
    have ha : capShearRemoval m hm 1 w ∈ activeTube m hm 1 := by
      apply (mem_activeTube_iff m hm 1 _).mpr
      rw [hw, capShearRemoval_final_on_reserved m hm v (activeTube_subset_reserved m hm 1 h1), frameInverse_frame]
      exact hrot
    have hu := reserve_x_upper m hm 1 (capShearRemoval m hm 1 w) (Or.inl rfl) hy
      (activeTube_subset_reserved m hm 1 ha)
    linarith [hu, (port_bounds m hm).1]
  · have hf : capShearRemoval m hm 1 w = w := by
      rw [hw]
      exact removal_final_fixed m hm v h1
    have hwy : w 1 = 0 := by rw [← hf]; exact hy
    rw [hf]
    by_cases h3 : v ∈ activeTube m hm 3
    · have hres : w ∈ DoubleTwistSeifertGlobalPortSeparation.reservedTube m hm 3 (rootRadius m hm) := by
        rw [hw]
        change independentPortMap m hm ((fun _ => 1), v) ∈
          DoubleTwistSeifertGlobalPortSeparation.reservedTube m hm 3 (rootRadius m hm)
        have him : independentPortMap m hm ((fun _ => 1), v) ∈
            (fun z => independentPortMap m hm ((fun _ => 1), z)) ''
              DoubleTwistSeifertGlobalPortSeparation.reservedTube m hm 3 (rootRadius m hm) :=
          ⟨v, activeTube_subset_reserved m hm 3 h3, rfl⟩
        rw [(independent_reserved_image m hm (fun _ => 1) 3).1] at him
        exact him
      exact reserve_x_upper m hm 3 w (Or.inr rfl) hwy hres
    · have hn (a : Fin 4) : v ∉ activeTube m hm a := by
        intro ha
        rcases core_seed_active_labels m hm x hx a ha with he | he
        · subst a
          exact h1 ha
        · subst a
          exact h3 ha
      have hid : positivePortMap m hm (1, v) = v := by
        have hoff (a : Fin 4) : portMap m hm a 1 v = v := (port_off_active m hm a 1 v (hn a)).1
        simp only [positivePortMap, independentPortMap, hoff]
      rw [hw, hid]
      change familyRibbon m hm 0 (positiveHeight m hm) x 0 ≤ portX m hm 3 0 + rootRadius m hm
      rw [familyRibbon_coordinate_zero, (port_clocks m hm).2]
      norm_num [physicalTranslation]
      have hclock : x 0 ≤ lastWidthClock m hm zeroWidth := seed_clock_upper m hm t
      linarith [rootRadius_pos m hm]

#check shearRemoved_physicalCore0_x_upper
#print axioms shearRemoved_physicalCore0_x_upper
#print shearRemoved_physicalCore0_x_upper
end KnotHolonomy.ProofExecution20261018.Task0302.CoreUpper
