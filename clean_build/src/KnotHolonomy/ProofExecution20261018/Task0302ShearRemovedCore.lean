import KnotHolonomy.ProofExecution20261018.Task0302CapShearRemoval

/-! Whole original physical core0 after the accepted single-port shear removal.
This is a geometric half-plane theorem, not a north-fibre or Gauss-value computation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
namespace KnotHolonomy.ProofExecution20261018.Task0302.ShearRemovedCore
open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine DoubleTwistSeifertPositiveBandSurface
open DoubleTwistSeifertPositivePortMotion DoubleTwistSeifertGlobalPortSources
open DoubleTwistSeifertCarrierEndTrimming DoubleTwistSeifertOuterPlanarCarrier
open DoubleTwistSeifertBandLocalGeometry DoubleTwistSeifertPositiveBandPreparation
open DoubleTwistCrossingIndex CapShearRemoval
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

private theorem removal_final_fixed (τ : ℝ) (v : DoubleTwistSeifertPositiveBandSurface.Space)
    (hv : v ∉ activeTube m hm 1) :
    capShearRemoval m hm τ (positivePortMap m hm (1, v)) = positivePortMap m hm (1, v) :=
  removal_off_active m hm τ _ (final_not_active m hm v hv)

private theorem first_port_clock : portX m hm 1 0 = 1 + firstWidthClock m hm zeroWidth := by
  have hy : capY (firstRadius m hm) (firstRadius_pos m hm) zeroWidth = 0 :=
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

private theorem last_port_clock : portX m hm 3 0 = 1 + lastWidthClock m hm zeroWidth := by
  have hy : capY (lastRadius m hm) (lastRadius_pos m hm) zeroWidth = 0 :=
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

private theorem port_center_gap :
    portX m hm 1 0 < portX m hm 3 0 - rootRadius m hm := by
  have hb := widthClock_bounds m hm zeroWidth
  have hA : firstWidthClock m hm zeroWidth < (1 : ℝ) / 2 := by
    simpa only [firstClock_eq] using hb.2.1
  have hB : 2 * (m : ℝ) - 1 / 2 < lastWidthClock m hm zeroWidth := by
    simpa only [lastClock_eq] using hb.2.2.2.1
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hm)
  rw [first_port_clock, last_port_clock]
  linarith [rootRadius_le_eighth m hm]

private theorem reserve_three_x_lower (w : DoubleTwistSeifertPositiveBandSurface.Space)
    (hy : w 1 = 0)
    (hw : w ∈ DoubleTwistSeifertGlobalPortSeparation.reservedTube m hm 3 (rootRadius m hm)) :
    portX m hm 1 0 ≤ w 0 := by
  have hpy : portY m hm 3 = 0 := by
    change physicalTranslation m (endBox m hm 3) 1 = 0
    rw [endBox_eq_vector]
    norm_num [physicalTranslation]
  have hρ := rootRadius_pos m hm
  have hr := hw.2
  dsimp [DoubleTwistSeifertGlobalPortSeparation.physicalRadiusSq] at hr
  simp only [hy, hpy, sub_zero] at hr
  have hx : |w 0 - portX m hm 3 0| ≤ rootRadius m hm :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg (w 2)], by nlinarith [sq_nonneg (w 2)]⟩
  have hl := (abs_le.mp hx).1
  linarith [port_center_gap m hm]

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

private theorem seed_clock_lower (t : unitInterval) :
    firstWidthClock m hm zeroWidth ≤
      (bandRectangleHomeomorph m hm (t, zeroWidth) : DoubleTwistSeifertPositiveBandSurface.E2) 0 := by
  have hr : (bandRectangleHomeomorph m hm (t, zeroWidth) :
      DoubleTwistSeifertPositiveBandSurface.E2) = bandRectanglePoint m hm (t, zeroWidth) :=
    bandRectangleHomeomorph_formula m hm (t, zeroWidth)
  rw [hr, bandRectanglePoint_clock]
  have hb := widthClock_bounds m hm zeroWidth
  have hab : firstWidthClock m hm zeroWidth ≤ lastWidthClock m hm zeroWidth :=
    (hb.2.1.trans (hb.2.2.1.trans hb.2.2.2.1)).le
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hab) t.property.1)

/-- Every point of the original full physical core0, including both closed port
pieces, has this half-plane bound after the actual port1 shear removal. -/
theorem shearRemoved_physicalCore0_halfplane (t : unitInterval) :
    portX m hm 1 0 ≤ capShearRemoval m hm 1
        (physicalCorePath m hm 0 t : DoubleTwistSeifertPositiveBandSurface.Space) 0 ∧
    capShearRemoval m hm 1 (physicalCorePath m hm 0 t : DoubleTwistSeifertPositiveBandSurface.Space) 1 = 0 ∧
    0 ≤ capShearRemoval m hm 1
      (physicalCorePath m hm 0 t : DoubleTwistSeifertPositiveBandSurface.Space) 2 := by
  let x : DoubleTwistSeifertPositiveBandSurface.E2 := bandRectangleHomeomorph m hm (t, zeroWidth)
  let v := familyRibbon m hm 0 (positiveHeight m hm) x
  let w : DoubleTwistSeifertPositiveBandSurface.Space := physicalCorePath m hm 0 t
  have hx : x ∈ trimmedBandSource m hm := (bandRectangleHomeomorph m hm (t, zeroWidth)).property
  have hw : w = positivePortMap m hm (1, v) := rfl
  have hy : w 1 = 0 := by
    change (physicalCorePath m hm 0 t : DoubleTwistSeifertPositiveBandSurface.Space) 1 = 0
    rw [PortCoordinate.physicalCorePath_coordinate_one]
    norm_num [physicalTranslation]
  have hcoords := (capShearRemoval_properties m hm).2.2.2.1 1 w
  refine ⟨?_, hcoords.1.trans hy, ?_⟩
  · by_cases h1 : v ∈ activeTube m hm 1
    · exact capShearRemoval_physicalCore0_active_x_lower m hm t h1
    · have hf : capShearRemoval m hm 1 w = w := by
        rw [hw]
        exact removal_final_fixed m hm 1 v h1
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
        exact reserve_three_x_lower m hm w hy hres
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
        change portX m hm 1 0 ≤ familyRibbon m hm 0 (positiveHeight m hm) x 0
        rw [familyRibbon_coordinate_zero, first_port_clock]
        norm_num [physicalTranslation]
        exact seed_clock_lower m hm t
  · rw [hcoords.2]
    exact CoreBoundary.physicalCorePath_height_nonneg m hm 0 t

#check shearRemoved_physicalCore0_halfplane
#print axioms shearRemoved_physicalCore0_halfplane
#print shearRemoved_physicalCore0_halfplane
end KnotHolonomy.ProofExecution20261018.Task0302.ShearRemovedCore
