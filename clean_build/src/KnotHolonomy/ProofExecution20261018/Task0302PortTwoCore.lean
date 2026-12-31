import KnotHolonomy.ProofExecution20261018.Task0302OffDiagonalTenShear
import Mathlib.Topology.Order.Compact

/-! Whole original physical core1 after the accepted single-port shear removal.
This is a geometric half-plane theorem, not a north-fibre or Gauss-value computation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
namespace KnotHolonomy.ProofExecution20261018.Task0302.PortTwoCore
open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine DoubleTwistSeifertPositiveBandSurface
open DoubleTwistSeifertPositivePortMotion DoubleTwistSeifertGlobalPortSources
open DoubleTwistSeifertCarrierEndTrimming DoubleTwistSeifertOuterPlanarCarrier
open DoubleTwistSeifertBandLocalGeometry DoubleTwistSeifertPositiveBandPreparation
open DoubleTwistCrossingIndex OffDiagonalTenShear
variable (m : ℕ) (hm : 0 < m)

private theorem removal_off_active (τ : ℝ) (w : DoubleTwistSeifertPositiveBandSurface.Space)
    (hw : w ∉ activeTube m hm 2) : portTwoShearRemoval m hm τ w = w := by
  have hn : frameInverse m hm 2 (attachingSides 2) w ∉ rawActiveTube m hm 2 :=
    fun h => hw ((mem_activeTube_iff m hm 2 w).mpr h)
  change frame m hm 2 (attachingSides 2) (rawShearInverse m hm 2 ((τ + 1) / 2)
    (frameInverse m hm 2 (attachingSides 2) w)) = w
  rw [(rawShear_off_tube m hm 2 ((τ + 1) / 2) _ hn).2, frame_frameInverse]

private theorem final_not_active (v : DoubleTwistSeifertPositiveBandSurface.Space)
    (hv : v ∉ activeTube m hm 2) : positivePortMap m hm (1, v) ∉ activeTube m hm 2 := by
  let T : Times := fun _ => 1
  let w := independentPortMap m hm (T, v)
  change w ∉ activeTube m hm 2
  intro hw
  have hi := independent_inverse_on_reserved m hm T 2 w (activeTube_subset_reserved m hm 2 hw)
  have hl : independentPortInverse m hm (T, w) = v := independent_inverse_left m hm T v
  have he : portInverse m hm 2 1 w = v := hi.symm.trans hl
  have ha := (port_active_invariant m hm 2 1 w hw).2
  exact hv (he ▸ ha)

private theorem removal_final_fixed (τ : ℝ) (v : DoubleTwistSeifertPositiveBandSurface.Space)
    (hv : v ∉ activeTube m hm 2) :
    portTwoShearRemoval m hm τ (positivePortMap m hm (1, v)) = positivePortMap m hm (1, v) :=
  removal_off_active m hm τ _ (final_not_active m hm v hv)

private theorem first_port_clock : portX m hm 2 0 = DoubleTwistLayout.width m + 5 + firstWidthClock m hm zeroWidth := by
  have hy : capY (firstRadius m hm) (firstRadius_pos m hm) zeroWidth = 0 :=
    capY_zero (firstRadius m hm) (firstRadius_pos m hm)
  have hc : endClock m hm (firstCapIndex 1) 0 = firstWidthClock m hm zeroWidth := by
    change endClock m hm (firstCapIndex 1) 0 =
      OrientedCrossingSmoothing.actualInverse m (endRoot m hm (firstCapIndex 0))
        (OrientedCrossingSmoothing.capGap (firstRadius m hm) (firstRadius m hm / 2)
          (capY (firstRadius m hm) (firstRadius_pos m hm) zeroWidth))
    rw [endClock_formula, firstEndRadius_eq, hy]
    simp only [firstEndRoot_eq]
  have hc1 : endClock m hm 2 0 = firstWidthClock m hm zeroWidth := by
    simpa only [firstCapIndex, Matrix.cons_val_one, Matrix.cons_val_zero] using hc
  unfold endClock at hc1
  rw [endBox_eq_vector] at hc1
  norm_num [physicalTranslation] at hc1
  linarith

private theorem last_port_clock : portX m hm 0 0 = DoubleTwistLayout.width m + 5 + lastWidthClock m hm zeroWidth := by
  have hy : capY (lastRadius m hm) (lastRadius_pos m hm) zeroWidth = 0 :=
    capY_zero (lastRadius m hm) (lastRadius_pos m hm)
  have hc : endClock m hm (lastCapIndex 1) 0 = lastWidthClock m hm zeroWidth := by
    change endClock m hm (lastCapIndex 1) 0 =
      OrientedCrossingSmoothing.actualInverse m (endRoot m hm (lastCapIndex 0))
        (OrientedCrossingSmoothing.capGap (lastRadius m hm) (lastRadius m hm / 2)
          (capY (lastRadius m hm) (lastRadius_pos m hm) zeroWidth))
    rw [endClock_formula, lastEndRadius_eq, hy]
    simp only [lastEndRoot_eq]
  have hc3 : endClock m hm 0 0 = lastWidthClock m hm zeroWidth := by
    simpa only [lastCapIndex, Matrix.cons_val_one, Matrix.cons_val_zero] using hc
  unfold endClock at hc3
  rw [endBox_eq_vector] at hc3
  norm_num [physicalTranslation] at hc3
  linarith

private theorem port_center_gap :
    portX m hm 2 0 < portX m hm 0 0 - rootRadius m hm := by
  have hb := widthClock_bounds m hm zeroWidth
  have hA : firstWidthClock m hm zeroWidth < (1 : ℝ) / 2 := by
    simpa only [firstClock_eq] using hb.2.1
  have hB : 2 * (m : ℝ) - 1 / 2 < lastWidthClock m hm zeroWidth := by
    simpa only [lastClock_eq] using hb.2.2.2.1
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hm)
  rw [first_port_clock, last_port_clock]
  linarith [rootRadius_le_eighth m hm]

private theorem reserve_zero_x_lower (w : DoubleTwistSeifertPositiveBandSurface.Space)
    (hy : w 1 = -2)
    (hw : w ∈ DoubleTwistSeifertGlobalPortSeparation.reservedTube m hm 0 (rootRadius m hm)) :
    portX m hm 0 0 - rootRadius m hm ≤ w 0 := by
  have hpy : portY m hm 0 = -2 := by
    change physicalTranslation m (endBox m hm 0) 1 = -2
    rw [endBox_eq_vector]
    norm_num [physicalTranslation]
  have hρ := rootRadius_pos m hm
  have hr := hw.2
  dsimp [DoubleTwistSeifertGlobalPortSeparation.physicalRadiusSq] at hr
  simp only [hy, hpy, sub_self] at hr
  have hx : |w 0 - portX m hm 0 0| ≤ rootRadius m hm :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg (w 2)], by nlinarith [sq_nonneg (w 2)]⟩
  linarith [(abs_le.mp hx).1]

private theorem core_seed_active_labels (x : DoubleTwistSeifertPositiveBandSurface.E2)
    (hx : x ∈ trimmedBandSource m hm) (a : Fin 4)
    (ha : familyRibbon m hm 1 (positiveHeight m hm) x ∈ activeTube m hm a) : a = 2 ∨ a = 0 := by
  have hb := (bandPort_box_clock m hm a 1 x hx ha).1
  rw [endBox_eq_vector] at hb
  fin_cases a
  · exact Or.inr rfl
  · norm_num at hb
  · exact Or.inl rfl
  · norm_num at hb

private theorem active_two_x_lower (t : unitInterval)
    (ht : familyRibbon m hm 1 (positiveHeight m hm)
      (bandRectangleHomeomorph m hm (t, zeroWidth)) ∈ activeTube m hm 2) :
    portX m hm 2 0 ≤ portTwoShearRemoval m hm 1
      (physicalCorePath m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space) 0 := by
  let x : DoubleTwistSeifertPositiveBandSurface.E2 := bandRectangleHomeomorph m hm (t, zeroWidth)
  let q := bandPortCoordinates m hm 2 1 x
  have hx : x ∈ trimmedBandSource m hm := (bandRectangleHomeomorph m hm (t, zeroWidth)).property
  have hw : x 1 = 0 := by
    change (bandRectangleHomeomorph m hm (t, zeroWidth) : DoubleTwistSeifertPositiveBandSurface.E2) 1 = 0
    have hr : (bandRectangleHomeomorph m hm (t, zeroWidth) :
        DoubleTwistSeifertPositiveBandSurface.E2) = bandRectanglePoint m hm (t, zeroWidth) :=
      bandRectangleHomeomorph_formula m hm (t, zeroWidth)
    rw [hr]
    exact bandRectanglePoint_width m hm (t, zeroWidth)
  have hq0 : q 0 = 0 := by
    change bandPortCoordinates m hm 2 1 x 0 = 0
    rw [bandPort_axial_eq m hm 2 1 x hx ht]
    simp only [physicalY, hw, zero_mul]
  have hq2 : q 2 = 0 := (bandPort_profiles_height_zero m hm 2 1 x hx ht).2.2.2.2
  have hq1 : q 1 ≤ 0 := bandPort_radial_nonpos m hm 2 1 x hx ht
  let θ := SupportedNormalTubeRotation.angle (quarterAngle m hm 2)
    (DoubleTwistSeifertGlobalPortRotation.radialCutoff (rootRadius m hm))
    (Real.smoothTransition (2 * (1 : ℝ))) q
  have hθ : θ ∈ Icc (-Real.pi / 2) 0 := rawRotation_angle_bounds m hm 2 1 q
  have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [hθ.1], le_trans hθ.2 (by positivity : (0 : ℝ) ≤ Real.pi / 2)⟩
  have hr1 : rawRotation m hm 2 1 q 1 ≤ 0 := by
    change Real.cos θ * q 1 - Real.sin θ * q 2 ≤ 0
    rw [hq2, mul_zero, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hcos hq1
  have hr0 : rawRotation m hm 2 1 q 0 = 0 := by
    simpa only [rawRotation, SupportedNormalTubeRotation.rotate_y] using hq0
  have he : portTwoShearRemoval m hm 1
      (physicalCorePath m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space) =
      frame m hm 2 (attachingSides 2) (rawRotation m hm 2 1 q) := by
    change portTwoShearRemoval m hm 1 (positivePortMap m hm (1,
      familyRibbon m hm 1 (positiveHeight m hm) x)) = _
    exact final_on_reserved2 m hm _ (activeTube_subset_reserved m hm 2 ht)
  rw [he]
  change portX m hm 2 0 ≤ portX m hm 2 (rawRotation m hm 2 1 q 0) +
    SmoothTwistBox.strandSign (attachingSides 2) * rawRotation m hm 2 1 q 1
  rw [hr0]
  norm_num [attachingSides, SmoothTwistBox.strandSign] <;> linarith

private theorem off_active_x_bound (t : unitInterval)
    (ht : familyRibbon m hm 1 (positiveHeight m hm)
      (bandRectangleHomeomorph m hm (t, zeroWidth)) ∉ activeTube m hm 2) :
    portX m hm 0 0 - rootRadius m hm ≤ portTwoShearRemoval m hm 1
        (physicalCorePath m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space) 0 ∨
      portTwoShearRemoval m hm 1
        (physicalCorePath m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space) 0 =
        portX m hm 2 0 + (lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth) * (t : ℝ) := by
  let x : DoubleTwistSeifertPositiveBandSurface.E2 := bandRectangleHomeomorph m hm (t, zeroWidth)
  let v := familyRibbon m hm 1 (positiveHeight m hm) x
  let w : DoubleTwistSeifertPositiveBandSurface.Space := physicalCorePath m hm 1 t
  have hx : x ∈ trimmedBandSource m hm := (bandRectangleHomeomorph m hm (t, zeroWidth)).property
  have hw : w = positivePortMap m hm (1, v) := rfl
  have hy : w 1 = -2 := by
    change (physicalCorePath m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space) 1 = -2
    rw [PortCoordinate.physicalCorePath_coordinate_one]
    norm_num [physicalTranslation]
  have hf : portTwoShearRemoval m hm 1 w = w := by
    rw [hw]
    exact removal_final_fixed m hm 1 v ht
  rw [hf]
  by_cases h0 : v ∈ activeTube m hm 0
  · left
    have him : independentPortMap m hm ((fun _ => 1), v) ∈
        (fun z => independentPortMap m hm ((fun _ => 1), z)) ''
          DoubleTwistSeifertGlobalPortSeparation.reservedTube m hm 0 (rootRadius m hm) :=
      ⟨v, activeTube_subset_reserved m hm 0 h0, rfl⟩
    rw [(independent_reserved_image m hm (fun _ => 1) 0).1] at him
    exact reserve_zero_x_lower m hm w hy him
  · right
    have hn (a : Fin 4) : v ∉ activeTube m hm a := by
      intro ha
      rcases core_seed_active_labels m hm x hx a ha with he | he
      · subst a
        exact ht ha
      · subst a
        exact h0 ha
    have hid : positivePortMap m hm (1, v) = v := by
      have hoff (a : Fin 4) : portMap m hm a 1 v = v := (port_off_active m hm a 1 v (hn a)).1
      simp only [positivePortMap, independentPortMap, hoff]
    rw [hw, hid]
    change familyRibbon m hm 1 (positiveHeight m hm) x 0 = _
    rw [familyRibbon_coordinate_zero, first_port_clock]
    have hr : (bandRectangleHomeomorph m hm (t, zeroWidth) :
        DoubleTwistSeifertPositiveBandSurface.E2) = bandRectanglePoint m hm (t, zeroWidth) :=
      bandRectangleHomeomorph_formula m hm (t, zeroWidth)
    dsimp only [x]
    rw [hr, bandRectanglePoint_clock]
    norm_num [physicalTranslation] <;> ring

/-- Entire original closed physical1 core, after removing only the selected port2 shear. -/
theorem portTwoRemoved_physicalCore1_halfplane (t : unitInterval) :
    portX m hm 2 0 ≤ portTwoShearRemoval m hm 1
        (physicalCorePath m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space) 0 ∧
      portTwoShearRemoval m hm 1
        (physicalCorePath m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space) 1 = -2 ∧
      0 ≤ portTwoShearRemoval m hm 1
        (physicalCorePath m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space) 2 := by
  have hcoords := (removal_properties m hm).2.2.2.1 1
    (physicalCorePath m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space)
  refine ⟨?_, ?_, ?_⟩
  · by_cases ht : familyRibbon m hm 1 (positiveHeight m hm)
        (bandRectangleHomeomorph m hm (t, zeroWidth)) ∈ activeTube m hm 2
    · exact active_two_x_lower m hm t ht
    · rcases off_active_x_bound m hm t ht with hc | hc
      · exact (port_center_gap m hm).le.trans hc
      · rw [hc]
        have hb := widthClock_bounds m hm zeroWidth
        have hab : firstWidthClock m hm zeroWidth ≤ lastWidthClock m hm zeroWidth :=
          (hb.2.1.trans (hb.2.2.1.trans hb.2.2.2.1)).le
        exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hab) t.property.1)
  · rw [hcoords.1, PortCoordinate.physicalCorePath_coordinate_one]
    norm_num [physicalTranslation]
  · rw [hcoords.2]
    exact CoreBoundary.physicalCorePath_height_nonneg m hm 1 t

private def coreSeed (t : unitInterval) : DoubleTwistSeifertPositiveBandSurface.Space :=
  familyRibbon m hm 1 (positiveHeight m hm) (bandRectangleHomeomorph m hm (t, zeroWidth))

private theorem coreSeed_continuous : Continuous (coreSeed m hm) := by
  have hp : Continuous (fun t : unitInterval => (t, zeroWidth)) := continuous_id.prodMk continuous_const
  have hr := Continuous.comp' (f := fun t : unitInterval => (t, zeroWidth))
    (g := fun q => (bandRectangleHomeomorph m hm q : DoubleTwistSeifertPositiveBandSurface.E2))
    (continuous_subtype_val.comp (bandRectangleHomeomorph m hm).continuous) hp
  have hs := Continuous.comp' (f := fun t : unitInterval =>
      (bandRectangleHomeomorph m hm (t, zeroWidth) : DoubleTwistSeifertPositiveBandSurface.E2))
    (g := familyRibbon m hm 1 (positiveHeight m hm))
    (familyRibbon_smooth m hm 1 (positiveHeight m hm) (positiveHeight_smooth m hm)).continuous hr
  exact hs.congr (fun _ => rfl)

private theorem coreSeed_zero : coreSeed m hm 0 =
    frame m hm 2 (attachingSides 2) ![0, 0, 0] := by
  have hz : endY m hm 1 0 zeroWidth = 0 := endY_zero m hm 1 0
  have he := bandRectangle_end m hm (1 : Fin 2) (0 : Fin 2) zeroWidth
  rw [hz] at he
  have he2 : (bandRectangleHomeomorph m hm (0, zeroWidth) :
      DoubleTwistSeifertPositiveBandSurface.E2) = endCoordinates m hm 2 (0, 0) := by
    simpa [endpointClock, physicalEnd, firstCapIndex] using he
  have hbox : endBox m hm 2 = (1 : Fin 2) := by
    rw [endBox_eq_vector]
    norm_num
  have hR := endRadius_pos m hm 2
  have hfold := (commonFoldWidth_spec m hm).1
  have hf := positiveRibbon_fullSignedCap m hm 2 0 0
    (by rw [abs_zero]; positivity) (by rw [abs_zero]; exact hfold.le)
  rw [hbox] at hf
  change familyRibbon m hm 1 (positiveHeight m hm)
    (bandRectangleHomeomorph m hm (0, zeroWidth)) = _
  rw [he2]
  exact hf

/-- A positive actual x-gap off the original activeTube2 is produced internally.
The tube is closed; compactness is applied to the complement of a smaller open clock neighborhood. -/
theorem exists_portTwo_active_x_gap : ∃ η : ℝ, 0 < η ∧ ∀ t : unitInterval,
    portTwoShearRemoval m hm 1
        (physicalCorePath m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space) 0 <
        portX m hm 2 0 + η →
      familyRibbon m hm 1 (positiveHeight m hm)
        (bandRectangleHomeomorph m hm (t, zeroWidth)) ∈ activeTube m hm 2 := by
  let q : unitInterval → DoubleTwistSeifertPositiveBandSurface.Space := fun t =>
    frameInverse m hm 2 (attachingSides 2) (coreSeed m hm t)
  have hq : Continuous q := by
    have hh := Continuous.comp' (f := coreSeed m hm)
      (g := frameInverse m hm 2 (attachingSides 2))
      (frameInverse_smooth m hm 2 (attachingSides 2)).continuous (coreSeed_continuous m hm)
    exact hh.congr (fun _ => rfl)
  have hq0 : q 0 = ![0, 0, 0] := by
    change frameInverse m hm 2 (attachingSides 2) (coreSeed m hm 0) = _
    rw [coreSeed_zero, frameInverse_frame]
  let U : Set unitInterval := {t | q t 0 ∈ Ioo (-axialSupportRadius m hm 2) (axialSupportRadius m hm 2) ∧
    SupportedNormalTubeRotation.radiusSq (q t) < (rootRadius m hm)^2}
  have hU : IsOpen U := by
    have h0 := (continuous_apply 0).comp' hq
    have h1 := (continuous_apply 1).comp' hq
    have h2 := (continuous_apply 2).comp' hq
    have hrad : Continuous (fun t => SupportedNormalTubeRotation.radiusSq (q t)) :=
      (h1.pow 2).add (h2.pow 2)
    exact ((isOpen_lt continuous_const h0).inter (isOpen_lt h0 continuous_const)).inter
      (isOpen_lt hrad continuous_const)
  have h0U : (0 : unitInterval) ∈ U := by
    change q 0 0 ∈ Ioo _ _ ∧ SupportedNormalTubeRotation.radiusSq (q 0) < _
    rw [hq0]
    have hA := axialSupportRadius_pos m hm 2
    have hρ := rootRadius_pos m hm
    constructor
    · change -axialSupportRadius m hm 2 < (0 : ℝ) ∧ 0 < axialSupportRadius m hm 2
      exact ⟨by linarith, hA⟩
    · simpa [SupportedNormalTubeRotation.radiusSq] using sq_pos_of_pos hρ
  have hsub : U ⊆ {t | coreSeed m hm t ∈ activeTube m hm 2} := by
    intro t ht
    apply (mem_activeTube_iff m hm 2 (coreSeed m hm t)).mpr
    exact ⟨⟨ht.1.1.le, ht.1.2.le⟩, ht.2.le⟩
  let K : Set unitInterval := Uᶜ
  have hK : IsCompact K := hU.isClosed_compl.isCompact
  by_cases hne : K.Nonempty
  · obtain ⟨t0, ht0, hmin⟩ := hK.exists_isMinOn hne continuous_subtype_val.continuousOn
    have ht0pos : 0 < (t0 : ℝ) := by
      by_contra hn
      have htzero : t0 = (0 : unitInterval) := Subtype.ext (le_antisymm (le_of_not_gt hn) t0.property.1)
      subst t0
      exact ht0 h0U
    have hb := widthClock_bounds m hm zeroWidth
    have hab : 0 < lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth := by
      have ho := hb.2.1.trans (hb.2.2.1.trans hb.2.2.2.1)
      exact sub_pos.mpr ho
    let η := min (portX m hm 0 0 - rootRadius m hm - portX m hm 2 0)
      ((lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth) * (t0 : ℝ))
    have hη : 0 < η := lt_min (sub_pos.mpr (port_center_gap m hm)) (mul_pos hab ht0pos)
    refine ⟨η, hη, ?_⟩
    intro t ht
    by_contra hn
    have htK : t ∈ K := fun hu => hn (hsub hu)
    have htmin : (t0 : ℝ) ≤ (t : ℝ) := (isMinOn_iff.mp hmin) t htK
    rcases off_active_x_bound m hm t hn with hc | hc
    · have hle : η ≤ portX m hm 0 0 - rootRadius m hm - portX m hm 2 0 := min_le_left _ _
      linarith
    · have hle : η ≤ (lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth) * (t0 : ℝ) := min_le_right _ _
      have hmul := mul_le_mul_of_nonneg_left htmin hab.le
      linarith
  · refine ⟨1, by norm_num, ?_⟩
    intro t ht
    apply hsub
    by_contra hn
    exact hne ⟨t, hn⟩

#check portTwoRemoved_physicalCore1_halfplane
#check exists_portTwo_active_x_gap
#print axioms portTwoRemoved_physicalCore1_halfplane
#print axioms exists_portTwo_active_x_gap
#print portTwoRemoved_physicalCore1_halfplane
#print exists_portTwo_active_x_gap
end KnotHolonomy.ProofExecution20261018.Task0302.PortTwoCore
