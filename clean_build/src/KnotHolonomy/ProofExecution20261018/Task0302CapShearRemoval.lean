import KnotHolonomy.ProofExecution20261018.Task0302CoreBoundary

/-! Remove only the actual port-1 final shear from the second ambient loop.
The first loop and its original generated normal at raw time -epsilon stay fixed.
No global half-plane, north fibre, degree, or original Gauss integer is asserted. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
namespace KnotHolonomy.ProofExecution20261018.Task0302.CapShearRemoval
open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap TargetSeifertPairing IntegralTorusGaussCycle IntegralHurewiczSphere2
open IntegralSingularLoopClass
open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine DoubleTwistSeifertPositiveBandSurface DoubleTwistSeifertNegativeBowl
open DoubleTwistSeifertGlobalPortSources DoubleTwistSeifertPositivePortMotion
open SmoothTwistBox DoubleTwistCrossingIndex BowlConnector StemRemoval BoundaryGauss
open DoubleTwistSeifertCarrierEndTrimming DoubleTwistSeifertBandLocalGeometry
open DoubleTwistSeifertPositiveBandPreparation
variable (m : ℕ) (hm : 0 < m)

/-- The inverse of the selected actual shear, in its original nonlinear world frame. -/
def capShearRemoval (t : ℝ) (w : DoubleTwistSeifertPositiveBandSurface.Space) :
    DoubleTwistSeifertPositiveBandSurface.Space :=
  frame m hm 1 (attachingSides 1) (rawShearInverse m hm 1 ((t + 1) / 2)
    (frameInverse m hm 1 (attachingSides 1) w))

private theorem removal_continuous : Continuous
    (fun q : ℝ × DoubleTwistSeifertPositiveBandSurface.Space => capShearRemoval m hm q.1 q.2) := by
  have ht : Continuous (fun q : ℝ × DoubleTwistSeifertPositiveBandSurface.Space =>
      (q.1 + 1) / 2) := by fun_prop
  exact (frame_smooth m hm 1 (attachingSides 1)).continuous.comp
    ((rawShearInverse_joint_smooth m hm 1).continuous.comp (ht.prodMk
      ((frameInverse_smooth m hm 1 (attachingSides 1)).continuous.comp continuous_snd)))

private theorem removal_injective (t : ℝ) : Injective (capShearRemoval m hm t) := by
  have hl : LeftInverse
      (fun w => frame m hm 1 (attachingSides 1) (rawShear m hm 1 ((t + 1) / 2)
        (frameInverse m hm 1 (attachingSides 1) w))) (capShearRemoval m hm t) := by
    intro w
    simp only [capShearRemoval, frameInverse_frame, rawShear_inverse_right, frame_frameInverse]
  exact hl.injective

private theorem removal_zero (w : DoubleTwistSeifertPositiveBandSurface.Space) :
    capShearRemoval m hm 0 w = w := by
  have hi := (portShearData m hm 1).inverse_left 0
    (swapNormals (frameInverse m hm 1 (attachingSides 1) w))
  rw [SupportedGraphShear.shear_zero] at hi
  have ht : 2 * (((0 : ℝ) + 1) / 2) - 1 = 0 := by norm_num
  change frame m hm 1 (attachingSides 1) (swapNormals
    (SupportedGraphShear.inverse (portShearData m hm 1).H (portShearData m hm 1).ηw
      (2 * (((0 : ℝ) + 1) / 2) - 1)
      (swapNormals (frameInverse m hm 1 (attachingSides 1) w)))) = w
  rw [ht, hi, swapNormals_twice, frame_frameInverse]

private theorem removal_coordinate_one (t : ℝ) (w : DoubleTwistSeifertPositiveBandSurface.Space) :
    capShearRemoval m hm t w 1 = w 1 := by
  simp [capShearRemoval, frame, frameInverse, rawShearInverse, swapNormals_apply] <;> ring

private theorem removal_height (t : ℝ) (w : DoubleTwistSeifertPositiveBandSurface.Space) :
    capShearRemoval m hm t w 2 = w 2 := by
  simp [capShearRemoval, frame, frameInverse, rawShearInverse, swapNormals_apply]

private theorem removal_plane_fixed (t : ℝ) (w : DoubleTwistSeifertPositiveBandSurface.Space)
    (hw : w 2 = 0) : capShearRemoval m hm t w = w := by
  let v := frameInverse m hm 1 (attachingSides 1) w
  have hv : v 2 = 0 := hw
  have hs : swapNormals v = ![v 0, 0, v 1] := by
    ext i
    fin_cases i <;> simp [swapNormals_apply, hv]
  have hr : rawShearInverse m hm 1 ((t + 1) / 2) v = v := by
    rw [rawShearInverse, hs, (portShearData m hm 1).inverse_axis_fixed, ← hs, swapNormals_twice]
  change frame m hm 1 (attachingSides 1) (rawShearInverse m hm 1 ((t + 1) / 2) v) = w
  rw [hr]
  exact frame_frameInverse m hm 1 (attachingSides 1) w

/-- All times are genuine continuous injective ambient maps; y and height are
preserved everywhere, and the original height-zero plane is fixed pointwise. -/
theorem capShearRemoval_properties :
    Continuous (fun q : ℝ × DoubleTwistSeifertPositiveBandSurface.Space =>
      capShearRemoval m hm q.1 q.2) ∧
    (∀ t : ℝ, Injective (capShearRemoval m hm t)) ∧
    (∀ w, capShearRemoval m hm 0 w = w) ∧
    (∀ t w, capShearRemoval m hm t w 1 = w 1 ∧ capShearRemoval m hm t w 2 = w 2) ∧
    (∀ t w, w 2 = 0 → capShearRemoval m hm t w = w) := by
  exact ⟨removal_continuous m hm, removal_injective m hm, removal_zero m hm,
    fun t w => ⟨removal_coordinate_one m hm t w, removal_height m hm t w⟩,
    removal_plane_fixed m hm⟩

/-- Only an actual seed in reserve 1 is reduced to its own rotation. No whole-core
reserve membership is assumed or claimed. -/
theorem capShearRemoval_final_on_reserved (v : DoubleTwistSeifertPositiveBandSurface.Space)
    (hv : v ∈ DoubleTwistSeifertGlobalPortSeparation.reservedTube m hm 1 (rootRadius m hm)) :
    capShearRemoval m hm 1 (positivePortMap m hm (1, v)) =
      frame m hm 1 (attachingSides 1) (rawRotation m hm 1 1
        (frameInverse m hm 1 (attachingSides 1) v)) := by
  change capShearRemoval m hm 1 (independentPortMap m hm ((fun _ => 1), v)) = _
  rw [independent_on_reserved m hm (fun _ => 1) 1 v hv]
  simp only [capShearRemoval, portMap, rawPort, frameInverse_frame]
  rw [show (((1 : ℝ) + 1) / 2) = 1 by norm_num, rawShear_inverse_left]

/-- On the actual first active-cap part only, the shear-removed physical core0
lies on the indicated side of the original port center. No whole-core bound is asserted. -/
theorem capShearRemoval_physicalCore0_active_x_lower (t : unitInterval)
    (ht : familyRibbon m hm 0 (positiveHeight m hm)
      (bandRectangleHomeomorph m hm (t, zeroWidth)) ∈ activeTube m hm 1) :
    portX m hm 1 0 ≤ capShearRemoval m hm 1
      (physicalCorePath m hm 0 t : DoubleTwistSeifertPositiveBandSurface.Space) 0 := by
  let x : DoubleTwistSeifertPositiveBandSurface.E2 := bandRectangleHomeomorph m hm (t, zeroWidth)
  let q := bandPortCoordinates m hm 1 0 x
  have hx : x ∈ trimmedBandSource m hm := (bandRectangleHomeomorph m hm (t, zeroWidth)).property
  have hw : x 1 = 0 := by
    change (bandRectangleHomeomorph m hm (t, zeroWidth) : DoubleTwistSeifertPositiveBandSurface.E2) 1 = 0
    have hr : (bandRectangleHomeomorph m hm (t, zeroWidth) :
        DoubleTwistSeifertPositiveBandSurface.E2) = bandRectanglePoint m hm (t, zeroWidth) :=
      bandRectangleHomeomorph_formula m hm (t, zeroWidth)
    rw [hr]
    exact bandRectanglePoint_width m hm (t, zeroWidth)
  have hq0 : q 0 = 0 := by
    change bandPortCoordinates m hm 1 0 x 0 = 0
    rw [bandPort_axial_eq m hm 1 0 x hx ht]
    simp only [physicalY, hw, zero_mul]
  have hq2 : q 2 = 0 := (bandPort_profiles_height_zero m hm 1 0 x hx ht).2.2.2.2
  have hq1 : q 1 ≤ 0 := bandPort_radial_nonpos m hm 1 0 x hx ht
  let θ := SupportedNormalTubeRotation.angle (quarterAngle m hm 1)
    (DoubleTwistSeifertGlobalPortRotation.radialCutoff (rootRadius m hm))
    (Real.smoothTransition (2 * (1 : ℝ))) q
  have hθ : θ ∈ Icc (-Real.pi / 2) 0 := rawRotation_angle_bounds m hm 1 1 q
  have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [hθ.1], le_trans hθ.2 (by positivity : (0 : ℝ) ≤ Real.pi / 2)⟩
  have hr1 : rawRotation m hm 1 1 q 1 ≤ 0 := by
    change Real.cos θ * q 1 - Real.sin θ * q 2 ≤ 0
    rw [hq2, mul_zero, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hcos hq1
  have hr0 : rawRotation m hm 1 1 q 0 = 0 := by
    simpa only [rawRotation, SupportedNormalTubeRotation.rotate_y] using hq0
  have he : capShearRemoval m hm 1
      (physicalCorePath m hm 0 t : DoubleTwistSeifertPositiveBandSurface.Space) =
      frame m hm 1 (attachingSides 1) (rawRotation m hm 1 1 q) := by
    change capShearRemoval m hm 1 (positivePortMap m hm (1,
      familyRibbon m hm 0 (positiveHeight m hm) x)) = _
    exact capShearRemoval_final_on_reserved m hm _ (activeTube_subset_reserved m hm 1 ht)
  rw [he]
  change portX m hm 1 0 ≤ portX m hm 1 (rawRotation m hm 1 1 q 0) +
    strandSign (attachingSides 1) * rawRotation m hm 1 1 q 1
  rw [hr0]
  norm_num [attachingSides, strandSign] <;> linarith
/-- Actual second ambient base minus first raw(-epsilon) point. The second
curve is not packaged as a new point of PositiveCarrier. -/
def capShearDifference (ε : ℝ) : C(unitInterval × Torus, TargetLinkingGaussMap.E3) where
  toFun q := r3ToE3 (capShearRemoval m hm (q.1 : ℝ)
      (closedLoopMap (boundaryCoreLoop m hm (Fin.rev (1 : Fin 2))) q.2.2 :
        DoubleTwistSeifertPositiveBandSurface.Space)) -
    r3ToE3 (rawNormalOffset m hm (-ε)
      (closedLoopMap (boundaryCoreLoop m hm (Fin.rev (0 : Fin 2))) q.2.1))
  continuous_toFun := by
    have ha : Continuous (fun q : unitInterval × Torus =>
        closedLoopMap (boundaryCoreLoop m hm (Fin.rev (0 : Fin 2))) q.2.1) :=
      (closedLoopMap (boundaryCoreLoop m hm (Fin.rev (0 : Fin 2)))).continuous.comp continuous_snd.fst
    have hb : Continuous (fun q : unitInterval × Torus =>
        (closedLoopMap (boundaryCoreLoop m hm (Fin.rev (1 : Fin 2))) q.2.2 :
          DoubleTwistSeifertPositiveBandSurface.Space)) :=
      continuous_subtype_val.comp ((closedLoopMap
        (boundaryCoreLoop m hm (Fin.rev (1 : Fin 2)))).continuous.comp continuous_snd.snd)
    have hsecond := (removal_continuous m hm).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk hb)
    have hfirst : Continuous (fun q : unitInterval × Torus => rawNormalOffset m hm (-ε)
        (closedLoopMap (boundaryCoreLoop m hm (Fin.rev (0 : Fin 2))) q.2.1)) :=
      (continuous_subtype_val.comp ha).add
        ((continuous_const : Continuous (fun _ : unitInterval × Torus => (-ε : ℝ))).smul ((positiveUnitNormal_continuous m hm).comp ha))
    exact (r3ToE3.continuous.comp hsecond).sub (r3ToE3.continuous.comp hfirst)

private theorem actual_raw_ne (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (a b : PositiveCarrier m hm) : (b : DoubleTwistSeifertPositiveBandSurface.Space) ≠
      rawNormalOffset m hm (-ε) a := by
  intro he
  apply carrierPairDifference_ne_zero m hm ε hε (a, b)
  change r3ToE3 (b : DoubleTwistSeifertPositiveBandSurface.Space) -
    r3ToE3 (rawNormalOffset m hm (-ε) a) = 0
  rw [he, sub_self]

private theorem open_core_clock (s : unitInterval) (hs : ¬ boundaryClock s) :
    (s : ℝ) ∈ Ioo (1 / 2) (3 / 4) := by
  change ¬ ((s : ℝ) ≤ 1 / 2 ∨ 3 / 4 ≤ (s : ℝ)) at hs
  exact ⟨lt_of_not_ge (not_or.mp hs).1, lt_of_not_ge (not_or.mp hs).2⟩

/-- Every actual ambient difference is nonzero throughout the homotopy, for
all original admissible epsilon <= 1, with the first original normal fixed. -/
theorem capShearDifference_ne_zero (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (hεle : ε ≤ 1)
    (q : unitInterval × Torus) : capShearDifference m hm ε q ≠ 0 := by
  rcases q with ⟨τ, x, y⟩
  obtain ⟨s, rfl⟩ := unitInterval_coe_surjective x
  obtain ⟨t, rfl⟩ := unitInterval_coe_surjective y
  intro hzero
  change r3ToE3 (capShearRemoval m hm (τ : ℝ)
      (closedLoopMap (boundaryCoreLoop m hm 0) ((t : ℝ) : LoopCircle) :
        DoubleTwistSeifertPositiveBandSurface.Space)) -
    r3ToE3 (rawNormalOffset m hm (-ε)
      (closedLoopMap (boundaryCoreLoop m hm 1) ((s : ℝ) : LoopCircle))) = 0 at hzero
  rw [closedLoopMap_apply, closedLoopMap_apply] at hzero
  have he : capShearRemoval m hm (τ : ℝ)
      (boundaryCoreLoop m hm 0 t : DoubleTwistSeifertPositiveBandSurface.Space) =
      rawNormalOffset m hm (-ε) (boundaryCoreLoop m hm 1 s) :=
    r3ToE3_injective (sub_eq_zero.mp hzero)
  have horig := actual_raw_ne m hm ε hε (boundaryCoreLoop m hm 1 s) (boundaryCoreLoop m hm 0 t)
  by_cases hs : boundaryClock s
  · obtain ⟨z, hz⟩ := boundaryCoreLoop_boundaryClock m hm 1 s hs
    have hf : capShearRemoval m hm (τ : ℝ)
        (rawNormalOffset m hm (-ε) (boundaryCoreLoop m hm 1 s)) =
        rawNormalOffset m hm (-ε) (boundaryCoreLoop m hm 1 s) := by
      apply removal_plane_fixed m hm
      rw [hz]
      exact BoundaryPlane.bowlBoundaryCircle_rawNormalOffset_height_zero m hm (-ε) z
    exact horig ((removal_injective m hm (τ : ℝ)) (he.trans hf.symm))
  · have hsc := open_core_clock s hs
    by_cases ht : boundaryClock t
    · obtain ⟨z, hz⟩ := boundaryCoreLoop_boundaryClock m hm 0 t ht
      have hf : capShearRemoval m hm (τ : ℝ)
          (boundaryCoreLoop m hm 0 t : DoubleTwistSeifertPositiveBandSurface.Space) =
          (boundaryCoreLoop m hm 0 t : DoubleTwistSeifertPositiveBandSurface.Space) := by
        apply removal_plane_fixed m hm
        rw [hz]
        exact BoundaryPlane.bowlBoundaryCircle_height_zero m hm z
      exact horig (hf.symm.trans he)
    · have htc := open_core_clock t ht
      rw [boundaryCoreLoop_coreClock m hm 1 s hsc, boundaryCoreLoop_coreClock m hm 0 t htc] at he
      have hy := congrArg (fun v : DoubleTwistSeifertPositiveBandSurface.Space => v 1) he
      rw [removal_coordinate_one] at hy
      change (physicalCorePath m hm 0 _ : DoubleTwistSeifertPositiveBandSurface.Space) 1 =
        (physicalCorePath m hm 1 _ : DoubleTwistSeifertPositiveBandSurface.Space) 1 +
          (-ε) * positiveUnitNormal m hm (physicalCorePath m hm 1 _) 1 at hy
      rw [PortCoordinate.physicalCorePath_coordinate_one, PortCoordinate.physicalCorePath_coordinate_one] at hy
      norm_num [physicalTranslation] at hy
      have hn := PortCoordinate.positiveUnitNormal_coordinate_one_abs_le_one m hm
        (physicalCorePath m hm 1 ⟨4 * (s : ℝ) - 2, by constructor <;> linarith [hsc.1, hsc.2]⟩)
      have hb := mul_le_mul_of_nonneg_left (abs_le.mp hn).1 hε.1.le
      nlinarith

private def capShearGaussFamily (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (hεle : ε ≤ 1) :
    C(unitInterval × Torus, Sphere2) :=
  normalizeMap (capShearDifference m hm ε) (capShearDifference_ne_zero m hm ε hε hεle)

/-- Normalization of the actual ambient family, at its original unit time. -/
def capShearGaussMap (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (hεle : ε ≤ 1)
    (τ : unitInterval) : C(Torus, Sphere2) := (capShearGaussFamily m hm ε hε hεle).curry τ

/-- Actual sphere-valued homotopy; no ambient point is forged as a carrier point. -/
def capShearGaussHomotopy (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (hεle : ε ≤ 1) :
    (carrierLoopGaussMap m hm ε hε
      (closedLoopMap (boundaryCoreLoop m hm (Fin.rev (0 : Fin 2))))
      (closedLoopMap (boundaryCoreLoop m hm (Fin.rev (1 : Fin 2))))).Homotopy
      (capShearGaussMap m hm ε hε hεle 1) where
  toContinuousMap := capShearGaussFamily m hm ε hε hεle
  map_zero_left q := by
    apply Subtype.ext
    have hd : capShearDifference m hm ε (0, q) = carrierPairDifference m hm ε
        (closedLoopMap (boundaryCoreLoop m hm (Fin.rev (0 : Fin 2))) q.1,
         closedLoopMap (boundaryCoreLoop m hm (Fin.rev (1 : Fin 2))) q.2) := by
      change r3ToE3 (capShearRemoval m hm 0
        (closedLoopMap (boundaryCoreLoop m hm (Fin.rev (1 : Fin 2))) q.2 :
          DoubleTwistSeifertPositiveBandSurface.Space)) - _ = _
      rw [removal_zero]
      rfl
    change ‖capShearDifference m hm ε (0, q)‖⁻¹ • capShearDifference m hm ε (0, q) =
      ‖carrierPairDifference m hm ε
        (closedLoopMap (boundaryCoreLoop m hm (Fin.rev (0 : Fin 2))) q.1,
         closedLoopMap (boundaryCoreLoop m hm (Fin.rev (1 : Fin 2))) q.2)‖⁻¹ •
      carrierPairDifference m hm ε
        (closedLoopMap (boundaryCoreLoop m hm (Fin.rev (0 : Fin 2))) q.1,
         closedLoopMap (boundaryCoreLoop m hm (Fin.rev (1 : Fin 2))) q.2)
    rw [hd]
  map_one_left q := by rfl

/-- The original integral class, with its ordered B-minus-A cycle and coefficient1,
is the class of the actual shear-removed final ambient Gauss map. -/
theorem actualGaussClass_eq_capShearRemoved (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (hεle : ε ≤ 1) :
    actualGauss2ClassZ m hm 0 1 = mappedTorus2ClassZ (capShearGaussMap m hm ε hε hεle 1) := by
  calc
    _ = mappedTorus2ClassZ (carrierLoopGaussMap m hm ε hε
        (closedLoopMap (boundaryCoreLoop m hm (Fin.rev (0 : Fin 2))))
        (closedLoopMap (boundaryCoreLoop m hm (Fin.rev (1 : Fin 2))))) :=
      StemRemoval.actualGaussClass_eq_boundaryCoreLoops m hm ε hε 0 1
    _ = _ := by
      rw [← torus2ClassZ_naturality, ← torus2ClassZ_naturality,
        Hn_map_eq_of_homotopy 2 (capShearGaussHomotopy m hm ε hε hεle)]

#check capShearRemoval
#check capShearRemoval_properties
#check capShearRemoval_final_on_reserved
#check capShearRemoval_physicalCore0_active_x_lower
#check capShearDifference
#check capShearDifference_ne_zero
#check capShearGaussMap
#check capShearGaussHomotopy
#check actualGaussClass_eq_capShearRemoved
#print axioms capShearRemoval
#print axioms capShearRemoval_properties
#print axioms capShearRemoval_final_on_reserved
#print axioms capShearRemoval_physicalCore0_active_x_lower
#print axioms capShearDifference
#print axioms capShearDifference_ne_zero
#print axioms capShearGaussMap
#print axioms capShearGaussHomotopy
#print axioms actualGaussClass_eq_capShearRemoved
#print capShearDifference_ne_zero
#print actualGaussClass_eq_capShearRemoved
end KnotHolonomy.ProofExecution20261018.Task0302.CapShearRemoval
