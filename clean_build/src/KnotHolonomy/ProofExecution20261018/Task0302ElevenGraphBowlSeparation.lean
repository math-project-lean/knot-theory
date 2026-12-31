import KnotHolonomy.ProofExecution20261018.Task0302ElevenBandTranslation
import KnotHolonomy.ProofExecution20261018.Task0302ElevenBowlConnector

/-!
# Physical-zero graph ribbon versus the whole inversely moved original Bowl

The reference graph is the literal physical translation of the verified
physical-one graph. Its flat projection lies INSIDE the actual K-cell.
There the original defining function is strictly positive at interior times,
so the actual negative Bowl has strictly negative height: its flat row meets
the Bowl only at the two original ports.

On an active port the flat row has the original signed radial coordinate at
most zero. The actual bounded clockwise rotation and swapped shear therefore
have nonnegative height, and height zero forces the original point to be fixed.
Outside active ports the motion is identity. The original profile vanishes
on each active tube. These facts give whole inverse-Bowl separation for every
real port time and every nonnegative graph-height parameter, without flattening
or assuming invariance of the Bowl.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

namespace KnotHolonomy.ProofExecution20261018.Task0302.ElevenGraphBowlSeparation

open KnotHolonomy.Geometry KnotHolonomy.Family
open KnotHolonomy.Unknotting.DiagramEquivalence
open SmoothTwistBox DoubleTwistLayout DoubleTwistCrossingIndex
open DoubleTwistSeifertOuterPlanarCarrier DoubleTwistSeifertCarrierEndTrimming
open DoubleTwistSeifertNegativeBowl DoubleTwistSeifertPositivePortMotion
open DoubleTwistSeifertPositiveBandPreparation
open DoubleTwistSeifertGlobalPortSources (portGraph portX portY frame frameInverse)
open SeifertPositiveSurfaceSpine BowlSlitBinding ActualFoldStraightening
open ReferenceGraphRibbon ElevenBandTranslation ElevenBowlConnector

local notation "E3" => Fin 3 → ℝ
variable (m : ℕ) (hm : 0 < m)

/-- The literal affine physical-zero port row at height zero. -/
def elevenFlatStrip (q : ℝ × ℝ) : E3 :=
  bandTranslation m + originalZeroSlitStrip m hm q

/-- The same translated graph, retaining the original actual height profile. -/
def elevenGraphRibbon (κ : ℝ) (q : ℝ × ℝ) : E3 :=
  bandTranslation m + graphRibbon m hm κ q

theorem elevenFlatStrip_formula (t y : ℝ) (hy : |y| ≤ collarHalfWidth m hm) :
    elevenFlatStrip m hm (t, y) =
      ![(1 - t) * kLeft m hm y + t * kRight m hm y, y, 0] := by
  rw [elevenFlatStrip, originalZeroSlitStrip_formula m hm t y
    (hy.trans (collarHalfWidth_le_slit m hm))]
  ext i
  fin_cases i <;> simp [bandTranslation, physicalTranslation, kLeft, kRight, lLeft, lRight]
  ring

theorem elevenGraphRibbon_formula (κ t y : ℝ) (hy : |y| ≤ collarHalfWidth m hm) :
    elevenGraphRibbon m hm κ (t, y) =
      ![(1 - t) * kLeft m hm y + t * kRight m hm y, y,
        κ * positiveHeight m hm (graphClock m hm (t, y))] := by
  have hx := congrFun (elevenFlatStrip_formula m hm t y hy) 0
  have hy' := congrFun (elevenFlatStrip_formula m hm t y hy) 1
  ext i
  fin_cases i
  · exact hx
  · exact hy'
  · simp [elevenGraphRibbon, graphRibbon, bandTranslation, physicalTranslation]

theorem elevenGraphRibbon_joint_smooth :
    ContDiff ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => elevenGraphRibbon m hm q.1 q.2) :=
  contDiff_const.add (graphRibbon_joint_smooth m hm)

theorem elevenGraphRibbon_zero (q : ℝ × ℝ) :
    elevenGraphRibbon m hm 0 q = elevenFlatStrip m hm q := by
  rw [elevenGraphRibbon, graphRibbon_zero]
  rfl

private theorem graph_eq_flat_of_profile_zero (κ : ℝ) (q : ℝ × ℝ)
    (hb : positiveHeight m hm (graphClock m hm q) = 0) :
    elevenGraphRibbon m hm κ q = elevenFlatStrip m hm q := by
  rw [elevenGraphRibbon, graphRibbon_eq_slit_of_profile_zero m hm κ q hb]
  rfl

theorem elevenFlatStrip_endpoints (y : ℝ) (hy : |y| ≤ collarHalfWidth m hm) :
    elevenFlatStrip m hm (0, y) = portGraph m hm 1 y ∧
      elevenFlatStrip m hm (1, y) = portGraph m hm 3 y := by
  have hy0 := hy.trans (collarHalfWidth_le_first0 m hm)
  have hy1 := hy.trans (collarHalfWidth_le_last0 m hm)
  rw [elevenFlatStrip_formula m hm 0 y hy, elevenFlatStrip_formula m hm 1 y hy,
    physical0_first_portGraph m hm y (by linarith [endRadius_pos m hm 1]),
    physical0_last_portGraph m hm y (by linarith [endRadius_pos m hm 3])]
  simp

/-- The actual positive defining function, rather than planar exclusion,
separates the interior flat row from the original negative Bowl. -/
theorem elevenFlatStrip_mem_negativeBowl_iff (t y : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (hy : |y| ≤ collarHalfWidth m hm) :
    elevenFlatStrip m hm (t, y) ∈ negativeBowlSet m hm ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro hp
    by_contra he
    have ht' : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ht.1 (fun h => he (Or.inl h.symm)),
        lt_of_le_of_ne ht.2 (fun h => he (Or.inr h))⟩
    have hpos := definingFunction_planarConnector_pos m hm t y ht' hy
    have hproj : PlanarLift.projection (elevenFlatStrip m hm (t, y)) =
        planarConnector m hm (t, y) := by
      rw [elevenFlatStrip_formula m hm t y hy]
      ext i
      fin_cases i <;> rfl
    have hz : elevenFlatStrip m hm (t, y) 2 = 0 := by
      rw [elevenFlatStrip_formula m hm t y hy]
      rfl
    have hzero := hp.2
    rw [hz, hproj, zero_pow (by decide : 2 ≠ 0)] at hzero
    exact (ne_of_gt hpos) hzero.symm
  · rintro (rfl | rfl)
    · rw [(elevenFlatStrip_endpoints m hm y hy).1,
        ← (bowlConnector_port_endpoints m hm y hy).1]
      exact bowlConnector_mem m hm 0 y ⟨le_refl 0, zero_le_one⟩ hy
    · rw [(elevenFlatStrip_endpoints m hm y hy).2,
        ← (bowlConnector_port_endpoints m hm y hy).2]
      exact bowlConnector_mem m hm 1 y ⟨zero_le_one, le_refl 1⟩ hy

private theorem rawShear_fixed_height_zero (a : Fin 4) (τ : ℝ) (p : E3)
    (hz : p 2 = 0) : rawShear m hm a τ p = p := by
  have hs : swapNormals p = ![p 0, 0, p 1] := by
    ext i
    fin_cases i <;> simp [swapNormals_apply, hz]
  rw [rawShear, hs, (portShearData m hm a).axis_fixed]
  ext i
  fin_cases i <;> simp [swapNormals_apply, hz]

private theorem rawPort_nonpositive_flat (a : Fin 4) (τ : ℝ) (p : E3)
    (hr : p 1 ≤ 0) (hz : p 2 = 0) :
    0 ≤ rawPort m hm a τ p 2 ∧
      (rawPort m hm a τ p 2 = 0 → rawPort m hm a τ p = p) := by
  let α := SupportedNormalTubeRotation.angle (quarterAngle m hm a)
    (DoubleTwistSeifertGlobalPortRotation.radialCutoff (rootRadius m hm))
    (Real.smoothTransition (2 * τ)) p
  have hα : α ∈ Icc (-Real.pi / 2) 0 := rawRotation_angle_bounds m hm a τ p
  have hsin : Real.sin α ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le hα.2 (by linarith [hα.1, Real.pi_pos])
  have hzRot : rawRotation m hm a τ p 2 = Real.sin α * p 1 := by
    change Real.sin α * p 1 + Real.cos α * p 2 = _
    rw [hz, mul_zero, add_zero]
  constructor
  · rw [rawPort, rawShear_height, hzRot]
    exact mul_nonneg_of_nonpos_of_nonpos hsin hr
  · intro hzero
    rw [rawPort, rawShear_height, hzRot] at hzero
    have hrot : rawRotation m hm a τ p = p := by
      change ![p 0, Real.cos α * p 1 - Real.sin α * p 2,
        Real.sin α * p 1 + Real.cos α * p 2] = p
      rcases mul_eq_zero.mp hzero with hs | hrzero
      · have hc0 : 0 ≤ Real.cos α :=
          Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hα.1])
            (by linarith [hα.2, Real.pi_pos])
        have htrig := Real.cos_sq_add_sin_sq α
        have hc : Real.cos α = 1 := by rw [hs] at htrig; nlinarith
        ext i
        fin_cases i <;> simp [hs, hc]
      · ext i
        fin_cases i <;> simp [hrzero, hz]
    rw [rawPort, hrot, rawShear_fixed_height_zero m hm a τ p hz]

private theorem portMap_nonpositive_flat (a : Fin 4) (τ : ℝ) (p : E3)
    (hr : frameInverse m hm a (attachingSides a) p 1 ≤ 0) (hz : p 2 = 0) :
    0 ≤ portMap m hm a τ p 2 ∧
      (portMap m hm a τ p 2 = 0 → portMap m hm a τ p = p) := by
  have h := rawPort_nonpositive_flat m hm a τ
    (frameInverse m hm a (attachingSides a) p) hr hz
  refine ⟨h.1, ?_⟩
  intro hzero
  rw [portMap, h.2 hzero, DoubleTwistSeifertGlobalPortSources.frame_frameInverse]

private theorem portY_vector (a : Fin 4) :
    portY m hm a = (![-2, 0, -2, 0] : Fin 4 → ℝ) a := by
  change physicalTranslation m (endBox m hm a) 1 = _
  rw [endBox_eq_vector]
  fin_cases a <;> rfl

/-- The same signed radial inequality is decoded on the actual K-cell row. -/
private theorem flat_active_radial_nonpos (a : Fin 4) (t y : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (hy : |y| ≤ collarHalfWidth m hm)
    (hp : elevenFlatStrip m hm (t, y) ∈ activeTube m hm a) :
    frameInverse m hm a (attachingSides a) (elevenFlatStrip m hm (t, y)) 1 ≤ 0 := by
  let p := elevenFlatStrip m hm (t, y)
  have hform := elevenFlatStrip_formula m hm t y hy
  have hY : p 1 = y := by rw [show p = _ from hform]; rfl
  have hX : p 0 = planarConnector m hm (t, y) 0 := by
    rw [show p = _ from hform]
    rfl
  have hbounds := planarConnector_x_bounds m hm t y ht
  have hL : kLeft m hm y ≤ p 0 := by rw [hX]; exact hbounds.1
  have hU : p 0 ≤ kRight m hm y := by rw [hX]; exact hbounds.2
  have hax : |p 1 - portY m hm a| < 7 * endRadius m hm a / 4 :=
    lt_of_le_of_lt (abs_le.mpr hp.1) (axialSupportRadius_lt_sevenQuarter m hm a)
  have hyhalf : |y| ≤ (1 : ℝ) / 2 := hy.trans (by
    linarith [collarHalfWidth_le_sixteenth m hm])
  have hyfirst := hy.trans (collarHalfWidth_le_first0 m hm)
  have hylast := hy.trans (collarHalfWidth_le_last0 m hm)
  have hfirst := physical0_first_portGraph m hm y (by linarith [endRadius_pos m hm 1])
  have hlast := physical0_last_portGraph m hm y (by linarith [endRadius_pos m hm 3])
  change strandSign (attachingSides a) * (p 0 - portX m hm a (p 1 - portY m hm a)) ≤ 0
  fin_cases a
  · have ha := abs_lt.mp hax
    rw [hY, portY_vector] at ha
    norm_num at ha
    exfalso
    linarith [ha.2, endRadius_upper m hm 0, (abs_le.mp hyhalf).1]
  · have hx : portX m hm 1 y = kLeft m hm y := by
      simpa [portGraph] using congrFun hfirst 0
    have hcy : p 1 - portY m hm 1 = y := by rw [hY, portY_vector]; norm_num
    change strandSign (attachingSides 1) * (p 0 - portX m hm 1 (p 1 - portY m hm 1)) ≤ 0
    rw [hcy, hx]
    norm_num [attachingSides, strandSign]
    linarith
  · have ha := abs_lt.mp hax
    rw [hY, portY_vector] at ha
    norm_num at ha
    exfalso
    linarith [ha.2, endRadius_upper m hm 2, (abs_le.mp hyhalf).1]
  · have hx : portX m hm 3 y = kRight m hm y := by
      simpa [portGraph] using congrFun hlast 0
    have hcy : p 1 - portY m hm 3 = y := by rw [hY, portY_vector]; norm_num
    change strandSign (attachingSides 3) * (p 0 - portX m hm 3 (p 1 - portY m hm 3)) ≤ 0
    rw [hcy, hx]
    norm_num [attachingSides, strandSign]
    linarith

private theorem flat_forward_height (τ t y : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (hy : |y| ≤ collarHalfWidth m hm) :
    0 ≤ positivePortMap m hm (τ, elevenFlatStrip m hm (t, y)) 2 ∧
      (positivePortMap m hm (τ, elevenFlatStrip m hm (t, y)) 2 = 0 →
        positivePortMap m hm (τ, elevenFlatStrip m hm (t, y)) = elevenFlatStrip m hm (t, y)) := by
  let p := elevenFlatStrip m hm (t, y)
  have hz : p 2 = 0 := by rw [show p = _ from elevenFlatStrip_formula m hm t y hy]; rfl
  by_cases h : ∃ a : Fin 4, p ∈ activeTube m hm a
  · obtain ⟨a, ha⟩ := h
    have hr := flat_active_radial_nonpos m hm a t y ht hy ha
    change 0 ≤ independentPortMap m hm ((fun _ => τ), p) 2 ∧
      (independentPortMap m hm ((fun _ => τ), p) 2 = 0 → independentPortMap m hm ((fun _ => τ), p) = p)
    rw [independent_on_reserved m hm (fun _ => τ) a p (activeTube_subset_reserved m hm a ha)]
    exact portMap_nonpositive_flat m hm a τ p hr hz
  · have hf (a : Fin 4) : portMap m hm a τ p = p :=
      (port_off_active m hm a τ p (fun ha => h ⟨a, ha⟩)).1
    have he : positivePortMap m hm (τ, p) = p := by
      simp only [positivePortMap, independentPortMap, hf]
    exact ⟨by change 0 ≤ positivePortMap m hm (τ, p) 2; rw [he, hz], fun _ => he⟩

private theorem positivePort_axis_fixed_closed (a : Fin 4) (τ y : ℝ)
    (hy : |y| ≤ 3 * endRadius m hm a / 2) :
    positivePortMap m hm (τ, portGraph m hm a y) = portGraph m hm a y := by
  have hframe : portGraph m hm a y = frame m hm a (attachingSides a) ![y, 0, 0] := by
    ext i
    fin_cases i <;> simp [portGraph, frame]
  have hp : portGraph m hm a y ∈
      DoubleTwistSeifertGlobalPortSeparation.reservedTube m hm a (rootRadius m hm) := by
    rw [hframe]
    exact fullSignedCap_mem_reserved m hm a y 0 hy (by simpa using (commonFoldWidth_spec m hm).1.le)
  rw [positivePortMap, independent_on_reserved m hm (fun _ => τ) a _ hp]
  exact port_axis_fixed m hm a τ y

private theorem flat_forward_mem_bowl_iff (τ t y : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (hy : |y| ≤ collarHalfWidth m hm) :
    positivePortMap m hm (τ, elevenFlatStrip m hm (t, y)) ∈ negativeBowlSet m hm ↔
      t = 0 ∨ t = 1 := by
  constructor
  · intro hb
    have hz := flat_forward_height m hm τ t y ht hy
    have he := hz.2 (le_antisymm hb.1 hz.1)
    rw [he] at hb
    exact (elevenFlatStrip_mem_negativeBowl_iff m hm t y ht hy).mp hb
  · intro he
    have hfix : positivePortMap m hm (τ, elevenFlatStrip m hm (t, y)) =
        elevenFlatStrip m hm (t, y) := by
      rcases he with rfl | rfl
      · rw [(elevenFlatStrip_endpoints m hm y hy).1]
        exact positivePort_axis_fixed_closed m hm 1 τ y (by
          have hy0 := hy.trans (collarHalfWidth_le_first0 m hm)
          linarith [endRadius_pos m hm 1])
      · rw [(elevenFlatStrip_endpoints m hm y hy).2]
        exact positivePort_axis_fixed_closed m hm 3 τ y (by
          have hy1 := hy.trans (collarHalfWidth_le_last0 m hm)
          linarith [endRadius_pos m hm 3])
    rw [hfix]
    exact (elevenFlatStrip_mem_negativeBowl_iff m hm t y ht hy).mpr he

/-- The entire original inverse Bowl, at every real port time, meets this
actual flat K-cell row only at the original two attaching ends. -/
theorem elevenFlatStrip_mem_inverseBowl_iff (τ t y : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (hy : |y| ≤ collarHalfWidth m hm) :
    elevenFlatStrip m hm (t, y) ∈
        (fun p => positivePortInverse m hm (τ, p)) '' negativeBowlSet m hm ↔
      t = 0 ∨ t = 1 := by
  constructor
  · rintro ⟨p, hp, he⟩
    apply (flat_forward_mem_bowl_iff m hm τ t y ht hy).mp
    rw [← he, positivePort_inverse_right]
    exact hp
  · intro htEnd
    exact ⟨positivePortMap m hm (τ, elevenFlatStrip m hm (t, y)),
      (flat_forward_mem_bowl_iff m hm τ t y ht hy).mpr htEnd,
      positivePort_inverse_left m hm τ _⟩

private theorem graph_clock_mem_box (t y : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (hy : |y| ≤ collarHalfWidth m hm) :
    graphClock m hm (t, y) ∈ Icc (-1) (width m - 1) := by
  have hformula := originalZeroSlitStrip_formula m hm t y
    (hy.trans (collarHalfWidth_le_slit m hm))
  have hgap := l_width_pos m hm (y - 2)
  have hx : originalZeroSlitStrip m hm (t, y) 0 ∈
      Icc (lLeft m hm (y - 2)) (lRight m hm (y - 2)) := by
    rw [hformula]
    change lLeft m hm (y - 2) ≤ (1 - t) * lLeft m hm (y - 2) +
      t * lRight m hm (y - 2) ∧
      (1 - t) * lLeft m hm (y - 2) + t * lRight m hm (y - 2) ≤ lRight m hm (y - 2)
    constructor <;> nlinarith [ht.1, ht.2]
  have hs := closed_slit_x_mem_twistSlab m hm _ (y - 2) hx
  change -1 ≤ originalZeroSlitStrip m hm (t, y) 0 - (width m + 5) ∧
    originalZeroSlitStrip m hm (t, y) 0 - (width m + 5) ≤ width m - 1
  constructor <;> linarith [hs.1, hs.2]

/-- The SAME actual profile is zero on all active physical-zero port tubes. -/
theorem elevenGraphRibbon_active_height_zero (a : Fin 4) (κ t y : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (hy : |y| ≤ collarHalfWidth m hm)
    (hp : elevenGraphRibbon m hm κ (t, y) ∈ activeTube m hm a) :
    positiveHeight m hm (graphClock m hm (t, y)) = 0 := by
  let p := elevenGraphRibbon m hm κ (t, y)
  let q := frameInverse m hm a (attachingSides a) p
  have hq : q ∈ rawActiveTube m hm a := (mem_activeTube_iff m hm a p).mp hp
  have hroot := rawActiveTube_root_margin m hm a q hq
  have hphase := rootTube_phase_in_box_strip m hm a (q 0, q 1) hroot
  have hclock := graph_clock_mem_box m hm t y ht hy
  have hframe := congrArg (fun w : E3 => w 0)
    (DoubleTwistSeifertGlobalPortSources.frame_frameInverse m hm a (attachingSides a) p)
  have hphaseX : physicalTranslation m (endBox m hm a) 0 +
      endPhaseParameter m hm a (q 0, q 1) = p 0 := by
    change portX m hm a (q 0) + strandSign (attachingSides a) * q 1 = p 0 at hframe
    dsimp [endPhaseParameter, endClock]
    linarith
  have hx : physicalTranslation m (0 : Fin 2) 0 + graphClock m hm (t, y) = p 0 := by
    change physicalTranslation m 0 0 +
      (originalZeroSlitStrip m hm (t, y) 0 - physicalTranslation m 1 0) =
        (physicalTranslation m 0 0 - physicalTranslation m 1 0) + originalZeroSlitStrip m hm (t, y) 0
    ring
  have hbox := physicalBox_unique_on_strip m 0 (endBox m hm a)
    (graphClock m hm (t, y)) (endPhaseParameter m hm a (q 0, q 1))
    hclock hphase (hx.trans hphaseX.symm)
  have he : graphClock m hm (t, y) = endPhaseParameter m hm a (q 0, q 1) := by
    rw [← hbox] at hphaseX
    linarith
  rw [he]
  exact (rootTube_profiles_zero m hm a (q 0, q 1) hroot).2.1

private theorem endpoint_profile_zero (t y : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (hy : |y| ≤ collarHalfWidth m hm) (he : t = 0 ∨ t = 1) :
    positiveHeight m hm (graphClock m hm (t, y)) = 0 := by
  have hB : graphRibbon m hm 1 (t, y) ∈ negativeBowlSet m hm := by
    obtain ⟨p, hp, hpEq⟩ :=
      (graphRibbon_mem_inverseBowl_iff m hm 1 0 t y zero_le_one ht hy).mpr he
    have hzero : positivePortInverse m hm (0, p) = p := by
      simpa only [positivePort_zero] using positivePort_inverse_left m hm 0 p
    change positivePortInverse m hm (0, p) = graphRibbon m hm 1 (t, y) at hpEq
    rw [hzero] at hpEq
    rw [← hpEq]
    exact hp
  have hz : positiveHeight m hm (graphClock m hm (t, y)) ≤ 0 := by
    have h := hB.1
    change 1 * positiveHeight m hm (graphClock m hm (t, y)) ≤ 0 at h
    simpa only [one_mul] using h
  exact le_antisymm hz (positiveHeight_nonneg_le m hm _).1

/-- The literal translated graph meets the WHOLE original inversely moved
Bowl exactly at its two ports, for all real port times and all κ≥0. -/
theorem elevenGraphRibbon_mem_inverseBowl_iff (κ τ t y : ℝ) (hκ : 0 ≤ κ)
    (ht : t ∈ Icc (0 : ℝ) 1) (hy : |y| ≤ collarHalfWidth m hm) :
    elevenGraphRibbon m hm κ (t, y) ∈
        (fun p => positivePortInverse m hm (τ, p)) '' negativeBowlSet m hm ↔
      t = 0 ∨ t = 1 := by
  constructor
  · intro hp
    have he : elevenGraphRibbon m hm κ (t, y) = elevenFlatStrip m hm (t, y) := by
      by_cases hb : positiveHeight m hm (graphClock m hm (t, y)) = 0
      · exact graph_eq_flat_of_profile_zero m hm κ (t, y) hb
      · have hoff : ∀ a : Fin 4, elevenGraphRibbon m hm κ (t, y) ∉ activeTube m hm a := by
          intro a ha
          exact hb (elevenGraphRibbon_active_height_zero m hm a κ t y ht hy ha)
        have hfix : positivePortMap m hm (τ, elevenGraphRibbon m hm κ (t, y)) =
            elevenGraphRibbon m hm κ (t, y) := by
          unfold positivePortMap independentPortMap
          rw [(port_off_active m hm 0 τ _ (hoff 0)).1,
            (port_off_active m hm 1 τ _ (hoff 1)).1,
            (port_off_active m hm 2 τ _ (hoff 2)).1,
            (port_off_active m hm 3 τ _ (hoff 3)).1]
        have hB : elevenGraphRibbon m hm κ (t, y) ∈ negativeBowlSet m hm := by
          rcases hp with ⟨p, hpB, hpEq⟩
          rw [← hfix, ← hpEq, positivePort_inverse_right]
          exact hpB
        have hzle : κ * positiveHeight m hm (graphClock m hm (t, y)) ≤ 0 := by
          simpa [elevenGraphRibbon, graphRibbon, bandTranslation, physicalTranslation] using hB.1
        have hzge : 0 ≤ κ * positiveHeight m hm (graphClock m hm (t, y)) :=
          mul_nonneg hκ (positiveHeight_nonneg_le m hm _).1
        have hz := le_antisymm hzle hzge
        rw [elevenGraphRibbon_formula m hm κ t y hy, elevenFlatStrip_formula m hm t y hy, hz]
    rw [he] at hp
    exact (elevenFlatStrip_mem_inverseBowl_iff m hm τ t y ht hy).mp hp
  · intro he
    rw [graph_eq_flat_of_profile_zero m hm κ (t, y) (endpoint_profile_zero m hm t y ht hy he)]
    exact (elevenFlatStrip_mem_inverseBowl_iff m hm τ t y ht hy).mpr he

end KnotHolonomy.ProofExecution20261018.Task0302.ElevenGraphBowlSeparation
