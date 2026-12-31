import KnotHolonomy.ProofExecution20261018.Task0302ActualFoldStraightening

/-!
# The actual slit separates from the whole inversely moved Bowl

The conclusion concerns the whole original Bowl, not only its two closed port
collars. The proof uses the forward image of the actual G1 slit: on any active
port it has raw r <= 0 and z = 0, so the original clockwise bounded rotation and
swapped shear give nonnegative height. Height zero forces the point to be fixed.
The G1 intersection theorem then applies to the original Bowl. No invariance or
height preservation of the whole inversely moved Bowl is assumed.

This establishes global separation for the reference strip. A regular annulus
with the required framing and a class-zero deformation remain separate.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

namespace KnotHolonomy.ProofExecution20261018.Task0302.SlitWholeBowlSeparation

open KnotHolonomy.Geometry KnotHolonomy.Family
open SmoothTwistBox DoubleTwistLayout DoubleTwistCrossingIndex
open DoubleTwistSeifertOuterPlanarCarrier
open DoubleTwistSeifertCarrierEndTrimming
open DoubleTwistSeifertNegativeBowl
open DoubleTwistSeifertPositivePortMotion
open DoubleTwistSeifertGlobalPortSources (portGraph portX portY frame frameInverse)
open BowlSlitBinding ActualFoldStraightening

abbrev E3 := Fin 3 → ℝ

variable (m : ℕ) (hm : 0 < m)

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

/-- This is decoded from the actual five-cell slit and actual active tube. -/
private theorem slit_active_radial_nonpos (a : Fin 4) (t y : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (hy : |y| ≤ collarHalfWidth m hm)
    (hp : originalZeroSlitStrip m hm (t, y) ∈ activeTube m hm a) :
    frameInverse m hm a (attachingSides a) (originalZeroSlitStrip m hm (t, y)) 1 ≤ 0 := by
  let p := originalZeroSlitStrip m hm (t, y)
  have hySlit := hy.trans (collarHalfWidth_le_slit m hm)
  have hform := originalZeroSlitStrip_formula m hm t y hySlit
  have hY : p 1 = y - 2 := by rw [show p = _ from hform]; rfl
  have hLR : 0 ≤ lRight m hm (y - 2) - lLeft m hm (y - 2) :=
    (l_width_pos m hm (y - 2)).le
  have hL : lLeft m hm (y - 2) ≤ p 0 := by
    rw [show p = _ from hform]
    change lLeft m hm (y - 2) ≤ (1 - t) * lLeft m hm (y - 2) + t * lRight m hm (y - 2)
    nlinarith [mul_nonneg ht.1 hLR]
  have hU : p 0 ≤ lRight m hm (y - 2) := by
    rw [show p = _ from hform]
    change (1 - t) * lLeft m hm (y - 2) + t * lRight m hm (y - 2) ≤ lRight m hm (y - 2)
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) hLR]
  have hax : |p 1 - portY m hm a| < 7 * endRadius m hm a / 4 :=
    lt_of_le_of_lt (abs_le.mpr hp.1) (axialSupportRadius_lt_sevenQuarter m hm a)
  have hyhalf : |y| ≤ (1 : ℝ) / 2 := hySlit.trans (min_le_left _ _)
  have hyfirst := hy.trans (collarHalfWidth_le_first m hm)
  have hylast := hy.trans (collarHalfWidth_le_last m hm)
  have hfirst := physical1_first_portGraph m hm y
    (by linarith [endRadius_pos m hm (firstCapIndex (1 : Fin 2))])
  have hlast := physical1_last_portGraph m hm y
    (by linarith [endRadius_pos m hm (lastCapIndex (1 : Fin 2))])
  change strandSign (attachingSides a) * (p 0 - portX m hm a (p 1 - portY m hm a)) ≤ 0
  fin_cases a
  · have hx : portX m hm 0 y = lRight m hm (y - 2) := by
      simpa [lastCapIndex, portGraph] using congrFun hlast 0
    have hcy : p 1 - portY m hm 0 = y := by rw [hY, portY_vector]; norm_num
    change strandSign (attachingSides 0) * (p 0 - portX m hm 0 (p 1 - portY m hm 0)) ≤ 0
    rw [hcy, hx]
    norm_num [attachingSides, strandSign]
    linarith
  · have ha := abs_lt.mp hax
    rw [hY, portY_vector] at ha
    norm_num at ha
    exfalso
    linarith [ha.1, endRadius_upper m hm 1, (abs_le.mp hyhalf).2]
  · have hx : portX m hm 2 y = lLeft m hm (y - 2) := by
      simpa [firstCapIndex, portGraph] using congrFun hfirst 0
    have hcy : p 1 - portY m hm 2 = y := by rw [hY, portY_vector]; norm_num
    change strandSign (attachingSides 2) * (p 0 - portX m hm 2 (p 1 - portY m hm 2)) ≤ 0
    rw [hcy, hx]
    norm_num [attachingSides, strandSign]
    linarith
  · have ha := abs_lt.mp hax
    rw [hY, portY_vector] at ha
    norm_num at ha
    exfalso
    linarith [ha.1, endRadius_upper m hm 3, (abs_le.mp hyhalf).2]

private theorem slit_forward_height (τ t y : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (hy : |y| ≤ collarHalfWidth m hm) :
    0 ≤ positivePortMap m hm (τ, originalZeroSlitStrip m hm (t, y)) 2 ∧
      (positivePortMap m hm (τ, originalZeroSlitStrip m hm (t, y)) 2 = 0 →
        positivePortMap m hm (τ, originalZeroSlitStrip m hm (t, y)) = originalZeroSlitStrip m hm (t, y)) := by
  let p := originalZeroSlitStrip m hm (t, y)
  have hz : p 2 = 0 := by
    rw [show p = _ from originalZeroSlitStrip_formula m hm t y (hy.trans (collarHalfWidth_le_slit m hm))]
    rfl
  by_cases h : ∃ a : Fin 4, p ∈ activeTube m hm a
  · obtain ⟨a, ha⟩ := h
    have hr := slit_active_radial_nonpos m hm a t y ht hy ha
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

private theorem slit_forward_mem_bowl_iff (τ t y : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (hy : |y| ≤ collarHalfWidth m hm) :
    positivePortMap m hm (τ, originalZeroSlitStrip m hm (t, y)) ∈ negativeBowlSet m hm ↔ t = 0 ∨ t = 1 := by
  have hySlit := hy.trans (collarHalfWidth_le_slit m hm)
  constructor
  · intro hb
    have hz := slit_forward_height m hm τ t y ht hy
    have he := hz.2 (le_antisymm hb.1 hz.1)
    rw [he] at hb
    exact (originalZeroSlitStrip_mem_negativeBowl_iff m hm t y ht hySlit).mp hb
  · rintro (rfl | rfl)
    · rw [(originalZeroSlitStrip_endpoints m hm y).1]
      rw [positivePort_axis_fixed_closed m hm _ τ y (by
        change |y| ≤ 3 * endRadius m hm (firstCapIndex (1 : Fin 2)) / 2
        have hY := hy.trans (collarHalfWidth_le_first m hm)
        linarith [endRadius_pos m hm (firstCapIndex (1 : Fin 2))])]
      simpa only [(originalZeroSlitStrip_endpoints m hm y).1] using
        (originalZeroSlitStrip_endpoints_mem_negativeBowl m hm y hySlit).1
    · rw [(originalZeroSlitStrip_endpoints m hm y).2]
      rw [positivePort_axis_fixed_closed m hm _ τ y (by
        change |y| ≤ 3 * endRadius m hm (lastCapIndex (1 : Fin 2)) / 2
        have hY := hy.trans (collarHalfWidth_le_last m hm)
        linarith [endRadius_pos m hm (lastCapIndex (1 : Fin 2))])]
      simpa only [(originalZeroSlitStrip_endpoints m hm y).2] using
        (originalZeroSlitStrip_endpoints_mem_negativeBowl m hm y hySlit).2

/-- The whole inversely moved Bowl meets the actual closed slit strip only at its two ends.
The quantifier is over every real time of the original supported port movie. -/
theorem originalZeroSlitStrip_mem_inverseBowl_iff (τ t y : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (hy : |y| ≤ collarHalfWidth m hm) :
    originalZeroSlitStrip m hm (t, y) ∈
        (fun p => positivePortInverse m hm (τ, p)) '' negativeBowlSet m hm ↔
      t = 0 ∨ t = 1 := by
  constructor
  · rintro ⟨p, hp, he⟩
    apply (slit_forward_mem_bowl_iff m hm τ t y ht hy).mp
    rw [← he, positivePort_inverse_right]
    exact hp
  · intro htEnd
    exact ⟨positivePortMap m hm (τ, originalZeroSlitStrip m hm (t, y)),
      (slit_forward_mem_bowl_iff m hm τ t y ht hy).mpr htEnd,
      positivePort_inverse_left m hm τ _⟩

end KnotHolonomy.ProofExecution20261018.Task0302.SlitWholeBowlSeparation
