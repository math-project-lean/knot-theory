import KnotHolonomy.ProofExecution20261018.Task0302ShearRemovedCore
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! The actual full closed port-1 cap collar after the accepted shear removal.
The first original generated normal is kept at raw time -epsilon. This proves
only collar avoidance and its actual final Gauss-map consumer, not coverage
of the whole boundary, a finite fibre, a degree, or any original Gauss integer. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
open scoped ContDiff
namespace KnotHolonomy.ProofExecution20261018.Task0302.Cap1Collar
open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap TargetSeifertPairing IntegralHurewiczSphere2
open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine DoubleTwistSeifertPositiveBandSurface DoubleTwistSeifertNegativeBowl
open DoubleTwistSeifertGlobalPortSources DoubleTwistSeifertCarrierEndTrimming
open DoubleTwistSeifertOuterPlanarCarrier SmoothTwistBox DoubleTwistCrossingIndex
open BowlConnector StemRemoval BoundaryGauss CapShearRemoval ShearRemovedCore
variable (m : ℕ) (hm : 0 < m)

private theorem endClock_one_deriv_zero : deriv (endClock m hm 1) 0 = 0 := by
  have he : (fun y : ℝ => endClock m hm 1 (-y)) = endClock m hm 1 := by
    funext y
    rw [endClock_formula, endClock_formula, capGap_even]
  have hd : deriv (endClock m hm 1) 0 = -deriv (endClock m hm 1) 0 := by
    calc
      _ = deriv (fun y : ℝ => endClock m hm 1 (-y)) 0 := by rw [he]
      _ = _ := by simpa only [neg_zero] using deriv_comp_neg (endClock m hm 1) (0 : ℝ)
  linarith

private theorem cap_vertical_bound : ∃ C : ℝ, 0 ≤ C ∧
    ∀ y ∈ Icc (-3 * endRadius m hm 1 / 2) (3 * endRadius m hm 1 / 2),
      |deriv (endClock m hm 1) y / Real.sqrt (1 + (deriv (endClock m hm 1) y)^2)| ≤ C * |y| := by
  let d := deriv (endClock m hm 1)
  let f := fun y : ℝ => d y / Real.sqrt (1 + (d y)^2)
  let K := Icc (-3 * endRadius m hm 1 / 2) (3 * endRadius m hm 1 / 2)
  have hd : ContDiff ℝ ∞ d := (contDiff_infty_iff_deriv.mp (endClock_smooth m hm 1)).2
  have hp (y : ℝ) : 0 < 1 + (d y)^2 := by positivity
  have hr : ContDiff ℝ ∞ (fun y => 1 + (d y)^2) := contDiff_const.add (hd.pow 2)
  have hs : ContDiff ℝ ∞ (fun y => Real.sqrt (1 + (d y)^2)) :=
    hr.sqrt (fun y => (hp y).ne')
  have hf : ContDiff ℝ ∞ f := hd.div hs (fun y => (Real.sqrt_pos.mpr (hp y)).ne')
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hfd : Differentiable ℝ f := hf.differentiable (by simp)
  have hf0 : f 0 = 0 := by simp [f, d, endClock_one_deriv_zero m hm]
  have hK : IsCompact K := isCompact_Icc
  have h0 : (0 : ℝ) ∈ K := by
    constructor <;> linarith [endRadius_pos m hm (1 : Fin 4)]
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf1.continuous_deriv_one.continuousOn
  refine ⟨C, le_trans (norm_nonneg _) (hC 0 h0), ?_⟩
  intro y hy
  have hMVT := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x (_hx : x ∈ K) => hfd x) hC (convex_Icc _ _) h0 hy
  simpa only [Real.norm_eq_abs, hf0, sub_zero] using hMVT

private theorem cap_raw_coordinates (ε y : ℝ)
    (hy : y ∈ Icc (-3 * endRadius m hm 1 / 2) (3 * endRadius m hm 1 / 2)) :
    rawNormalOffset m hm (-ε)
        (bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm 1 y))) =
      ![portX m hm 1 y - ε / Real.sqrt (1 + (deriv (endClock m hm 1) y)^2),
        y + ε * (deriv (endClock m hm 1) y / Real.sqrt (1 + (deriv (endClock m hm 1) y)^2)), 0] := by
  have hY : portY m hm 1 = 0 := by
    change physicalTranslation m (endBox m hm 1) 1 = 0
    rw [endBox_eq_vector]
    norm_num [physicalTranslation]
  have hb : (bowlBoundaryCircle m hm (portSource m hm 1 y) :
      DoubleTwistSeifertPositiveBandSurface.Space) = ![portX m hm 1 y, y, 0] := by
    rw [bowlBoundaryCircle_port_axis m hm 1 y hy, ← portGraph_fold_axis]
    simp only [portGraph, hY, zero_add]
  have hn : positiveUnitNormal m hm
      (bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm 1 y))) =
      normalized3 ![1, -deriv (endClock m hm 1) y, 0] := by
    change positiveUnitNormalAmbient m hm
      (bowlBoundaryCircle m hm (portSource m hm 1 y) : DoubleTwistSeifertPositiveBandSurface.Space) = _
    rw [positiveUnitNormalAmbient_eq_bowl m hm _
      (bowlBoundaryCircle m hm (portSource m hm 1 y)).property,
      bowlOrientedNormalAmbient, bowlGeneratedOrientationSign_eq_one, one_smul,
      bowlBoundaryCircle_port_axis m hm 1 y hy, bowlNormalAmbient_port_axis m hm 1 y hy]
    norm_num [insideSign, attachingSides, strandSign]
  have hd : dot3 (![1, -deriv (endClock m hm 1) y, 0] :
      DoubleTwistSeifertPositiveBandSurface.Space) ![1, -deriv (endClock m hm 1) y, 0] =
      1 + (deriv (endClock m hm 1) y)^2 := by
    simp [dot3, Fin.sum_univ_succ, pow_two]
  change (bowlBoundaryCircle m hm (portSource m hm 1 y) :
    DoubleTwistSeifertPositiveBandSurface.Space) + (-ε) • positiveUnitNormal m hm
      (bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm 1 y))) = _
  rw [hb, hn, normalized3, hd]
  ext i
  fin_cases i <;> simp [div_eq_mul_inv] <;> ring <;> simp

/-- A single positive bound works on the full closed actual cap and the entire
original physical core0. No admissible-epsilon hypothesis is needed here. -/
theorem exists_cap1_collar_avoid : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ ε ∈ Ioo 0 δ, ∀ y ∈ Icc (-3 * endRadius m hm 1 / 2) (3 * endRadius m hm 1 / 2),
      ∀ t : unitInterval,
        let D := r3ToE3 (capShearRemoval m hm 1
            (physicalCorePath m hm 0 t : DoubleTwistSeifertPositiveBandSurface.Space)) -
          r3ToE3 (rawNormalOffset m hm (-ε)
            (bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm 1 y))))
        D ≠ 0 ∧ ‖D‖⁻¹ • D ≠ r3ToE3 ![0, 0, 1] := by
  obtain ⟨C, hC, hbound⟩ := cap_vertical_bound m hm
  have hCp : 0 < C + 1 := by linarith
  refine ⟨min 1 (1 / (C + 1)), lt_min (by norm_num) (one_div_pos.mpr hCp), min_le_left _ _, ?_⟩
  intro ε hε y hy t
  let D := r3ToE3 (capShearRemoval m hm 1
      (physicalCorePath m hm 0 t : DoubleTwistSeifertPositiveBandSurface.Space)) -
    r3ToE3 (rawNormalOffset m hm (-ε)
      (bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm 1 y))))
  change D ≠ 0 ∧ ‖D‖⁻¹ • D ≠ r3ToE3 ![0, 0, 1]
  have hraw := cap_raw_coordinates m hm ε y hy
  have hcore := shearRemoved_physicalCore0_halfplane m hm t
  have hD1 : D 1 = -(y + ε * (deriv (endClock m hm 1) y /
      Real.sqrt (1 + (deriv (endClock m hm 1) y)^2))) := by
    change capShearRemoval m hm 1
      (physicalCorePath m hm 0 t : DoubleTwistSeifertPositiveBandSurface.Space) 1 - _ = _
    rw [hcore.2.1, hraw]
    simp
  have hD0 : D 0 = capShearRemoval m hm 1
      (physicalCorePath m hm 0 t : DoubleTwistSeifertPositiveBandSurface.Space) 0 -
      (portX m hm 1 y - ε / Real.sqrt (1 + (deriv (endClock m hm 1) y)^2)) := by
    change capShearRemoval m hm 1
      (physicalCorePath m hm 0 t : DoubleTwistSeifertPositiveBandSurface.Space) 0 - _ = _
    rw [hraw]
    rfl
  have hpos : D 1 = 0 → 0 < D 0 := by
    intro hz
    have hyraw : y + ε * (deriv (endClock m hm 1) y /
        Real.sqrt (1 + (deriv (endClock m hm 1) y)^2)) = 0 := by
      rw [hD1] at hz
      linarith
    have hεC : ε * C < 1 := by
      have hh : ε * (C + 1) < 1 :=
        (lt_div_iff₀ hCp).mp (lt_of_lt_of_le hε.2 (min_le_right _ _))
      nlinarith [hε.1]
    have hid : y = -ε * (deriv (endClock m hm 1) y /
        Real.sqrt (1 + (deriv (endClock m hm 1) y)^2)) := by linarith
    have habs : |y| ≤ (ε * C) * |y| := by
      calc
        |y| = ε * |deriv (endClock m hm 1) y /
            Real.sqrt (1 + (deriv (endClock m hm 1) y)^2)| := by
          conv_lhs => rw [hid]
          rw [abs_mul, abs_neg, abs_of_pos hε.1]
        _ ≤ ε * (C * |y|) := mul_le_mul_of_nonneg_left (hbound y hy) hε.1.le
        _ = (ε * C) * |y| := by ring
    have hy0 : y = 0 := by
      by_contra hyne
      have hyabs : 0 < |y| := abs_pos.mpr hyne
      have hlt : (ε * C) * |y| < 1 * |y| := mul_lt_mul_of_pos_right hεC hyabs
      exact not_lt_of_ge habs (by simpa only [one_mul] using hlt)
    rw [hD0, hy0, endClock_one_deriv_zero m hm]
    norm_num
    linarith [hcore.1, hε.1]
  have hne : D ≠ 0 := by
    intro hz
    have h1 : D 1 = 0 := by rw [hz]; rfl
    have h0 : D 0 = 0 := by rw [hz]; rfl
    linarith [hpos h1]
  refine ⟨hne, ?_⟩
  intro he
  have hs : ‖D‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hne)
  have h1 : ‖D‖⁻¹ * D 1 = 0 := by
    have hh := congrArg (fun v : TargetLinkingGaussMap.E3 => v 1) he
    simpa using hh
  have h0 : ‖D‖⁻¹ * D 0 = 0 := by
    have hh := congrArg (fun v : TargetLinkingGaussMap.E3 => v 0) he
    simpa using hh
  have hd1 : D 1 = 0 := (mul_eq_zero.mp h1).resolve_left hs
  have hd0 : D 0 = 0 := (mul_eq_zero.mp h0).resolve_left hs
  linarith [hpos hd1]

/-- The same cap estimate applies to the actual final shear-removed Gauss map
at its original clocks. The first identity describes only this cap region. -/
theorem exists_cap1_collar_actualGauss_avoid :
    ∃ δ : ℝ, ∃ hδ : δ ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm),
      ∃ hδle : δ ≤ 1, ∀ ε (hε : ε ∈ Ioo 0 δ) (s t : unitInterval) (y : ℝ),
        y ∈ Icc (-3 * endRadius m hm 1 / 2) (3 * endRadius m hm 1 / 2) →
        boundaryCoreLoop m hm (Fin.rev (0 : Fin 2)) s =
          bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm 1 y)) →
        (t : ℝ) ∈ Ioo (1 / 2) (3 / 4) →
        (capShearGaussMap m hm ε ⟨hε.1, lt_trans hε.2 hδ.2⟩
          (le_trans hε.2.le hδle) 1 (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle)) :
          TargetLinkingGaussMap.E3) ≠ r3ToE3 ![0, 0, 1] := by
  obtain ⟨δcap, hcap, hcaple, havoid⟩ := exists_cap1_collar_avoid m hm
  let δ := min (PortCoordinate.smallGaussSize m hm) δcap
  have hsmall := PortCoordinate.smallGaussSize_admissible_and_le_one m hm
  have hδ : δ ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm) :=
    ⟨lt_min hsmall.1.1 hcap, lt_of_le_of_lt (min_le_left _ _) hsmall.1.2⟩
  have hδle : δ ≤ 1 := le_trans (min_le_left _ _) hsmall.2
  refine ⟨δ, hδ, hδle, ?_⟩
  intro ε hε s t y hy hs ht
  let u : unitInterval := ⟨4 * (t : ℝ) - 2, by constructor <;> linarith [ht.1, ht.2]⟩
  have hεcap : ε ∈ Ioo 0 δcap := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩
  have hd : capShearDifference m hm ε
      (1, (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle))) =
      r3ToE3 (capShearRemoval m hm 1
        (physicalCorePath m hm 0 u : DoubleTwistSeifertPositiveBandSurface.Space)) -
      r3ToE3 (rawNormalOffset m hm (-ε)
        (bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm 1 y)))) := by
    change r3ToE3 (capShearRemoval m hm 1
      (closedLoopMap (boundaryCoreLoop m hm 0) ((t : ℝ) : LoopCircle) :
        DoubleTwistSeifertPositiveBandSurface.Space)) -
      r3ToE3 (rawNormalOffset m hm (-ε)
        (closedLoopMap (boundaryCoreLoop m hm (Fin.rev (0 : Fin 2))) ((s : ℝ) : LoopCircle))) = _
    rw [closedLoopMap_apply, closedLoopMap_apply, hs, boundaryCoreLoop_coreClock m hm 0 t ht]
  change ‖capShearDifference m hm ε
      (1, (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle)))‖⁻¹ •
    capShearDifference m hm ε (1, (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle))) ≠ _
  rw [hd]
  exact (havoid ε hεcap y hy u).2

#check exists_cap1_collar_avoid
#check exists_cap1_collar_actualGauss_avoid
#print axioms exists_cap1_collar_avoid
#print axioms exists_cap1_collar_actualGauss_avoid
#print exists_cap1_collar_actualGauss_avoid
end KnotHolonomy.ProofExecution20261018.Task0302.Cap1Collar
