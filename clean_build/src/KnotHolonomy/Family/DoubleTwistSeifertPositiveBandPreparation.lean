import KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl
import KnotHolonomy.Family.DoubleTwistSeifertBoundaryHeightTrack
import KnotHolonomy.Geometry.SupportedGraphShear
import KnotHolonomy.Unknotting.DiagramEquivalence.ChartDiffeotopy

/-! Actual positive height preparation of the SAME original double-twist clock.
All family data are constructed from m>0 and the immutable geometry. This module
is not the four-port motion, whole banded surface, genus or Seifert pairing. -/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option maxHeartbeats 200000
namespace KnotHolonomy.Family.DoubleTwistSeifertPositiveBandPreparation
open SmoothTwistBox DoubleTwistLayout DoubleTwistCurve DoubleTwistCrossingIndex
open DoubleTwistSeifertPermutation DoubleTwistSeifertSourcePieces DoubleTwistSeifertLensFilling
open DoubleTwistSeifertBandLocalGeometry DoubleTwistSeifertCarrierEndTrimming
open DoubleTwistSeifertOuterPlanarCarrier DoubleTwistProjection TwistCrossings
open KnotHolonomy.Geometry OrientedCrossingSmoothing OrientedSmoothingClockOrder
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.DiagramEquivalence

abbrev Space := Fin 3 → ℝ
abbrev E2 := KnotHolonomy.Dots.SharedGeometry.E2
abbrev PairPlane := ℝ × ℝ

def heightLevel (m : ℕ) (hm : 0<m) : ℝ := DoubleTwistSeifertBoundaryHeightTrack.highLevel m hm

theorem heightLevel_pos (m : ℕ) (hm : 0<m) : 0<heightLevel m hm :=
  DoubleTwistSeifertBoundaryHeightTrack.highLevel_pos m hm

theorem heightLevel_gt_three (m : ℕ) (hm : 0<m) : 3<heightLevel m hm :=
  (DoubleTwistSeifertDiskComplementCoordinates.highHeight_bounds m hm attachingSides).1

theorem footprintGap_le_small (m : ℕ) (hm : 0<m) : footprintGap m hm≤1/128 := by
  have hg:=footprintGap_le_firstRadius_half m hm
  have hr:=targetRadius_le m (zeroHalf m hm)
  change firstRadius m hm≤1/64 at hr
  linarith

private theorem threshold_first_range (m : ℕ) (hm : 0<m) :
    splitThreshold m hm∈Icc (0:ℝ) (4*targetRadius m (zeroHalf m hm)) := by
  change 0≤splitThreshold m hm ∧splitThreshold m hm≤4*firstRadius m hm
  constructor
  · exact (splitThreshold_pos m hm).le
  · linarith [splitThreshold_le_gap m hm,footprintGap_le_firstRadius_half m hm,firstRadius_pos m hm]

private theorem threshold_last_range (m : ℕ) (hm : 0<m) :
    splitThreshold m hm∈Icc (0:ℝ) (4*targetRadius m (lastHalf m hm)) := by
  change 0≤splitThreshold m hm ∧splitThreshold m hm≤4*lastRadius m hm
  constructor
  · exact (splitThreshold_pos m hm).le
  · linarith [splitThreshold_le_gap m hm,footprintGap_le_lastRadius_half m hm,lastRadius_pos m hm]

private theorem gap_first_range (m : ℕ) (hm : 0<m) :
    footprintGap m hm/2∈Icc (0:ℝ) (4*targetRadius m (zeroHalf m hm)) := by
  change 0≤footprintGap m hm/2 ∧footprintGap m hm/2≤4*firstRadius m hm
  constructor <;> linarith [footprintGap_pos m hm,footprintGap_le_firstRadius_half m hm,firstRadius_pos m hm]

private theorem gap_last_range (m : ℕ) (hm : 0<m) :
    footprintGap m hm/2∈Icc (0:ℝ) (4*targetRadius m (lastHalf m hm)) := by
  change 0≤footprintGap m hm/2 ∧footprintGap m hm/2≤4*lastRadius m hm
  constructor <;> linarith [footprintGap_pos m hm,footprintGap_le_lastRadius_half m hm,lastRadius_pos m hm]

def leftPlateauClock (m : ℕ) (hm : 0<m) : ℝ := actualInverse m (zeroHalf m hm) (splitThreshold m hm)
def rightPlateauClock (m : ℕ) (hm : 0<m) : ℝ := actualInverse m (lastHalf m hm) (splitThreshold m hm)

theorem leftPlateauClock_true (m : ℕ) (hm : 0<m) :
    leftPlateauClock m hm=firstInverse (splitThreshold m hm) :=
  (firstInverse_eq_actualInverse m hm _ (threshold_first_range m hm)).symm

theorem rightPlateauClock_true (m : ℕ) (hm : 0<m) :
    rightPlateauClock m hm=lastInverse m (splitThreshold m hm) :=
  (lastInverse_eq_actualInverse m hm _ (threshold_last_range m hm)).symm

theorem firstGapClock_true (m : ℕ) (hm : 0<m) :
    firstGapClock m hm=firstInverse (footprintGap m hm/2) :=
  (firstInverse_eq_actualInverse m hm _ (gap_first_range m hm)).symm

theorem lastGapClock_true (m : ℕ) (hm : 0<m) :
    lastGapClock m hm=lastInverse m (footprintGap m hm/2) :=
  (lastInverse_eq_actualInverse m hm _ (gap_last_range m hm)).symm

theorem leftPlateauClock_bounds (m : ℕ) (hm : 0<m) :
    0<leftPlateauClock m hm ∧leftPlateauClock m hm<firstClock m hm := by
  have h:=firstInverse_interior (splitThreshold m hm)
    ⟨splitThreshold_pos m hm,lt_of_le_of_lt (splitThreshold_le_quarter m hm) (by norm_num)⟩
  rw [leftPlateauClock_true,firstClock_eq]
  exact h

theorem rightPlateauClock_bounds (m : ℕ) (hm : 0<m) :
    lastClock m hm<rightPlateauClock m hm ∧rightPlateauClock m hm<2*(m:ℝ) := by
  have h:=leftPlateauClock_bounds m hm
  rw [leftPlateauClock_true,firstClock_eq] at h
  rw [rightPlateauClock_true,lastClock_eq,lastInverse]
  constructor <;> linarith [h.1,h.2]

theorem positiveClock_order (m : ℕ) (hm : 0<m) :
    firstGapClock m hm<leftPlateauClock m hm ∧
      leftPlateauClock m hm<firstClock m hm ∧
      firstClock m hm<lastClock m hm ∧
      lastClock m hm<rightPlateauClock m hm ∧
      rightPlateauClock m hm<lastGapClock m hm := by
  have hd:splitThreshold m hm<footprintGap m hm/2:=by
    linarith [splitThreshold_le_gap m hm,footprintGap_pos m hm]
  have hδ:splitThreshold m hm∈Icc (0:ℝ) 1:=
    ⟨(splitThreshold_pos m hm).le,(splitThreshold_le_quarter m hm).trans (by norm_num)⟩
  have hg:footprintGap m hm/2∈Icc (0:ℝ) 1:=by
    constructor <;> linarith [footprintGap_pos m hm,footprintGap_le_small m hm]
  refine ⟨?_,(leftPlateauClock_bounds m hm).2,firstClock_lt_lastClock m hm,
    (rightPlateauClock_bounds m hm).1,?_⟩
  · rw [firstGapClock_true,leftPlateauClock_true]
    exact firstInverse_strictAntiOn hδ hg hd
  · rw [rightPlateauClock_true,lastGapClock_true]
    exact lastInverse_strictMonoOn m hδ hg hd

def positiveHeight (m : ℕ) (hm : 0<m) (s : ℝ) : ℝ :=
  heightLevel m hm*Real.smoothTransition ((s-firstGapClock m hm)/(leftPlateauClock m hm-firstGapClock m hm))*
    Real.smoothTransition ((lastGapClock m hm-s)/(lastGapClock m hm-rightPlateauClock m hm))

theorem positiveHeight_smooth (m : ℕ) (hm : 0<m) : ContDiff ℝ ∞ (positiveHeight m hm) := by
  unfold positiveHeight
  fun_prop

theorem positiveHeight_nonneg_le (m : ℕ) (hm : 0<m) (s : ℝ) :
    positiveHeight m hm s∈Icc 0 (heightLevel m hm) := by
  have hH:0≤heightLevel m hm:=(heightLevel_pos m hm).le
  have hL0:=Real.smoothTransition.nonneg ((s-firstGapClock m hm)/(leftPlateauClock m hm-firstGapClock m hm))
  have hR0:=Real.smoothTransition.nonneg ((lastGapClock m hm-s)/(lastGapClock m hm-rightPlateauClock m hm))
  have hL1:=Real.smoothTransition.le_one ((s-firstGapClock m hm)/(leftPlateauClock m hm-firstGapClock m hm))
  have hR1:=Real.smoothTransition.le_one ((lastGapClock m hm-s)/(lastGapClock m hm-rightPlateauClock m hm))
  exact ⟨mul_nonneg (mul_nonneg hH hL0) hR0,
    (mul_le_of_le_one_right (mul_nonneg hH hL0) hR1).trans (mul_le_of_le_one_right hH hL1)⟩

theorem positiveHeight_zero_left (m : ℕ) (hm : 0<m) (s : ℝ)
    (hs : s≤firstGapClock m hm) : positiveHeight m hm s=0 := by
  have hL:=Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (sub_pos.mpr (positiveClock_order m hm).1).le)
  rw [positiveHeight,hL]
  ring

theorem positiveHeight_zero_right (m : ℕ) (hm : 0<m) (s : ℝ)
    (hs : lastGapClock m hm≤s) : positiveHeight m hm s=0 := by
  have hR:=Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (sub_pos.mpr (positiveClock_order m hm).2.2.2.2).le)
  rw [positiveHeight,hR]
  ring

theorem positiveHeight_eq_level (m : ℕ) (hm : 0<m) (s : ℝ)
    (hs : s∈Icc (leftPlateauClock m hm) (rightPlateauClock m hm)) :
    positiveHeight m hm s=heightLevel m hm := by
  have hL:1≤(s-firstGapClock m hm)/(leftPlateauClock m hm-firstGapClock m hm):=
    (le_div_iff₀ (sub_pos.mpr (positiveClock_order m hm).1)).mpr (by linarith [hs.1])
  have hR:1≤(lastGapClock m hm-s)/(lastGapClock m hm-rightPlateauClock m hm):=
    (le_div_iff₀ (sub_pos.mpr (positiveClock_order m hm).2.2.2.2)).mpr (by linarith [hs.2])
  rw [positiveHeight,Real.smoothTransition.one_of_one_le hL,Real.smoothTransition.one_of_one_le hR]
  ring

theorem positiveHeight_core (m : ℕ) (hm : 0<m) (s : ℝ)
    (hs : s∈Icc (firstClock m hm) (lastClock m hm)) : positiveHeight m hm s=heightLevel m hm :=
  positiveHeight_eq_level m hm s ⟨(leftPlateauClock_bounds m hm).2.le.trans hs.1,
    hs.2.trans (rightPlateauClock_bounds m hm).1.le⟩

theorem small_cosine_clock (m : ℕ) (hm : 0<m) (s : ℝ)
    (hs : s∈Icc (0:ℝ) (2*(m:ℝ))) (hc : |cosineCoordinate m s|≤splitThreshold m hm) :
    s∈Icc (leftPlateauClock m hm) (rightPlateauClock m hm) := by
  have hδ:splitThreshold m hm∈Icc (0:ℝ) 1:=
    ⟨(splitThreshold_pos m hm).le,(splitThreshold_le_quarter m hm).trans (by norm_num)⟩
  constructor
  · by_contra hn
    have hl:s<leftPlateauClock m hm:=lt_of_not_ge hn
    have hsin:s∈Icc (0:ℝ) 1:=⟨hs.1,by linarith [(leftPlateauClock_bounds m hm).2,firstClock_eq m hm]⟩
    have hpin:leftPlateauClock m hm∈Icc (0:ℝ) 1:=by
      constructor <;> linarith [(leftPlateauClock_bounds m hm).1,(leftPlateauClock_bounds m hm).2,firstClock_eq m hm]
    have hlt:=halfCos_strictAntiOn hsin hpin hl
    rw [leftPlateauClock_true,halfCos_firstInverse _ hδ] at hlt
    rw [cosine_firstCell m hm s hsin] at hc
    linarith [le_abs_self (halfCos s)]
  · by_contra hn
    have hr:rightPlateauClock m hm<s:=lt_of_not_ge hn
    have hsin:s∈Icc (2*(m:ℝ)-1) (2*(m:ℝ)):=⟨by linarith [(rightPlateauClock_bounds m hm).1,lastClock_eq m hm],hs.2⟩
    have htin:2*(m:ℝ)-s∈Icc (0:ℝ) 1:=⟨by linarith [hs.2],by linarith [hsin.1]⟩
    have hpin:2*(m:ℝ)-rightPlateauClock m hm∈Icc (0:ℝ) 1:=by
      constructor <;> linarith [(rightPlateauClock_bounds m hm).1,(rightPlateauClock_bounds m hm).2,lastClock_eq m hm]
    have hlt:=halfCos_strictAntiOn htin hpin (by linarith)
    rw [rightPlateauClock_true,lastInverse,show 2*(m:ℝ)-(2*(m:ℝ)-firstInverse (splitThreshold m hm))=firstInverse (splitThreshold m hm) by ring,
      halfCos_firstInverse _ hδ] at hlt
    rw [cosine_lastCell m hm s hsin] at hc
    linarith [le_abs_self (halfCos (2*(m:ℝ)-s))]

theorem positiveHeight_beta_support (m : ℕ) (hm : 0<m) (s : ℝ)
    (hs : s∈tsupport (splitBeta m hm)) : positiveHeight m hm s=heightLevel m hm := by
  have hb:=splitBeta_tsupport m hm hs
  exact positiveHeight_eq_level m hm s (small_cosine_clock m hm s
    (splitBeta_tsupport_clock_bounds m hm hs) hb)

theorem positiveHeight_beta_ne_zero (m : ℕ) (hm : 0<m) (s : ℝ)
    (hs : splitBeta m hm s≠0) : positiveHeight m hm s=heightLevel m hm :=
  positiveHeight_beta_support m hm s (subset_tsupport _ hs)

def heightDelta (m : ℕ) (hm : 0<m) (s : ℝ) : ℝ :=
  positiveHeight m hm s-carrierHeight m hm (heightLevel m hm) s

theorem heightDelta_smooth (m : ℕ) (hm : 0<m) : ContDiff ℝ ∞ (heightDelta m hm) :=
  (positiveHeight_smooth m hm).sub (carrierHeight_smooth m hm _)

theorem heightDelta_abs_le (m : ℕ) (hm : 0<m) (s : ℝ) : |heightDelta m hm s|≤heightLevel m hm := by
  have hP:=positiveHeight_nonneg_le m hm s
  have hB:=carrierHeight_nonneg_le m hm (heightLevel m hm) (heightLevel_pos m hm).le s
  rw [abs_le]
  dsimp [heightDelta]
  constructor <;> linarith [hP.1,hP.2,hB.1,hB.2]

theorem heightDelta_core (m : ℕ) (hm : 0<m) (s : ℝ)
    (hs : s∈Icc (firstClock m hm) (lastClock m hm)) : heightDelta m hm s=0 := by
  rw [heightDelta,positiveHeight_core m hm s hs,carrierHeight_eq_H m hm _ s hs,sub_self]

theorem heightDelta_zero_left (m : ℕ) (hm : 0<m) (s : ℝ)
    (hs : s≤firstGapClock m hm) : heightDelta m hm s=0 := by
  rw [heightDelta,positiveHeight_zero_left m hm s hs,
    carrierHeight_zero_left m hm _ s (hs.trans (leftZeroCut_bounds m hm).1.le),sub_self]

theorem heightDelta_zero_right (m : ℕ) (hm : 0<m) (s : ℝ)
    (hs : lastGapClock m hm≤s) : heightDelta m hm s=0 := by
  rw [heightDelta,positiveHeight_zero_right m hm s hs,
    carrierHeight_zero_right m hm _ s ((rightZeroCut_bounds m hm).2.le.trans hs),sub_self]

theorem heightDelta_support_interval (m : ℕ) (hm : 0<m) :
    support (heightDelta m hm)⊆Ioo (firstGapClock m hm) (lastGapClock m hm) := by
  intro s hs
  constructor
  · by_contra hn
    exact hs (heightDelta_zero_left m hm s (le_of_not_gt hn))
  · by_contra hn
    exact hs (heightDelta_zero_right m hm s (le_of_not_gt hn))

theorem heightDelta_tsupport_interval (m : ℕ) (hm : 0<m) :
    tsupport (heightDelta m hm)⊆Icc (firstGapClock m hm) (lastGapClock m hm) :=
  closure_minimal ((heightDelta_support_interval m hm).trans Ioo_subset_Icc_self) isClosed_Icc

theorem heightDelta_hasCompactSupport (m : ℕ) (hm : 0<m) : HasCompactSupport (heightDelta m hm) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (heightDelta_tsupport_interval m hm)

theorem firstGapClock_bounds (m : ℕ) (hm : 0<m) :
    0<firstGapClock m hm ∧firstGapClock m hm<firstClock m hm := by
  rw [firstGapClock_true,firstClock_eq]
  exact firstInverse_interior _ ⟨by linarith [footprintGap_pos m hm],by linarith [footprintGap_le_small m hm]⟩

theorem lastGapClock_bounds (m : ℕ) (hm : 0<m) :
    lastClock m hm<lastGapClock m hm ∧lastGapClock m hm<2*(m:ℝ) := by
  have h:=firstGapClock_bounds m hm
  rw [firstGapClock_true,firstClock_eq] at h
  rw [lastGapClock_true,lastClock_eq,lastInverse]
  constructor <;> linarith [h.1,h.2]

theorem heightDelta_support_cosine (m : ℕ) (hm : 0<m) (s : ℝ)
    (hs : heightDelta m hm s≠0) : cosineCoordinate m s∈Icc (0:ℝ) (footprintGap m hm/2) := by
  have hI:=heightDelta_support_interval m hm hs
  have hg:footprintGap m hm/2∈Icc (0:ℝ) 1:=by
    constructor <;> linarith [footprintGap_pos m hm,footprintGap_le_small m hm]
  rcases lt_or_ge s (firstClock m hm) with hL|hL
  · have hsI:s∈Icc (0:ℝ) 1:=by
      constructor <;> linarith [hI.1,(firstGapClock_bounds m hm).1,hL,firstClock_eq m hm]
    have hzI:firstGapClock m hm∈Icc (0:ℝ) 1:=by
      constructor <;> linarith [(firstGapClock_bounds m hm).1,(firstGapClock_bounds m hm).2,firstClock_eq m hm]
    have hle:=halfCos_strictAntiOn.antitoneOn hzI hsI hI.1.le
    have hnon:0≤halfCos s:=(halfCos_nonneg_iff s hsI).mpr (by linarith [hL,firstClock_eq m hm])
    rw [firstGapClock_true,halfCos_firstInverse _ hg] at hle
    rw [cosine_firstCell m hm s hsI]
    exact ⟨hnon,hle⟩
  · have hR:lastClock m hm<s:=by
      by_contra hn
      exact hs (heightDelta_core m hm s ⟨hL,le_of_not_gt hn⟩)
    have hsI:s∈Icc (2*(m:ℝ)-1) (2*(m:ℝ)):=by
      constructor <;> linarith [hR,hI.2,(lastGapClock_bounds m hm).2,lastClock_eq m hm]
    have htI:2*(m:ℝ)-s∈Icc (0:ℝ) 1:=⟨by linarith [hsI.2],by linarith [hsI.1]⟩
    have hzI:2*(m:ℝ)-lastGapClock m hm∈Icc (0:ℝ) 1:=by
      constructor <;> linarith [(lastGapClock_bounds m hm).1,(lastGapClock_bounds m hm).2,lastClock_eq m hm]
    have hle:=halfCos_strictAntiOn.antitoneOn hzI htI (by linarith [hI.2])
    have hnon:0≤halfCos (2*(m:ℝ)-s):=(halfCos_nonneg_iff _ htI).mpr (by linarith [hR,lastClock_eq m hm])
    rw [lastGapClock_true,lastInverse,show 2*(m:ℝ)-(2*(m:ℝ)-firstInverse (footprintGap m hm/2))=firstInverse (footprintGap m hm/2) by ring,
      halfCos_firstInverse _ hg] at hle
    rw [cosine_lastCell m hm s hsI]
    exact ⟨hnon,hle⟩

theorem heightDelta_tsupport_cosine (m : ℕ) (hm : 0<m) :
    tsupport (heightDelta m hm)⊆{s | cosineCoordinate m s∈Icc (0:ℝ) (footprintGap m hm/2)} :=
  closure_minimal (heightDelta_support_cosine m hm)
    (isClosed_Icc.preimage (cosineCoordinate_smooth m).continuous)

/-- Literal physical-y cutoff with a strict margin between plateau and support. -/
def yCutoff (m : ℕ) (hm : 0<m) (y : ℝ) : ℝ :=
  Real.smoothTransition ((y+3*footprintGap m hm/4)/(footprintGap m hm/4))*
    Real.smoothTransition ((3*footprintGap m hm/4-y)/(footprintGap m hm/4))

theorem yCutoff_smooth (m : ℕ) (hm : 0<m) : ContDiff ℝ ∞ (yCutoff m hm) := by
  unfold yCutoff
  fun_prop

theorem yCutoff_bounds (m : ℕ) (hm : 0<m) (y : ℝ) : yCutoff m hm y∈Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
      (Real.smoothTransition.le_one _)⟩

theorem yCutoff_one (m : ℕ) (hm : 0<m) (y : ℝ) (hy : |y|≤footprintGap m hm/2) : yCutoff m hm y=1 := by
  have hden:0<footprintGap m hm/4:=by have h:=footprintGap_pos m hm; positivity
  have hI:=abs_le.mp hy
  have hL:1≤(y+3*footprintGap m hm/4)/(footprintGap m hm/4):=
    (le_div_iff₀ hden).mpr (by linarith [hI.1])
  have hR:1≤(3*footprintGap m hm/4-y)/(footprintGap m hm/4):=
    (le_div_iff₀ hden).mpr (by linarith [hI.2])
  simp only [yCutoff,Real.smoothTransition.one_of_one_le hL,Real.smoothTransition.one_of_one_le hR,mul_one]

theorem yCutoff_zero (m : ℕ) (hm : 0<m) (y : ℝ) (hy : 3*footprintGap m hm/4≤|y|) : yCutoff m hm y=0 := by
  have hden:0≤footprintGap m hm/4:=by have h:=footprintGap_pos m hm; positivity
  by_cases hL:y≤-(3*footprintGap m hm/4)
  · have harg:(y+3*footprintGap m hm/4)/(footprintGap m hm/4)≤0:=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hden
    simp [yCutoff,Real.smoothTransition.zero_of_nonpos harg]
  · have hR:3*footprintGap m hm/4≤y:=by
      by_contra hn
      have hab:|y|<3*footprintGap m hm/4:=abs_lt.mpr ⟨lt_of_not_ge hL,lt_of_not_ge hn⟩
      linarith
    have harg:(3*footprintGap m hm/4-y)/(footprintGap m hm/4)≤0:=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hden
    simp [yCutoff,Real.smoothTransition.zero_of_nonpos harg]

theorem yCutoff_support (m : ℕ) (hm : 0<m) :
    support (yCutoff m hm)⊆Ioo (-(3*footprintGap m hm/4)) (3*footprintGap m hm/4) := by
  intro y hy
  have hlt:|y|<3*footprintGap m hm/4:=by
    by_contra hn
    exact hy (yCutoff_zero m hm y (le_of_not_gt hn))
  exact abs_lt.mp hlt

def deltaTerm (m : ℕ) (hm : 0<m) (p : Fin 2) (q : PairPlane) : ℝ :=
  heightDelta m hm (q.1-physicalTranslation m p 0)*yCutoff m hm (q.2-physicalTranslation m p 1)

def planarDelta (m : ℕ) (hm : 0<m) (q : PairPlane) : ℝ := ∑p : Fin 2,deltaTerm m hm p q

theorem deltaTerm_smooth (m : ℕ) (hm : 0<m) (p : Fin 2) : ContDiff ℝ ∞ (deltaTerm m hm p) :=
  ((heightDelta_smooth m hm).comp (contDiff_fst.sub contDiff_const)).mul
    ((yCutoff_smooth m hm).comp (contDiff_snd.sub contDiff_const))

theorem planarDelta_smooth (m : ℕ) (hm : 0<m) : ContDiff ℝ ∞ (planarDelta m hm) :=
  ContDiff.sum (fun p _=>deltaTerm_smooth m hm p)

theorem deltaTerm_abs_le (m : ℕ) (hm : 0<m) (p : Fin 2) (q : PairPlane) :
    |deltaTerm m hm p q|≤heightLevel m hm := by
  rw [deltaTerm,abs_mul,abs_of_nonneg (yCutoff_bounds m hm _).1]
  exact (mul_le_of_le_one_right (abs_nonneg _) (yCutoff_bounds m hm _).2).trans (heightDelta_abs_le m hm _)

theorem planarDelta_abs_le (m : ℕ) (hm : 0<m) (q : PairPlane) : |planarDelta m hm q|≤2*heightLevel m hm := by
  rw [planarDelta,Fin.sum_univ_two]
  exact (abs_add_le _ _).trans (by linarith [deltaTerm_abs_le m hm 0 q,deltaTerm_abs_le m hm 1 q])

def deltaRectangle (m : ℕ) (hm : 0<m) (p : Fin 2) : Set PairPlane :=
  Icc (physicalTranslation m p 0+firstGapClock m hm) (physicalTranslation m p 0+lastGapClock m hm) ×ˢ
    Icc (physicalTranslation m p 1-3*footprintGap m hm/4) (physicalTranslation m p 1+3*footprintGap m hm/4)

theorem deltaRectangle_isCompact (m : ℕ) (hm : 0<m) (p : Fin 2) : IsCompact (deltaRectangle m hm p) :=
  isCompact_Icc.prod isCompact_Icc

theorem deltaTerm_support_rectangle (m : ℕ) (hm : 0<m) (p : Fin 2) :
    support (deltaTerm m hm p)⊆deltaRectangle m hm p := by
  intro q hq
  have hparts:=mul_ne_zero_iff.mp hq
  have hs:=heightDelta_support_interval m hm hparts.1
  have hy:=yCutoff_support m hm hparts.2
  refine ⟨?_,?_⟩ <;> constructor <;> linarith [hs.1,hs.2,hy.1,hy.2]

def planarSupport (m : ℕ) (hm : 0<m) : Set PairPlane := ⋃p : Fin 2,deltaRectangle m hm p

theorem planarSupport_isCompact (m : ℕ) (hm : 0<m) : IsCompact (planarSupport m hm) :=
  isCompact_iUnion (fun p=>deltaRectangle_isCompact m hm p)

theorem planarDelta_support (m : ℕ) (hm : 0<m) : support (planarDelta m hm)⊆planarSupport m hm := by
  intro q hq
  by_cases h0:deltaTerm m hm 0 q=0
  · have h1:deltaTerm m hm 1 q≠0:=by
      intro h1
      exact hq (by simp [planarDelta,Fin.sum_univ_two,h0,h1])
    exact mem_iUnion.mpr ⟨1,deltaTerm_support_rectangle m hm 1 h1⟩
  · exact mem_iUnion.mpr ⟨0,deltaTerm_support_rectangle m hm 0 h0⟩

theorem planarDelta_hasCompactSupport (m : ℕ) (hm : 0<m) : HasCompactSupport (planarDelta m hm) :=
  (planarSupport_isCompact m hm).of_isClosed_subset isClosed_closure
    (closure_minimal (planarDelta_support m hm) (planarSupport_isCompact m hm).isClosed)

/-- One literal unit vertical cutoff; its derivative bound will be genuinely generated. -/
def unitVerticalCutoff (v : ℝ) : ℝ := 1-Real.smoothTransition ((v^2-1)/3)

theorem unitVerticalCutoff_smooth : ContDiff ℝ ∞ unitVerticalCutoff := by
  unfold unitVerticalCutoff
  fun_prop

theorem unitVerticalCutoff_bounds (v : ℝ) : unitVerticalCutoff v∈Icc (0:ℝ) 1 := by
  have h0:=Real.smoothTransition.nonneg ((v^2-1)/3)
  have h1:=Real.smoothTransition.le_one ((v^2-1)/3)
  dsimp [unitVerticalCutoff]
  constructor <;> linarith

theorem unitVerticalCutoff_one (v : ℝ) (hv : |v|≤1) : unitVerticalCutoff v=1 := by
  have hI:=abs_le.mp hv
  have hs:v^2≤1:=by nlinarith [mul_nonneg (sub_nonneg.mpr hI.2) (show 0≤1+v by linarith [hI.1])]
  have harg:(v^2-1)/3≤0:=by linarith
  simp [unitVerticalCutoff,Real.smoothTransition.zero_of_nonpos harg]

theorem unitVerticalCutoff_zero (v : ℝ) (hv : 2≤|v|) : unitVerticalCutoff v=0 := by
  have hs:(2:ℝ)^2≤v^2:=by
    simpa only [sq_abs] using (sq_le_sq₀ (by norm_num : (0:ℝ)≤2) (abs_nonneg v)).mpr hv
  have harg:1≤(v^2-1)/3:=by linarith
  simp [unitVerticalCutoff,Real.smoothTransition.one_of_one_le harg]

theorem exists_unitVerticalDerivativeBound : ∃C : ℝ,0≤C ∧∀v,|deriv unitVerticalCutoff v|≤C := by
  have hc:Continuous (deriv unitVerticalCutoff):=unitVerticalCutoff_smooth.continuous_deriv (by simp)
  obtain ⟨C,hC⟩:=(isCompact_Icc : IsCompact (Icc (-2:ℝ) 2)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro v
  by_cases hv:v∈Icc (-2:ℝ) 2
  · simpa only [Real.norm_eq_abs] using (hC v hv).trans (le_max_left _ _)
  · have hvabs:2 < |v|:=by
      apply lt_of_not_ge
      intro h
      exact hv (abs_le.mp h)
    have he:unitVerticalCutoff=ᶠ[𝓝 v](fun _=>(0:ℝ)):=by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hvabs] with w hw
      exact unitVerticalCutoff_zero w hw.le
    have hd:deriv unitVerticalCutoff v=0:=((hasDerivAt_const v (0:ℝ)).congr_of_eventuallyEq he).deriv
    rw [hd,abs_zero]
    exact le_max_right _ _

def unitVerticalDerivativeBound : ℝ := exists_unitVerticalDerivativeBound.choose

theorem unitVerticalDerivativeBound_nonneg : 0≤unitVerticalDerivativeBound :=
  exists_unitVerticalDerivativeBound.choose_spec.1

theorem unitVerticalDerivativeBound_spec (v : ℝ) : |deriv unitVerticalCutoff v|≤unitVerticalDerivativeBound :=
  exists_unitVerticalDerivativeBound.choose_spec.2 v

def verticalScale (m : ℕ) (hm : 0<m) : ℝ :=
  heightLevel m hm+3+8*(heightLevel m hm+1)*(unitVerticalDerivativeBound+1)

theorem verticalScale_pos (m : ℕ) (hm : 0<m) : 0<verticalScale m hm := by
  have hH:=heightLevel_pos m hm
  have hC:=unitVerticalDerivativeBound_nonneg
  unfold verticalScale
  positivity

theorem verticalScale_gt_height (m : ℕ) (hm : 0<m) : heightLevel m hm+2<verticalScale m hm := by
  have hp:0<8*(heightLevel m hm+1)*(unitVerticalDerivativeBound+1):=by
    have hH:=heightLevel_pos m hm
    have hC:=unitVerticalDerivativeBound_nonneg
    positivity
  dsimp [verticalScale]
  linarith

def verticalCutoff (m : ℕ) (hm : 0<m) (z : ℝ) : ℝ := unitVerticalCutoff (z/verticalScale m hm)

theorem verticalCutoff_smooth (m : ℕ) (hm : 0<m) : ContDiff ℝ ∞ (verticalCutoff m hm) :=
  unitVerticalCutoff_smooth.comp (contDiff_id.div_const _)

theorem verticalCutoff_one (m : ℕ) (hm : 0<m) (z : ℝ) (hz : |z|≤verticalScale m hm) : verticalCutoff m hm z=1 := by
  apply unitVerticalCutoff_one
  rw [abs_div,abs_of_pos (verticalScale_pos m hm)]
  exact (div_le_one (verticalScale_pos m hm)).mpr hz

theorem verticalCutoff_zero (m : ℕ) (hm : 0<m) (z : ℝ) (hz : 2*verticalScale m hm≤|z|) : verticalCutoff m hm z=0 := by
  apply unitVerticalCutoff_zero
  rw [abs_div,abs_of_pos (verticalScale_pos m hm)]
  exact (le_div_iff₀ (verticalScale_pos m hm)).mpr hz

set_option backward.isDefEq.respectTransparency false in
theorem verticalCutoff_hasDerivAt (m : ℕ) (hm : 0<m) (z : ℝ) :
    HasDerivAt (verticalCutoff m hm) (deriv unitVerticalCutoff (z/verticalScale m hm)/verticalScale m hm) z := by
  unfold verticalCutoff
  convert! (((unitVerticalCutoff_smooth.differentiable (by simp) (z/verticalScale m hm)).hasDerivAt).comp z
    ((hasDerivAt_id z).div_const (verticalScale m hm))) using 1; simp [div_eq_mul_inv]
theorem verticalCutoff_deriv_bound (m : ℕ) (hm : 0<m) (z : ℝ) :
    |deriv (verticalCutoff m hm) z|≤unitVerticalDerivativeBound/verticalScale m hm := by
  rw [(verticalCutoff_hasDerivAt m hm z).deriv,abs_div,abs_of_pos (verticalScale_pos m hm)]
  exact (div_le_div_iff_of_pos_right (verticalScale_pos m hm)).mpr (unitVerticalDerivativeBound_spec _)

theorem planarDelta_small_slope (m : ℕ) (hm : 0<m) (q : PairPlane) :
    |planarDelta m hm q| * (unitVerticalDerivativeBound/verticalScale m hm)<(1:ℝ)/2 := by
  have hH:=heightLevel_pos m hm
  have hC:=unitVerticalDerivativeBound_nonneg
  have hA:=verticalScale_pos m hm
  have hi:4*heightLevel m hm*unitVerticalDerivativeBound<verticalScale m hm:=by
    dsimp [verticalScale]
    nlinarith [mul_nonneg hH.le hC]
  have hr:2*heightLevel m hm*(unitVerticalDerivativeBound/verticalScale m hm)<(1:ℝ)/2:=by
    rw [←mul_div_assoc,div_lt_iff₀ hA]
    nlinarith [hi]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (planarDelta_abs_le m hm q) (div_nonneg hC hA.le)) hr

/-- The same explicit compact shear on actual raw physical coordinates. -/
def preparationMap (m : ℕ) (hm : 0<m) (q : ℝ×Space) : Space :=
  SupportedGraphShear.shear (fun p=>-planarDelta m hm p) (verticalCutoff m hm) q.1 q.2

def preparationInverse (m : ℕ) (hm : 0<m) (q : ℝ×Space) : Space :=
  SupportedGraphShear.inverse (fun p=>-planarDelta m hm p) (verticalCutoff m hm) q.1 q.2

theorem preparationMap_formula (m : ℕ) (hm : 0<m) (tau : ℝ) (p : Space) :
    preparationMap m hm (tau,p)=![p 0,p 1,p 2+Real.smoothTransition tau*planarDelta m hm (p 0,p 1)*verticalCutoff m hm (p 2)] := by
  ext i
  fin_cases i <;> simp [preparationMap,SupportedGraphShear.shear,SupportedGraphShear.fiber]

theorem preparation_joint_smooth (m : ℕ) (hm : 0<m) : ContDiff ℝ ∞ (preparationMap m hm) :=
  SupportedGraphShear.shear_joint_smooth _ _ (planarDelta_smooth m hm).neg (verticalCutoff_smooth m hm)

theorem preparation_inverse_joint_smooth (m : ℕ) (hm : 0<m) : ContDiff ℝ ∞ (preparationInverse m hm) :=
  SupportedGraphShear.inverse_joint_smooth _ _ (2*verticalScale m hm)
    (unitVerticalDerivativeBound/verticalScale m hm) (by have h:=verticalScale_pos m hm; positivity)
    (planarDelta_smooth m hm).neg (verticalCutoff_smooth m hm) (verticalCutoff_zero m hm)
    (verticalCutoff_deriv_bound m hm) (fun q=>by simpa only [abs_neg] using planarDelta_small_slope m hm q)

theorem preparation_inverse_left (m : ℕ) (hm : 0<m) (tau : ℝ) (p : Space) :
    preparationInverse m hm (tau,preparationMap m hm (tau,p))=p :=
  SupportedGraphShear.inverse_shear _ _ (2*verticalScale m hm)
    (unitVerticalDerivativeBound/verticalScale m hm) (by have h:=verticalScale_pos m hm; positivity)
    (verticalCutoff_smooth m hm) (verticalCutoff_zero m hm) (verticalCutoff_deriv_bound m hm)
    (fun q=>by simpa only [abs_neg] using planarDelta_small_slope m hm q) tau p

theorem preparation_inverse_right (m : ℕ) (hm : 0<m) (tau : ℝ) (p : Space) :
    preparationMap m hm (tau,preparationInverse m hm (tau,p))=p :=
  SupportedGraphShear.shear_inverse _ _ (2*verticalScale m hm)
    (unitVerticalDerivativeBound/verticalScale m hm) (by have h:=verticalScale_pos m hm; positivity)
    (verticalCutoff_smooth m hm) (verticalCutoff_zero m hm) (verticalCutoff_deriv_bound m hm)
    (fun q=>by simpa only [abs_neg] using planarDelta_small_slope m hm q) tau p

theorem preparation_bijective (m : ℕ) (hm : 0<m) (tau : ℝ) : Bijective (fun p=>preparationMap m hm (tau,p)) :=
  by
  have hL : LeftInverse (fun p=>preparationInverse m hm (tau,p)) (fun p=>preparationMap m hm (tau,p)) :=
    preparation_inverse_left m hm tau
  have hR : RightInverse (fun p=>preparationInverse m hm (tau,p)) (fun p=>preparationMap m hm (tau,p)) :=
    preparation_inverse_right m hm tau
  exact ⟨hL.injective,hR.surjective⟩

@[simp] theorem preparation_zero (m : ℕ) (hm : 0<m) (p : Space) : preparationMap m hm (0,p)=p :=
  SupportedGraphShear.shear_zero _ _ p

/-- Native slices are assembled from the public genuine inverse laws, not a desired input record. -/
def preparationSlice (m : ℕ) (hm : 0<m) (tau : ℝ) : Space≃ₘ[ℝ]Space where
  toEquiv:={toFun:=fun p=>preparationMap m hm (tau,p)
            invFun:=fun p=>preparationInverse m hm (tau,p)
            left_inv:=preparation_inverse_left m hm tau
            right_inv:=preparation_inverse_right m hm tau}
  contMDiff_toFun:=((preparation_joint_smooth m hm).comp (contDiff_const.prodMk contDiff_id)).contMDiff
  contMDiff_invFun:=((preparation_inverse_joint_smooth m hm).comp (contDiff_const.prodMk contDiff_id)).contMDiff

@[simp] theorem preparationSlice_apply (m : ℕ) (hm : 0<m) (tau : ℝ) (p : Space) :
    preparationSlice m hm tau p=preparationMap m hm (tau,p) := rfl

@[simp] theorem preparationSlice_symm_apply (m : ℕ) (hm : 0<m) (tau : ℝ) (p : Space) :
    (preparationSlice m hm tau).symm p=preparationInverse m hm (tau,p) := rfl

/-- Explicit physical-coordinate CL adapter; no raw Pi norm is equated with Euclidean norm. -/
def spaceSplitLinear : Space≃ₗ[ℝ](PairPlane×ℝ) where
  toFun p:=((p 0,p 1),p 2)
  invFun q:=![q.1.1,q.1.2,q.2]
  left_inv p:=by ext i; fin_cases i <;> rfl
  right_inv q:=by rcases q with ⟨⟨x,y⟩,z⟩; rfl
  map_add' p q:=rfl
  map_smul' a p:=rfl

def spaceSplit : Space≃L[ℝ](PairPlane×ℝ) := spaceSplitLinear.toContinuousLinearEquiv

@[simp] theorem spaceSplit_apply (p : Space) : spaceSplit p=((p 0,p 1),p 2) := rfl
@[simp] theorem spaceSplit_symm_apply (q : PairPlane×ℝ) : spaceSplit.symm q=![q.1.1,q.1.2,q.2] := rfl

def preparationSupport (m : ℕ) (hm : 0<m) : Set Space :=
  spaceSplit.symm ''(planarSupport m hm ×ˢ Icc (-(2*verticalScale m hm)) (2*verticalScale m hm))

theorem preparationSupport_isCompact (m : ℕ) (hm : 0<m) : IsCompact (preparationSupport m hm) :=
  ((planarSupport_isCompact m hm).prod isCompact_Icc).image spaceSplit.symm.continuous

theorem preparationSupport_mem_iff (m : ℕ) (hm : 0<m) (p : Space) :
    p∈preparationSupport m hm ↔(p 0,p 1)∈planarSupport m hm ∧|p 2|≤2*verticalScale m hm := by
  constructor
  · rintro ⟨q,hq,he⟩
    have h:=congrArg spaceSplit he
    rw [spaceSplit.apply_symm_apply,spaceSplit_apply] at h
    rw [h] at hq
    exact ⟨hq.1,abs_le.mpr hq.2⟩
  · rintro ⟨hxy,hz⟩
    exact ⟨spaceSplit p,⟨hxy,abs_le.mp hz⟩,spaceSplit.symm_apply_apply p⟩

theorem preparation_off_support (m : ℕ) (hm : 0<m) (tau : ℝ) (p : Space)
    (hp : p∉preparationSupport m hm) : preparationMap m hm (tau,p)=p := by
  rw [preparationSupport_mem_iff] at hp
  by_cases hxy:(p 0,p 1)∈planarSupport m hm
  · have hz:2*verticalScale m hm< |p 2|:=lt_of_not_ge (fun hz=>hp ⟨hxy,hz⟩)
    rw [preparationMap_formula,verticalCutoff_zero m hm (p 2) hz.le]
    ext i
    fin_cases i <;> simp
  · have hd:planarDelta m hm (p 0,p 1)=0:=by
      by_contra hn
      exact hxy (planarDelta_support m hm hn)
    rw [preparationMap_formula,hd]
    ext i
    fin_cases i <;> simp

theorem preparation_inverse_off_support (m : ℕ) (hm : 0<m) (tau : ℝ) (p : Space)
    (hp : p∉preparationSupport m hm) : preparationInverse m hm (tau,p)=p := by
  have h:=preparation_inverse_left m hm tau p
  rwa [preparation_off_support m hm tau p hp] at h

theorem preparation_uniform_compact_support (m : ℕ) (hm : 0<m) :
    ∃K : Set Space,IsCompact K ∧∀tau p,p∉K→preparationMap m hm (tau,p)=p :=
  ⟨preparationSupport m hm,preparationSupport_isCompact m hm,preparation_off_support m hm⟩

/-- Genuine native whole interval diffeotopy, including actual smooth inverse at time endpoints. -/
def preparationMotion (m : ℕ) (hm : 0<m) : TauCeti.Diffeotopy 𝓘(ℝ,Space) ∞ Space where
  toDiffeomorph:=
    {toEquiv:=
      {toFun:=fun q=>(q.1,preparationMap m hm ((q.1:ℝ),q.2))
       invFun:=fun q=>(q.1,preparationInverse m hm ((q.1:ℝ),q.2))
       left_inv:=fun q=>Prod.ext rfl (preparation_inverse_left m hm (q.1:ℝ) q.2)
       right_inv:=fun q=>Prod.ext rfl (preparation_inverse_right m hm (q.1:ℝ) q.2)}
     contMDiff_toFun:=by
       have ht : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ,Space)) 𝓘(ℝ,ℝ) ∞ (fun q : unitInterval×Space=>(q.1:ℝ)):=
         contMDiff_subtypeVal_Icc.comp contMDiff_fst
       have hq:=ht.prodMk_space (contMDiff_snd : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ,Space)) 𝓘(ℝ,Space) ∞ (fun q : unitInterval×Space=>q.2))
       exact contMDiff_fst.prodMk ((preparation_joint_smooth m hm).contMDiff.comp hq)
     contMDiff_invFun:=by
       have ht : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ,Space)) 𝓘(ℝ,ℝ) ∞ (fun q : unitInterval×Space=>(q.1:ℝ)):=
         contMDiff_subtypeVal_Icc.comp contMDiff_fst
       have hq:=ht.prodMk_space (contMDiff_snd : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ,Space)) 𝓘(ℝ,Space) ∞ (fun q : unitInterval×Space=>q.2))
       exact contMDiff_fst.prodMk ((preparation_inverse_joint_smooth m hm).contMDiff.comp hq)}
  fst_apply:=fun _=>rfl
  snd_apply_zero':=fun p=>preparation_zero m hm p

@[simp] theorem preparationMotion_apply (m : ℕ) (hm : 0<m) (q : unitInterval×Space) :
    preparationMotion m hm q=preparationMap m hm ((q.1:ℝ),q.2) := rfl

@[simp] theorem preparationMotion_symm_apply (m : ℕ) (hm : 0<m) (q : unitInterval×Space) :
    (preparationMotion m hm).symm q=preparationInverse m hm ((q.1:ℝ),q.2) := rfl

def farSupportPoint (m : ℕ) (hm : 0<m) : Space := ![0,0,2*verticalScale m hm+1]

theorem farSupportPoint_not_mem (m : ℕ) (hm : 0<m) : farSupportPoint m hm∉preparationSupport m hm := by
  rw [preparationSupport_mem_iff]
  rintro ⟨_,hz⟩
  have hp:0<2*verticalScale m hm+1:=by have h:=verticalScale_pos m hm; positivity
  change |2*verticalScale m hm+1|≤2*verticalScale m hm at hz
  rw [abs_of_pos hp] at hz
  linarith

theorem preparation_farSupportPoint_fixed (m : ℕ) (hm : 0<m) (tau : ℝ) :
    preparationMap m hm (tau,farSupportPoint m hm)=farSupportPoint m hm ∧
    preparationInverse m hm (tau,farSupportPoint m hm)=farSupportPoint m hm :=
  ⟨preparation_off_support m hm tau _ (farSupportPoint_not_mem m hm),
    preparation_inverse_off_support m hm tau _ (farSupportPoint_not_mem m hm)⟩

/-- The whole actual ribbon sees its SAME clock Delta, including both source edges. -/
theorem deltaTerm_ribbon_same (m : ℕ) (hm : 0<m) (p : Fin 2) (s u : ℝ) (hu : |u|≤1) :
    deltaTerm m hm p (physicalTranslation m p 0+s,physicalTranslation m p 1+u*cosineCoordinate m s)=heightDelta m hm s := by
  simp only [deltaTerm,add_sub_cancel_left]
  by_cases hd:heightDelta m hm s=0
  · simp [hd]
  · have hc:=heightDelta_support_cosine m hm s hd
    have hy:|u*cosineCoordinate m s|≤footprintGap m hm/2:=by
      rw [abs_mul,abs_of_nonneg hc.1]
      exact (mul_le_of_le_one_left hc.1 hu).trans hc.2
    rw [yCutoff_one m hm _ hy,mul_one]

theorem planarDelta_ribbon_coordinates (m : ℕ) (hm : 0<m) (p : Fin 2) (s u : ℝ)
    (hs : s∈Icc (-1) (width m-1)) (hu : |u|≤1) :
    planarDelta m hm (physicalTranslation m p 0+s,physicalTranslation m p 1+u*cosineCoordinate m s)=heightDelta m hm s := by
  rw [planarDelta,Fin.sum_univ_two]
  fin_cases p
  · change deltaTerm m hm 0 (physicalTranslation m 0 0+s,physicalTranslation m 0 1+u*cosineCoordinate m s)+
      deltaTerm m hm 1 (physicalTranslation m 0 0+s,physicalTranslation m 0 1+u*cosineCoordinate m s)=heightDelta m hm s
    rw [deltaTerm_ribbon_same m hm 0 s u hu]
    have hz:heightDelta m hm (1+s-(width m+5))=0:=
      heightDelta_zero_left m hm _ (by have h:=firstGapClock_bounds m hm;linarith [hs.2,h.1])
    have ho:deltaTerm m hm 1 (physicalTranslation m 0 0+s,physicalTranslation m 0 1+u*cosineCoordinate m s)=0:=by
      dsimp [deltaTerm,physicalTranslation]
      rw [hz,zero_mul]
    rw [ho,add_zero]
  · change deltaTerm m hm 0 (physicalTranslation m 1 0+s,physicalTranslation m 1 1+u*cosineCoordinate m s)+
      deltaTerm m hm 1 (physicalTranslation m 1 0+s,physicalTranslation m 1 1+u*cosineCoordinate m s)=heightDelta m hm s
    rw [deltaTerm_ribbon_same m hm 1 s u hu]
    have hz:heightDelta m hm (width m+5+s-1)=0:=
      heightDelta_zero_right m hm _ (by
        have h:=lastGapClock_bounds m hm
        dsimp [width] at hs ⊢
        linarith [hs.1,h.2])
    have ho:deltaTerm m hm 0 (physicalTranslation m 1 0+s,physicalTranslation m 1 1+u*cosineCoordinate m s)=0:=by
      dsimp [deltaTerm,physicalTranslation]
      rw [hz,zero_mul]
    rw [ho,zero_add]

theorem familyRibbon_coordinate_zero (m : ℕ) (hm : 0<m) (p : Fin 2) (b : ℝ→ℝ) (x : E2) :
    familyRibbon m hm p b x 0=physicalTranslation m p 0+x 0 := rfl

theorem familyRibbon_coordinate_one (m : ℕ) (hm : 0<m) (p : Fin 2) (b : ℝ→ℝ) (x : E2) :
    familyRibbon m hm p b x 1=physicalTranslation m p 1+x 1*cosineCoordinate m (x 0) := rfl

theorem familyRibbon_coordinate_two (m : ℕ) (hm : 0<m) (p : Fin 2) (b : ℝ→ℝ) (x : E2) :
    familyRibbon m hm p b x 2=b (x 0)+x 1*(splitBeta m hm (x 0)*Real.sin (fullPhase m (x 0))) := by
  have hT:physicalTranslation m p 2=0:=by fin_cases p <;>rfl
  change physicalTranslation m p 2+(b (x 0)+x 1*(splitBeta m hm (x 0)*Real.sin (fullPhase m (x 0))))=_
  rw [hT,zero_add]

theorem split_sine_abs_le_one (m : ℕ) (hm : 0<m) (s : ℝ) :
    |splitBeta m hm s*Real.sin (fullPhase m s)|≤1 := by
  have hβ:=splitBeta_mem_Icc m hm s
  have hsin:|Real.sin (fullPhase m s)|≤1:=abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩
  rw [abs_mul,abs_of_nonneg hβ.1]
  exact (mul_le_of_le_one_right hβ.1 hsin).trans hβ.2

theorem ribbon_transverse_height_abs_le_one (m : ℕ) (hm : 0<m) (s u : ℝ) (hu : |u|≤1) :
    |u*(splitBeta m hm s*Real.sin (fullPhase m s))|≤1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (split_sine_abs_le_one m hm s)

theorem old_ribbon_height_abs_le (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2) (hu : |x 1|≤1) :
    |familyRibbon m hm p (carrierHeight m hm (heightLevel m hm)) x 2|≤heightLevel m hm+1 := by
  rw [familyRibbon_coordinate_two]
  have hb:=carrierHeight_nonneg_le m hm (heightLevel m hm) (heightLevel_pos m hm).le (x 0)
  have ht:=ribbon_transverse_height_abs_le_one m hm (x 0) (x 1) hu
  exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hb.1];linarith [hb.2,ht])

def profileAt (m : ℕ) (hm : 0<m) (tau s : ℝ) : ℝ :=
  (1-Real.smoothTransition tau)*carrierHeight m hm (heightLevel m hm) s+
    Real.smoothTransition tau*positiveHeight m hm s

theorem profileAt_smooth (m : ℕ) (hm : 0<m) (tau : ℝ) : ContDiff ℝ ∞ (profileAt m hm tau) :=
  (contDiff_const.mul (carrierHeight_smooth m hm _)).add (contDiff_const.mul (positiveHeight_smooth m hm))

theorem preparation_whole_box_ribbon (m : ℕ) (hm : 0<m) (tau : ℝ) (p : Fin 2) (x : E2)
    (hx : x∈DoubleTwistSeifertBandDomain.boxBandSource m) :
    preparationMap m hm (tau,familyRibbon m hm p (carrierHeight m hm (heightLevel m hm)) x)=
      familyRibbon m hm p (profileAt m hm tau) x := by
  have hη:verticalCutoff m hm (familyRibbon m hm p (carrierHeight m hm (heightLevel m hm)) x 2)=1:=
    verticalCutoff_one m hm _ ((old_ribbon_height_abs_le m hm p x hx.2).trans (by linarith [verticalScale_gt_height m hm]))
  have hd:planarDelta m hm
      (familyRibbon m hm p (carrierHeight m hm (heightLevel m hm)) x 0,
        familyRibbon m hm p (carrierHeight m hm (heightLevel m hm)) x 1)=heightDelta m hm (x 0):=by
    rw [familyRibbon_coordinate_zero,familyRibbon_coordinate_one]
    exact planarDelta_ribbon_coordinates m hm p (x 0) (x 1) hx.1 hx.2
  rw [preparationMap_formula]
  ext i
  fin_cases i
  · change familyRibbon m hm p (carrierHeight m hm (heightLevel m hm)) x 0=
      familyRibbon m hm p (profileAt m hm tau) x 0
    rw [familyRibbon_coordinate_zero,familyRibbon_coordinate_zero]
  · change familyRibbon m hm p (carrierHeight m hm (heightLevel m hm)) x 1=
      familyRibbon m hm p (profileAt m hm tau) x 1
    rw [familyRibbon_coordinate_one,familyRibbon_coordinate_one]
  · change familyRibbon m hm p (carrierHeight m hm (heightLevel m hm)) x 2+
      Real.smoothTransition tau*planarDelta m hm
        (familyRibbon m hm p (carrierHeight m hm (heightLevel m hm)) x 0,
          familyRibbon m hm p (carrierHeight m hm (heightLevel m hm)) x 1)*
        verticalCutoff m hm (familyRibbon m hm p (carrierHeight m hm (heightLevel m hm)) x 2)=
      familyRibbon m hm p (profileAt m hm tau) x 2
    rw [hη,hd,familyRibbon_coordinate_two,familyRibbon_coordinate_two]
    dsimp [heightDelta,profileAt]
    ring
theorem preparation_ribbon (m : ℕ) (hm : 0<m) (tau : ℝ) (p : Fin 2) (x : E2)
    (hx : x∈trimmedBandSource m hm) :
    preparationMap m hm (tau,familyRibbon m hm p (carrierHeight m hm (heightLevel m hm)) x)=
      familyRibbon m hm p (profileAt m hm tau) x :=
  preparation_whole_box_ribbon m hm tau p x (trimmedBandSource_subset_boxBand m hm hx)

@[simp] theorem profileAt_zero (m : ℕ) (hm : 0<m) : profileAt m hm 0=carrierHeight m hm (heightLevel m hm) := by
  funext s
  simp [profileAt]

@[simp] theorem profileAt_one (m : ℕ) (hm : 0<m) : profileAt m hm 1=positiveHeight m hm := by
  funext s
  simp [profileAt]

theorem positive_ribbon_nonneg (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2) (hu : |x 1|≤1) :
    0≤familyRibbon m hm p (positiveHeight m hm) x 2 := by
  rw [familyRibbon_coordinate_two]
  by_cases hβ:splitBeta m hm (x 0)=0
  · simp only [hβ,zero_mul,mul_zero,add_zero]
    exact (positiveHeight_nonneg_le m hm (x 0)).1
  · rw [positiveHeight_beta_ne_zero m hm (x 0) hβ]
    have ht:=ribbon_transverse_height_abs_le_one m hm (x 0) (x 1) hu
    have hlo:-(1:ℝ)≤x 1*(splitBeta m hm (x 0)*Real.sin (fullPhase m (x 0))):=(abs_le.mp ht).1
    linarith [heightLevel_gt_three m hm]

theorem positive_ribbon_height_gt_two_of_beta (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2)
    (hu : |x 1|≤1) (hβ : splitBeta m hm (x 0)≠0) : 2<familyRibbon m hm p (positiveHeight m hm) x 2 := by
  rw [familyRibbon_coordinate_two,positiveHeight_beta_ne_zero m hm (x 0) hβ]
  have ht:=ribbon_transverse_height_abs_le_one m hm (x 0) (x 1) hu
  have hlo:-(1:ℝ)≤x 1*(splitBeta m hm (x 0)*Real.sin (fullPhase m (x 0))):=(abs_le.mp ht).1
  linarith [heightLevel_gt_three m hm]

/-- The literal SAME original whole Circle movie; no circle endpoint extension backend is assumed. -/
def preparedCurve (m : ℕ) (hm : 0<m) (q : ℝ×Circle) : Space :=
  preparationMap m hm (q.1,DoubleTwistSeifertBoundaryHeightTrack.boundaryTrack m hm (1,q.2))

theorem preparedCurve_joint_smooth (m : ℕ) (hm : 0<m) :
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,Space) ∞ (preparedCurve m hm) :=
  (preparation_joint_smooth m hm).contMDiff.comp
    (contMDiff_fst.prodMk_space ((DoubleTwistSeifertBoundaryHeightTrack.boundaryTrack_slice_smooth m hm 1).comp contMDiff_snd))

theorem preparedCurve_native_embedding (m : ℕ) (hm : 0<m) (tau : ℝ) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ,Space) ∞ (fun z=>preparedCurve m hm (tau,z)) := by
  have hΓ:=DoubleTwistSeifertBoundaryHeightTrack.boundaryTrack_slice_isSmoothEmbedding m hm 1
  exact ⟨hΓ.isImmersion.comp_diffeomorph (preparationSlice m hm tau),
    (preparationSlice m hm tau).toHomeomorph.isEmbedding.comp hΓ.isEmbedding⟩

@[simp] theorem preparedCurve_zero (m : ℕ) (hm : 0<m) (z : Circle) :
    preparedCurve m hm (0,z)=DoubleTwistSeifertBoundaryHeightTrack.boundaryTrack m hm (1,z) :=
  preparation_zero m hm _

theorem preparation_projection (m : ℕ) (hm : 0<m) (tau : ℝ) (p : Space) :
    PlanarLift.projection (preparationMap m hm (tau,p))=PlanarLift.projection p := by
  rw [preparationMap_formula]
  ext i
  fin_cases i <;>rfl

theorem preparedCurve_projection (m : ℕ) (hm : 0<m) (tau : ℝ) :
    (fun z=>PlanarLift.projection (preparedCurve m hm (tau,z)))=(DoubleTwistDiagram.actualDiagram m).curve := by
  funext z
  rw [preparedCurve,preparation_projection]
  exact congrFun (DoubleTwistSeifertBoundaryHeightTrack.boundaryTrack_projection m hm 1) z

def preparedSpaceEmbedding (m : ℕ) (hm : 0<m) (tau : ℝ) : TauCeti.SmoothCircleEmbedding 𝓘(ℝ,Space) Space :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (fun z=>preparedCurve m hm (tau,z)) (preparedCurve_native_embedding m hm tau)

@[simp] theorem preparedSpaceEmbedding_apply (m : ℕ) (hm : 0<m) (tau : ℝ) (z : Circle) :
    preparedSpaceEmbedding m hm tau z=preparedCurve m hm (tau,z) := rfl

def preparedV2Representative (m : ℕ) (hm : 0<m) (tau : ℝ) : KnotType.Representative :=
  OrientedDoubleTwistEmbedding.representativeOfSpaceEmbedding (preparedSpaceEmbedding m hm tau)

theorem preparedV2Representative_coordinates (m : ℕ) (hm : 0<m) (tau : ℝ) (z : Circle) :
    preparedV2Representative m hm tau z=SphereChart.embedding (OrientedSphereChart.coordinateChange (preparedCurve m hm (tau,z))) :=
  OrientedDoubleTwistEmbedding.representativeOfSpaceEmbedding_frozen_coordinates (preparedSpaceEmbedding m hm tau) z

/-- Literal fixed C conjugation of our actual native motion, preserving its SAME time. -/
def correctedPreparationMotion (m : ℕ) (hm : 0<m) : TauCeti.Diffeotopy 𝓘(ℝ,Space) ∞ Space where
  toDiffeomorph:=
    {toEquiv:=
      {toFun:=fun q=>(q.1,OrientedSphereChart.coordinateChange
          (preparationMap m hm ((q.1:ℝ),OrientedSphereChart.coordinateChange.symm q.2)))
       invFun:=fun q=>(q.1,OrientedSphereChart.coordinateChange
          (preparationInverse m hm ((q.1:ℝ),OrientedSphereChart.coordinateChange.symm q.2)))
       left_inv:=by
         intro q
         apply Prod.ext
         · rfl
         · change OrientedSphereChart.coordinateChange (preparationInverse m hm ((q.1:ℝ),OrientedSphereChart.coordinateChange.symm (OrientedSphereChart.coordinateChange (preparationMap m hm ((q.1:ℝ),OrientedSphereChart.coordinateChange.symm q.2)))))=q.2
           rw [OrientedSphereChart.coordinateChange.symm_apply_apply,preparation_inverse_left,OrientedSphereChart.coordinateChange.apply_symm_apply]
       right_inv:=by
         intro q
         apply Prod.ext
         · rfl
         · change OrientedSphereChart.coordinateChange (preparationMap m hm ((q.1:ℝ),OrientedSphereChart.coordinateChange.symm (OrientedSphereChart.coordinateChange (preparationInverse m hm ((q.1:ℝ),OrientedSphereChart.coordinateChange.symm q.2)))))=q.2
           rw [OrientedSphereChart.coordinateChange.symm_apply_apply,preparation_inverse_right,OrientedSphereChart.coordinateChange.apply_symm_apply]}
     contMDiff_toFun:=by
       have hq:=contMDiff_fst.prodMk (OrientedSphereChart.coordinateChange.symm.toDiffeomorph.contMDiff.comp
         (contMDiff_snd : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ,Space)) 𝓘(ℝ,Space) ∞ (fun q : unitInterval×Space=>q.2)))
       exact contMDiff_fst.prodMk (OrientedSphereChart.coordinateChange.toDiffeomorph.contMDiff.comp
         ((preparationMotion m hm).contMDiff.comp hq))
     contMDiff_invFun:=by
       have hq:=contMDiff_fst.prodMk (OrientedSphereChart.coordinateChange.symm.toDiffeomorph.contMDiff.comp
         (contMDiff_snd : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ,Space)) 𝓘(ℝ,Space) ∞ (fun q : unitInterval×Space=>q.2)))
       exact contMDiff_fst.prodMk (OrientedSphereChart.coordinateChange.toDiffeomorph.contMDiff.comp
         ((preparationMotion m hm).symm.contMDiff.comp hq))}
  fst_apply:=fun _=>rfl
  snd_apply_zero':=by
    intro p
    change OrientedSphereChart.coordinateChange (preparationMap m hm (0,OrientedSphereChart.coordinateChange.symm p))=p
    rw [preparation_zero,OrientedSphereChart.coordinateChange.apply_symm_apply]

@[simp] theorem correctedPreparationMotion_apply (m : ℕ) (hm : 0<m) (q : unitInterval×Space) :
    correctedPreparationMotion m hm q=OrientedSphereChart.coordinateChange
      (preparationMap m hm ((q.1:ℝ),OrientedSphereChart.coordinateChange.symm q.2)) := rfl

def correctedPreparationSupport (m : ℕ) (hm : 0<m) : Set Space :=
  OrientedSphereChart.coordinateChange ''preparationSupport m hm

theorem correctedPreparationSupport_isCompact (m : ℕ) (hm : 0<m) : IsCompact (correctedPreparationSupport m hm) :=
  (preparationSupport_isCompact m hm).image OrientedSphereChart.coordinateChange.continuous

theorem correctedPreparationMotion_off_support (m : ℕ) (hm : 0<m) (tau : unitInterval) (p : Space)
    (hp : p∉correctedPreparationSupport m hm) : correctedPreparationMotion m hm (tau,p)=p := by
  have hi:OrientedSphereChart.coordinateChange.symm p∉preparationSupport m hm:=by
    intro h
    exact hp ⟨OrientedSphereChart.coordinateChange.symm p,h,OrientedSphereChart.coordinateChange.apply_symm_apply p⟩
  rw [correctedPreparationMotion_apply,preparation_off_support m hm (tau:ℝ) _ hi,
    OrientedSphereChart.coordinateChange.apply_symm_apply]

local instance : Fact (Module.finrank ℝ SphereChart.E4=3+1) := ⟨finrank_euclideanSpace_fin⟩

/-- Actual compact sphere extension of this very same-time native motion. -/
def preparationSphereMotion (m : ℕ) (hm : 0<m) : TauCeti.Diffeotopy (𝓡 3) ∞ KnotType.S3 :=
  chartDiffeotopy SphereChart.northPole (correctedPreparationMotion m hm)
    (correctedPreparationSupport m hm) (correctedPreparationSupport_isCompact m hm)
    (correctedPreparationMotion_off_support m hm)

theorem preparationSphereMotion_whole_track (m : ℕ) (hm : 0<m) (tau : unitInterval) (z : Circle) :
    preparationSphereMotion m hm (tau,DoubleTwistSeifertBoundaryHeightTrack.finalV2Representative m hm z)=
      preparedV2Representative m hm (tau:ℝ) z := by
  have hH:=OrientedDoubleTwistEmbedding.representativeOfSpaceEmbedding_frozen_coordinates
    (DoubleTwistSeifertBoundaryHeightTrack.finalSpaceEmbedding m hm) z
  change DoubleTwistSeifertBoundaryHeightTrack.finalV2Representative m hm z=
    SphereChart.embedding (OrientedSphereChart.coordinateChange
      (DoubleTwistSeifertBoundaryHeightTrack.boundaryTrack m hm (1,z))) at hH
  rw [hH,preparedV2Representative_coordinates]
  change chartDiffeotopy SphereChart.northPole (correctedPreparationMotion m hm)
    (correctedPreparationSupport m hm) (correctedPreparationSupport_isCompact m hm)
    (correctedPreparationMotion_off_support m hm)
    (tau,SphereChart.embeddingAt SphereChart.northPole (OrientedSphereChart.coordinateChange
      (DoubleTwistSeifertBoundaryHeightTrack.boundaryTrack m hm (1,z))))=_
  rw [chartDiffeotopy_apply_embedding,correctedPreparationMotion_apply,
    OrientedSphereChart.coordinateChange.symm_apply_apply]
  rfl

theorem preparedV2_endpoint_motion (m : ℕ) (hm : 0<m) :
    ∀z, (preparationSphereMotion m hm).final (DoubleTwistSeifertBoundaryHeightTrack.finalV2Representative m hm z)=
      preparedV2Representative m hm 1 z := preparationSphereMotion_whole_track m hm 1

theorem preparedV2_ambientEquiv (m : ℕ) (hm : 0<m) :
    KnotType.AmbientEquiv (OrientedDoubleTwistEmbedding.actualRepresentative m) (preparedV2Representative m hm 1) := by
  have h1 : KnotType.AmbientEquiv (DoubleTwistSeifertBoundaryHeightTrack.finalV2Representative m hm)
      (preparedV2Representative m hm 1):=
    KnotType.AmbientEquiv.of_diffeotopy (preparationSphereMotion m hm) (preparedV2_endpoint_motion m hm)
  exact (DoubleTwistSeifertBoundaryHeightTrack.finalV2_ambientEquiv m hm).trans h1

theorem preparedV2_knot_eq (m : ℕ) (hm : 0<m) :
    KnotType.mk (preparedV2Representative m hm 1)=OrientedDoubleTwistEmbedding.actualKnot m :=
  ((KnotType.mk_eq_mk_iff _ _).mpr (preparedV2_ambientEquiv m hm)).symm

/-- Every finite scalar jet vanishes on the CLOSED core, including both endpoints. -/
theorem heightDelta_core_jets (m : ℕ) (hm : 0<m) (k : ℕ) (s : ℝ)
    (hs : s∈Icc (firstClock m hm) (lastClock m hm)) :
    iteratedFDeriv ℝ k (heightDelta m hm) s=0 := by
  have huniq:=uniqueDiffOn_Icc (firstClock_lt_lastClock m hm)
  have hD:ContDiffAt ℝ k (heightDelta m hm) s:=(heightDelta_smooth m hm).contDiffAt.of_le (by simp)
  have heq:EqOn (heightDelta m hm) (fun _ : ℝ=>(0:ℝ)) (Icc (firstClock m hm) (lastClock m hm)):=
    fun s hs=>heightDelta_core m hm s hs
  rw [←iteratedFDerivWithin_eq_iteratedFDeriv huniq hD hs]
  simpa only [iteratedFDerivWithin_fun_zero,Pi.zero_apply] using iteratedFDerivWithin_congr heq hs k

theorem planarDelta_translated_core_zero (m : ℕ) (hm : 0<m) (p : Fin 2) (q : PairPlane)
    (hq : q.1-physicalTranslation m p 0∈Icc (firstClock m hm) (lastClock m hm)) : planarDelta m hm q=0 := by
  have hown:deltaTerm m hm p q=0:=by
    dsimp [deltaTerm]
    rw [heightDelta_core m hm _ hq,zero_mul]
  rw [planarDelta,Fin.sum_univ_two]
  fin_cases p
  · change q.1-physicalTranslation m 0 0∈Icc (firstClock m hm) (lastClock m hm) at hq
    change deltaTerm m hm 0 q=0 at hown
    have hother:deltaTerm m hm 1 q=0:=by
      have hz:heightDelta m hm (q.1-physicalTranslation m 1 0)=0:=heightDelta_zero_left m hm _ (by
        have hb:0<firstGapClock m hm:=(firstGapClock_bounds m hm).1
        simp only [physicalTranslation,Matrix.cons_val_zero,Matrix.cons_val_one] at hq ⊢
        rw [lastClock_eq] at hq
        dsimp [width]
        linarith [hq.2])
      dsimp [deltaTerm]
      rw [hz,zero_mul]
    rw [hown,hother,add_zero]
  · change q.1-physicalTranslation m 1 0∈Icc (firstClock m hm) (lastClock m hm) at hq
    change deltaTerm m hm 1 q=0 at hown
    have hother:deltaTerm m hm 0 q=0:=by
      have hz:heightDelta m hm (q.1-physicalTranslation m 0 0)=0:=heightDelta_zero_right m hm _ (by
        have hb:lastGapClock m hm<2*(m:ℝ):=(lastGapClock_bounds m hm).2
        simp only [physicalTranslation,Matrix.cons_val_zero,Matrix.cons_val_one] at hq ⊢
        rw [firstClock_eq] at hq
        dsimp [width] at hq
        linarith [hq.1])
      dsimp [deltaTerm]
      rw [hz,zero_mul]
    rw [hown,hother,add_zero]

def coreSlab (m : ℕ) (hm : 0<m) (p : Fin 2) : Set Space :=
  {w | w 0∈Icc (physicalTranslation m p 0+firstClock m hm) (physicalTranslation m p 0+lastClock m hm)}

def coreSlabInterior (m : ℕ) (hm : 0<m) (p : Fin 2) : Set Space :=
  {w | w 0∈Ioo (physicalTranslation m p 0+firstClock m hm) (physicalTranslation m p 0+lastClock m hm)}

theorem coreSlabInterior_isOpen (m : ℕ) (hm : 0<m) (p : Fin 2) : IsOpen (coreSlabInterior m hm p) :=
  isOpen_Ioo.preimage (continuous_apply 0)

theorem coreSlabInterior_subset (m : ℕ) (hm : 0<m) (p : Fin 2) : coreSlabInterior m hm p⊆coreSlab m hm p :=
  fun _w hw=>⟨hw.1.le,hw.2.le⟩

theorem coreSlab_uniqueDiffOn (m : ℕ) (hm : 0<m) (p : Fin 2) : UniqueDiffOn ℝ (coreSlab m hm p) := by
  have hc:Convex ℝ (coreSlab m hm p):=by
    intro x hx y hy a b ha hb hab
    change physicalTranslation m p 0+firstClock m hm≤a*x 0+b*y 0 ∧
      a*x 0+b*y 0≤physicalTranslation m p 0+lastClock m hm
    have hL:a*(physicalTranslation m p 0+firstClock m hm)+b*(physicalTranslation m p 0+firstClock m hm)=
        physicalTranslation m p 0+firstClock m hm:=by
      rw [←add_mul,hab,one_mul]
    have hR:a*(physicalTranslation m p 0+lastClock m hm)+b*(physicalTranslation m p 0+lastClock m hm)=
        physicalTranslation m p 0+lastClock m hm:=by
      rw [←add_mul,hab,one_mul]
    constructor
    · linarith [mul_le_mul_of_nonneg_left hx.1 ha,mul_le_mul_of_nonneg_left hy.1 hb]
    · linarith [mul_le_mul_of_nonneg_left hx.2 ha,mul_le_mul_of_nonneg_left hy.2 hb]
  have hN:(interior (coreSlab m hm p)).Nonempty:=by
    let w:Space:=![physicalTranslation m p 0+(firstClock m hm+lastClock m hm)/2,0,0]
    have hw:w∈coreSlabInterior m hm p:=by
      change physicalTranslation m p 0+(firstClock m hm+lastClock m hm)/2∈
        Ioo (physicalTranslation m p 0+firstClock m hm) (physicalTranslation m p 0+lastClock m hm)
      constructor <;>linarith [firstClock_lt_lastClock m hm]
    exact ⟨w,interior_maximal (coreSlabInterior_subset m hm p) (coreSlabInterior_isOpen m hm p) hw⟩
  exact uniqueDiffOn_convex hc hN

theorem preparation_core_slab (m : ℕ) (hm : 0<m) (tau : ℝ) (p : Fin 2) (w : Space)
    (hw : w∈coreSlab m hm p) : preparationMap m hm (tau,w)=w := by
  have hq:(w 0,w 1).1-physicalTranslation m p 0∈Icc (firstClock m hm) (lastClock m hm):=by
    constructor <;>linarith [hw.1,hw.2]
  rw [preparationMap_formula,planarDelta_translated_core_zero m hm p (w 0,w 1) hq]
  ext i
  fin_cases i <;>simp

/-- Genuine full ambient jets, not false open zero germs at the two core walls. -/
theorem preparation_core_slab_jets (m : ℕ) (hm : 0<m) (tau : ℝ) (p : Fin 2) (k : ℕ) (w : Space)
    (hw : w∈coreSlab m hm p) :
    iteratedFDeriv ℝ k (fun x=>preparationMap m hm (tau,x)) w=iteratedFDeriv ℝ k (fun x : Space=>x) w := by
  have huniq:=coreSlab_uniqueDiffOn m hm p
  have hF:ContDiffAt ℝ k (fun x=>preparationMap m hm (tau,x)) w:=
    ((preparation_joint_smooth m hm).comp (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le (by simp)
  have hG:ContDiffAt ℝ k (fun x : Space=>x) w:=contDiffAt_id
  have heq:EqOn (fun x=>preparationMap m hm (tau,x)) (fun x : Space=>x) (coreSlab m hm p):=
    fun x hx=>preparation_core_slab m hm tau p x hx
  rw [←iteratedFDerivWithin_eq_iteratedFDeriv huniq hF hw,
    ←iteratedFDerivWithin_eq_iteratedFDeriv huniq hG hw]
  exact iteratedFDerivWithin_congr heq hw k

theorem preparation_core_slab_fderiv (m : ℕ) (hm : 0<m) (tau : ℝ) (p : Fin 2) (w : Space)
    (hw : w∈coreSlab m hm p) : fderiv ℝ (fun x=>preparationMap m hm (tau,x)) w=ContinuousLinearMap.id ℝ Space := by
  have huniq:=coreSlab_uniqueDiffOn m hm p w hw
  have hF:DifferentiableAt ℝ (fun x=>preparationMap m hm (tau,x)) w:=
    (((preparation_joint_smooth m hm).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) w
  have hG:DifferentiableAt ℝ (fun x : Space=>x) w:=differentiableAt_id
  have heq:EqOn (fun x=>preparationMap m hm (tau,x)) (fun x : Space=>x) (coreSlab m hm p):=
    fun x hx=>preparation_core_slab m hm tau p x hx
  have he:=fderivWithin_congr' (𝕜:=ℝ) heq hw
  rw [hF.fderivWithin huniq,hG.fderivWithin huniq] at he
  have hid : HasFDerivAt (fun x : Space=>x) (ContinuousLinearMap.id ℝ Space) w:=hasFDerivAt_id w
  exact he.trans hid.fderiv

theorem preparation_highcore_jets (m : ℕ) (hm : 0<m) (tau : ℝ) (p : Fin 2) (k : ℕ) (x : E2)
    (hs : x 0∈Icc (firstClock m hm) (lastClock m hm)) :
    iteratedFDeriv ℝ k (fun w=>preparationMap m hm (tau,w))
      (familyRibbon m hm p (carrierHeight m hm (heightLevel m hm)) x)=
    iteratedFDeriv ℝ k (fun w : Space=>w) (familyRibbon m hm p (carrierHeight m hm (heightLevel m hm)) x) :=
  preparation_core_slab_jets m hm tau p k _ (by
    change familyRibbon m hm p (carrierHeight m hm (heightLevel m hm)) x 0∈
      Icc (physicalTranslation m p 0+firstClock m hm) (physicalTranslation m p 0+lastClock m hm)
    rw [familyRibbon_coordinate_zero]
    constructor <;>linarith [hs.1,hs.2])

theorem preparation_highcore_fderiv (m : ℕ) (hm : 0<m) (tau : ℝ) (p : Fin 2) (x : E2)
    (hs : x 0∈Icc (firstClock m hm) (lastClock m hm)) :
    fderiv ℝ (fun w=>preparationMap m hm (tau,w))
      (familyRibbon m hm p (carrierHeight m hm (heightLevel m hm)) x)=ContinuousLinearMap.id ℝ Space :=
  preparation_core_slab_fderiv m hm tau p _ (by
    change familyRibbon m hm p (carrierHeight m hm (heightLevel m hm)) x 0∈
      Icc (physicalTranslation m p 0+firstClock m hm) (physicalTranslation m p 0+lastClock m hm)
    rw [familyRibbon_coordinate_zero]
    constructor <;>linarith [hs.1,hs.2])

theorem preparation_core_germ (m : ℕ) (hm : 0<m) (tau : ℝ) (p : Fin 2) (w : Space)
    (hw : w∈coreSlabInterior m hm p) :
    (fun x=>preparationMap m hm (tau,x))=ᶠ[𝓝 w](fun x : Space=>x) := by
  filter_upwards [(coreSlabInterior_isOpen m hm p).mem_nhds hw] with x hx
  exact preparation_core_slab m hm tau p x (coreSlabInterior_subset m hm p hx)

/-- The WHOLE actual lens disk is fixed on genuine open ambient neighborhoods. -/
theorem preparation_wholeLens_germ (m : ℕ) (hm : 0<m) (tau : ℝ) (c : LensIndex m)
    (q : StandardDiskManifold.Disk) :
    (fun w=>preparationMap m hm (tau,w))=ᶠ[𝓝 (lensSpaceDisk m hm c (heightLevel m hm) q)](fun w : Space=>w) := by
  have hb:familyRibbon m hm c.1 (carrierHeight m hm (heightLevel m hm))
      (DoubleTwistSeifertBandDomain.lensBandSourcePoint m hm c q)=lensSpaceDisk m hm c (heightLevel m hm) q:=
    (wholeLens_source_space m hm (heightLevel m hm) c q).2
  have hc:=wholeLens_clock_between m hm c q
  apply preparation_core_germ m hm tau c.1
  rw [←hb]
  change familyRibbon m hm c.1 (carrierHeight m hm (heightLevel m hm))
      (DoubleTwistSeifertBandDomain.lensBandSourcePoint m hm c q) 0∈
    Ioo (physicalTranslation m c.1 0+firstClock m hm) (physicalTranslation m c.1 0+lastClock m hm)
  rw [familyRibbon_coordinate_zero]
  constructor <;>linarith [hc.1,hc.2]

theorem preparation_wholeLens_fixed (m : ℕ) (hm : 0<m) (tau : ℝ) (c : LensIndex m)
    (q : StandardDiskManifold.Disk) :
    preparationMap m hm (tau,lensSpaceDisk m hm c (heightLevel m hm) q)=lensSpaceDisk m hm c (heightLevel m hm) q :=
  (preparation_wholeLens_germ m hm tau c q).eq_of_nhds

theorem preparation_wholeLens_jets (m : ℕ) (hm : 0<m) (tau : ℝ) (c : LensIndex m)
    (q : StandardDiskManifold.Disk) (k : ℕ) :
    iteratedFDeriv ℝ k (fun w=>preparationMap m hm (tau,w)) (lensSpaceDisk m hm c (heightLevel m hm) q)=
      iteratedFDeriv ℝ k (fun w : Space=>w) (lensSpaceDisk m hm c (heightLevel m hm) q) := by
  have hb:familyRibbon m hm c.1 (carrierHeight m hm (heightLevel m hm))
      (DoubleTwistSeifertBandDomain.lensBandSourcePoint m hm c q)=lensSpaceDisk m hm c (heightLevel m hm) q:=
    (wholeLens_source_space m hm (heightLevel m hm) c q).2
  rw [←hb]
  exact preparation_highcore_jets m hm tau c.1 k _
    ⟨(wholeLens_clock_between m hm c q).1.le,(wholeLens_clock_between m hm c q).2.le⟩

/-- Literal whole-source physical traversal, including both CLOSED box ends. -/
theorem preparedCurve_box_clock (m : ℕ) (hm : 0<m) (tau : ℝ) (p i : Fin 2) (s : ℝ)
    (hs : s∈Icc (-1) (width m-1)) :
    preparedCurve m hm (tau,Circle.exp (2*Real.pi/period m*traversalClock m (physicalBoxTraversal p i) s))=
      familyRibbon m hm p (profileAt m hm tau) (ribbonEdge i s) := by
  have hΓ:DoubleTwistSeifertBoundaryHeightTrack.boundaryTrack m hm
      (1,Circle.exp (2*Real.pi/period m*traversalClock m (physicalBoxTraversal p i) s))=
      familyRibbon m hm p (carrierHeight m hm (heightLevel m hm)) (ribbonEdge i s):=by
    rw [DoubleTwistSeifertBoundaryHeightTrack.boundaryTrack_one_box_source m hm _ _ (traversalClock_mem_box m _ s hs),
      physicalBoxTraversal_translation,physicalBoxTraversal_label,traversalClock_parameter]
    rfl
  rw [preparedCurve,hΓ]
  apply preparation_whole_box_ribbon m hm tau p
  change s∈Icc (-1) (width m-1) ∧|strandSign i|≤1
  exact ⟨hs,by fin_cases i <;>norm_num [strandSign]⟩

def rawPreparedCurve (m : ℕ) (hm : 0<m) (tau t : ℝ) : Space :=
  preparationMap m hm (tau,DoubleTwistSeifertBoundaryHeightTrack.rawBoundaryTrack m hm 1 t)

theorem preparedCurve_rawClock_Ico (m : ℕ) (hm : 0<m) (tau t : ℝ) (ht : t∈Ico (0:ℝ) (period m)) :
    preparedCurve m hm (tau,Circle.exp (2*Real.pi/period m*t))=rawPreparedCurve m hm tau t := by
  rw [preparedCurve,DoubleTwistSeifertBoundaryHeightTrack.boundaryTrack_scaled_exp m hm 1 t ht]
  rfl

theorem rawPreparedCurve_wrap (m : ℕ) (hm : 0<m) (tau : ℝ) :
    rawPreparedCurve m hm tau (period m)=rawPreparedCurve m hm tau 0 := by
  have hP:DoubleTwistSeifertBoundaryHeightTrack.rawBoundaryTrack m hm 1 (period m)=
      DoubleTwistSeifertBoundaryHeightTrack.rawBoundaryTrack m hm 1 0:=by
    rw [DoubleTwistSeifertBoundaryHeightTrack.rawBoundaryTrack,
      DoubleTwistSeifertBoundaryHeightTrack.rawBoundaryTrack,
      DoubleTwistSeifertBoundaryHeightTrack.rawDisplacement_right m hm (period m) (by linarith),
      DoubleTwistSeifertBoundaryHeightTrack.rawDisplacement_left m hm 0 (by norm_num)]
    simp only [smul_zero,add_zero]
    rw [rawCurve_right m (period m) (by linarith),rawCurve_left m 0 (by norm_num)]
    simp
  rw [rawPreparedCurve,hP]
  rfl

theorem preparedCurve_rawClock (m : ℕ) (hm : 0<m) (tau t : ℝ) (ht : t∈Icc (0:ℝ) (period m)) :
    preparedCurve m hm (tau,Circle.exp (2*Real.pi/period m*t))=rawPreparedCurve m hm tau t := by
  by_cases hP:t<period m
  · exact preparedCurve_rawClock_Ico m hm tau t ⟨ht.1,hP⟩
  · have he:t=period m:=by linarith [ht.2,le_of_not_gt hP]
    subst t
    have hexp:Circle.exp (2*Real.pi/period m*period m)=Circle.exp (2*Real.pi/period m*0):=by
      simpa only [zero_add] using (AddCircle.scaled_exp_map_periodic (T:=period m)) (0:ℝ)
    rw [hexp,rawPreparedCurve_wrap]
    exact preparedCurve_rawClock_Ico m hm tau 0 ⟨le_refl _,period_pos m⟩

theorem preparedCurve_rawClock_formula (m : ℕ) (hm : 0<m) (tau t : ℝ) (ht : t∈Icc (0:ℝ) (period m)) :
    preparedCurve m hm (tau,Circle.exp (2*Real.pi/period m*t))=
      preparationMap m hm (tau,rawCurve m t+DoubleTwistSeifertBoundaryHeightTrack.rawDisplacement m hm t) := by
  rw [preparedCurve_rawClock m hm tau t ht]
  simp only [rawPreparedCurve,DoubleTwistSeifertBoundaryHeightTrack.rawBoundaryTrack,
    Real.smoothTransition.one,one_smul]

/-- Actual all indexed roots, including the first and last CLOSED core walls. -/
theorem rootParameter_mem_core (m : ℕ) (hm : 0<m) (k : Fin (2*m)) :
    rootParameter m k∈Icc (firstClock m hm) (lastClock m hm) := by
  have h0:0≤(k.val:ℝ):=Nat.cast_nonneg _
  have htop:(k.val:ℝ)+1≤2*(m:ℝ):=by
    exact_mod_cast (show k.val+1≤2*m from by have h:=k.isLt;omega)
  have h1:(k.val:ℝ)≤2*(m:ℝ)-1:=by linarith [htop]
  rw [firstClock_eq,lastClock_eq]
  dsimp [rootParameter]
  constructor <;>linarith

theorem preparedCurve_highcore (m : ℕ) (hm : 0<m) (tau : ℝ) (p i : Fin 2) (s : ℝ)
    (hs : s∈Icc (firstClock m hm) (lastClock m hm)) :
    preparedCurve m hm (tau,Circle.exp (2*Real.pi/period m*traversalClock m (physicalBoxTraversal p i) s))=
      constantRibbon m hm p (heightLevel m hm) (ribbonEdge i s) := by
  have hΓ:=DoubleTwistSeifertBoundaryHeightTrack.boundaryTrack_highcore m hm p i s hs
  have hw:DoubleTwistSeifertBoundaryHeightTrack.boundaryTrack m hm
      (1,Circle.exp (2*Real.pi/period m*traversalClock m (physicalBoxTraversal p i) s))∈coreSlab m hm p:=by
    rw [hΓ]
    change physicalTranslation m p 0+s∈Icc (physicalTranslation m p 0+firstClock m hm) (physicalTranslation m p 0+lastClock m hm)
    constructor <;>linarith [hs.1,hs.2]
  rw [preparedCurve,preparation_core_slab m hm tau p _ hw,hΓ]
  rfl

theorem preparedCurve_sourcePoint_fixed (m : ℕ) (hm : 0<m) (tau : ℝ) (q : CrossingIndex m) (i : Fin 2) :
    preparedCurve m hm (tau,DoubleTwistCrossingIndex.sourcePoint m q i)=
      DoubleTwistSeifertBoundaryHeightTrack.boundaryTrack m hm (1,DoubleTwistCrossingIndex.sourcePoint m q i) := by
  change preparedCurve m hm (tau,Circle.exp (2*Real.pi/period m*traversalClock m (physicalBoxTraversal q.1 i) (rootParameter m q.2)))=
    DoubleTwistSeifertBoundaryHeightTrack.boundaryTrack m hm
      (1,Circle.exp (2*Real.pi/period m*traversalClock m (physicalBoxTraversal q.1 i) (rootParameter m q.2)))
  rw [preparedCurve_highcore m hm tau q.1 i _ (rootParameter_mem_core m hm q.2),
    DoubleTwistSeifertBoundaryHeightTrack.boundaryTrack_highcore m hm q.1 i _ (rootParameter_mem_core m hm q.2)]
  rfl

theorem preparedCurve_indexed_height (m : ℕ) (hm : 0<m) (tau : ℝ) (q : CrossingIndex m) (i : Fin 2) :
    preparedCurve m hm (tau,DoubleTwistCrossingIndex.sourcePoint m q i) 2=
      DoubleTwistCrossingIndex.actualHeight m (DoubleTwistCrossingIndex.sourcePoint m q i)+heightLevel m hm := by
  rw [preparedCurve_sourcePoint_fixed]
  have h:=DoubleTwistSeifertBoundaryHeightTrack.height_sourcePoint m hm 1 q i
  change DoubleTwistSeifertBoundaryHeightTrack.boundaryTrack m hm (1,DoubleTwistCrossingIndex.sourcePoint m q i) 2=_ at h
  rw [Real.smoothTransition.one,one_mul,
    carrierHeight_eq_H m hm _ _ (rootParameter_mem_core m hm q.2)] at h
  exact h

theorem preparedCurve_indexed_crossing_difference (m : ℕ) (hm : 0<m) (tau : ℝ) (q : CrossingIndex m) :
    preparedCurve m hm (tau,DoubleTwistCrossingIndex.sourcePoint m q 0) 2-
      preparedCurve m hm (tau,DoubleTwistCrossingIndex.sourcePoint m q 1) 2=
    DoubleTwistCrossingIndex.actualHeight m (DoubleTwistCrossingIndex.sourcePoint m q 0)-
      DoubleTwistCrossingIndex.actualHeight m (DoubleTwistCrossingIndex.sourcePoint m q 1) := by
  rw [preparedCurve_indexed_height,preparedCurve_indexed_height]
  ring

theorem preparedCurve_all_double_height_difference (m : ℕ) (hm : 0<m) (tau : ℝ) (x y : Circle)
    (hne : x≠y) (hxy : PlanarLift.projection (preparedCurve m hm (tau,x))=
      PlanarLift.projection (preparedCurve m hm (tau,y))) :
    preparedCurve m hm (tau,x) 2-preparedCurve m hm (tau,y) 2=
      DoubleTwistCrossingIndex.actualHeight m x-DoubleTwistCrossingIndex.actualHeight m y := by
  have hp:(DoubleTwistDiagram.actualDiagram m).curve x=(DoubleTwistDiagram.actualDiagram m).curve y:=by
    rw [←congrFun (preparedCurve_projection m hm tau) x,←congrFun (preparedCurve_projection m hm tau) y]
    exact hxy
  obtain ⟨q,hq|hq⟩:=(DoubleTwistDiagram.actualDiagram_double_iff m x y).mp ⟨hne,hp⟩
  · rcases hq with ⟨rfl,rfl⟩
    exact preparedCurve_indexed_crossing_difference m hm tau q
  · rcases hq with ⟨rfl,rfl⟩
    have h:=preparedCurve_indexed_crossing_difference m hm tau q
    linarith

/-- Closed support stays in the two true exterior half-cell slivers. -/
theorem heightDelta_tsupport_slivers (m : ℕ) (hm : 0<m) :
    tsupport (heightDelta m hm)⊆Icc (firstGapClock m hm) (firstClock m hm)∪
      Icc (lastClock m hm) (lastGapClock m hm) := by
  apply closure_minimal _ (isClosed_Icc.union isClosed_Icc)
  intro s hs
  have hI:=heightDelta_support_interval m hm hs
  rcases lt_or_ge s (firstClock m hm) with hL|hL
  · exact Or.inl ⟨hI.1.le,hL.le⟩
  · have hR:lastClock m hm<s:=by
      by_contra hn
      exact hs (heightDelta_core m hm s ⟨hL,le_of_not_gt hn⟩)
    exact Or.inr ⟨hR.le,hI.2.le⟩

/-- TRUE near-root inverse equality on the whole closed Delta support. -/
theorem heightDelta_tsupport_inverse (m : ℕ) (hm : 0<m) (s : ℝ)
    (hs : s∈tsupport (heightDelta m hm)) :
    ∃k : Fin (2*m), (k=zeroHalf m hm ∨k=lastHalf m hm) ∧
      actualInverse m k (cosineCoordinate m s)=s := by
  have hc:=heightDelta_tsupport_cosine m hm hs
  rcases heightDelta_tsupport_slivers m hm hs with hL|hR
  · refine ⟨zeroHalf m hm,Or.inl rfl,?_⟩
    have hsH:s∈Icc (0:ℝ) (1/2):=by
      constructor <;>linarith [hL.1,hL.2,(firstGapClock_bounds m hm).1,firstClock_eq m hm]
    have hv:cosineCoordinate m s∈Icc (0:ℝ) (4*targetRadius m (zeroHalf m hm)):=by
      refine ⟨hc.1,?_⟩
      change cosineCoordinate m s≤4*firstRadius m hm
      linarith [hc.2,footprintGap_le_firstRadius_half m hm,firstRadius_pos m hm]
    rw [←firstInverse_eq_actualInverse m hm _ hv,
      cosine_firstCell m hm s ⟨hsH.1,by linarith [hsH.2]⟩,firstInverse_halfCos s hsH]
  · refine ⟨lastHalf m hm,Or.inr rfl,?_⟩
    have hsH:2*(m:ℝ)-s∈Icc (0:ℝ) (1/2):=by
      constructor <;>linarith [hR.1,hR.2,(lastGapClock_bounds m hm).2,lastClock_eq m hm]
    have hv:cosineCoordinate m s∈Icc (0:ℝ) (4*targetRadius m (lastHalf m hm)):=by
      refine ⟨hc.1,?_⟩
      change cosineCoordinate m s≤4*lastRadius m hm
      linarith [hc.2,footprintGap_le_lastRadius_half m hm,lastRadius_pos m hm]
    rw [←lastInverse_eq_actualInverse m hm _ hv,lastInverse,
      cosine_lastCell m hm s ⟨by linarith [hsH.2],by linarith [hsH.1]⟩,
      firstInverse_halfCos _ hsH]
    ring

/-- Small actual cosine values lie inside the genuinely removed old crossing-source cut. -/
theorem strandPortalClock_small_in_cut (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (v : ℝ)
    (hv : |v|<3*targetRadius m q.2/2) :
    traversalClock m (physicalBoxTraversal q.1 i) (actualInverse m q.2 v)∈
      Ioo (beforeClock m q i) (afterClock m q i) := by
  let t:=strandSign i*v/capSourceDirection m q
  have harg:strandSign i*capSourceDirection m q*t=v:=by
    dsimp [t]
    field_simp [capSourceDirection_ne_zero m q]
    fin_cases i <;>norm_num [strandSign]
  have habs:|capSourceDirection m q*t|=|v|:=by
    have ht:capSourceDirection m q*t=strandSign i*v:=by
      dsimp [t]
      field_simp [capSourceDirection_ne_zero m q]
    rw [ht,abs_mul]
    have hi:|strandSign i|=1:=by fin_cases i <;>norm_num [strandSign]
    rw [hi,one_mul]
  have hT:=portalTime_pos m q
  have hD:0< |capSourceDirection m q|:=abs_pos.mpr (capSourceDirection_ne_zero m q)
  have hscaled:|capSourceDirection m q| *portalTime m q=3*targetRadius m q.2/2:=by
    simpa only [abs_mul,abs_of_pos hT] using portalTime_scaled_abs m q
  have htab:|t|<portalTime m q:=by
    have hmul:|capSourceDirection m q| * |t|< |capSourceDirection m q| * portalTime m q:=by
      rw [←abs_mul,habs,hscaled]
      exact hv
    nlinarith [hmul]
  have htI:t∈Ioo (-(2*portalTime m q)) (2*portalTime m q):=by
    have ht:=abs_lt.mp htab
    constructor <;>linarith [ht.1,ht.2]
  have hbI:-portalTime m q∈Ioo (-(2*portalTime m q)) (2*portalTime m q):=by constructor <;>linarith
  have haI:portalTime m q∈Ioo (-(2*portalTime m q)) (2*portalTime m q):=by constructor <;>linarith
  have hb:beforeClock m q i=strandPortalClock m q i (-portalTime m q):=
    incomingPortalClock_eq_strand_before m q i _ (by linarith) (neg_portalTime_collar m q)
  have ha:afterClock m q i=strandPortalClock m q i (portalTime m q):=by
    simpa only [afterClock,Fin.rev_rev] using
      incomingPortalClock_eq_strand_after m q (Fin.rev i) _ hT (portalTime_collar m q)
  have he:strandPortalClock m q i t=traversalClock m (physicalBoxTraversal q.1 i) (actualInverse m q.2 v):=by
    rw [strandPortalClock,harg]
  rw [←he,hb,ha]
  exact ⟨strandPortalClock_strictMonoOn m q i hbI htI (abs_lt.mp htab).1,
    strandPortalClock_strictMonoOn m q i htI haI (abs_lt.mp htab).2⟩

/-- Exact fundamental-clock injection with strict half-open period guards. -/
theorem clockExp_injOn_fundamental (m : ℕ) :
    InjOn (fun t : ℝ=>Circle.exp (2*Real.pi/period m*t)) (Ico (0:ℝ) (period m)) := by
  have hC:0<2*Real.pi/period m:=div_pos (by positivity) (period_pos m)
  have hCP:2*Real.pi/period m*period m=2*Real.pi:=div_mul_cancel₀ _ (period_pos m).ne'
  intro t ht u hu heq
  apply mul_left_cancel₀ hC.ne'
  rcases le_total t u with htu|hut
  · have hle:2*Real.pi/period m*t≤2*Real.pi/period m*u:=mul_le_mul_of_nonneg_left htu hC.le
    have hlen:2*Real.pi/period m*u-2*Real.pi/period m*t<2*Real.pi:=by
      have h1:=mul_lt_mul_of_pos_left hu.2 hC
      have h2:=mul_nonneg hC.le ht.1
      nlinarith [hCP]
    exact Circle.exp_injOn_Icc hlen ⟨le_refl _,hle⟩ ⟨hle,le_refl _⟩ heq
  · have hle:2*Real.pi/period m*u≤2*Real.pi/period m*t:=mul_le_mul_of_nonneg_left hut hC.le
    have hlen:2*Real.pi/period m*t-2*Real.pi/period m*u<2*Real.pi:=by
      have h1:=mul_lt_mul_of_pos_left ht.2 hC
      have h2:=mul_nonneg hC.le hu.1
      nlinarith [hCP]
    exact (Circle.exp_injOn_Icc hlen ⟨le_refl _,hle⟩ ⟨hle,le_refl _⟩ heq.symm).symm

/-- Actual CL adapter between raw planar coordinates and the native product plane. -/
def planePair : (Fin 2→ℝ)≃L[ℝ]PairPlane:=ContinuousLinearEquiv.finTwoArrow ℝ ℝ

@[simp] theorem planePair_apply (q : Fin 2→ℝ) : planePair q=(q 0,q 1) := rfl

theorem deltaTerm_zero_germ (m : ℕ) (hm : 0<m) (p : Fin 2) (q : PairPlane)
    (hq : q.1-physicalTranslation m p 0∉tsupport (heightDelta m hm)) :
    deltaTerm m hm p=ᶠ[𝓝 q](fun _ : PairPlane=>(0:ℝ)) := by
  have hU:IsOpen {z : PairPlane | z.1-physicalTranslation m p 0∉tsupport (heightDelta m hm)}:=
    (isClosed_tsupport (heightDelta m hm)).isOpen_compl.preimage (continuous_fst.sub continuous_const)
  filter_upwards [hU.mem_nhds hq] with z hz
  have hd:heightDelta m hm (z.1-physicalTranslation m p 0)=0:=by
    by_contra hn
    exact hz (subset_tsupport _ hn)
  simp only [deltaTerm,hd,zero_mul]

theorem planarDelta_zero_germ (m : ℕ) (hm : 0<m) (q : PairPlane)
    (hq : ∀p : Fin 2,q.1-physicalTranslation m p 0∉tsupport (heightDelta m hm)) :
    planarDelta m hm=ᶠ[𝓝 q](fun _ : PairPlane=>(0:ℝ)) := by
  have h0:=deltaTerm_zero_germ m hm 0 q (hq 0)
  have h1:=deltaTerm_zero_germ m hm 1 q (hq 1)
  filter_upwards [h0,h1] with z hz0 hz1
  simp only [planarDelta,Fin.sum_univ_two,hz0,hz1,add_zero]

def planarZeroOpen (m : ℕ) (hm : 0<m) : Set PairPlane:=interior {q | planarDelta m hm q=0}

theorem planarZeroOpen_isOpen (m : ℕ) (hm : 0<m) : IsOpen (planarZeroOpen m hm):=isOpen_interior

theorem planarZeroOpen_eq_zero (m : ℕ) (hm : 0<m) (q : PairPlane) (hq : q∈planarZeroOpen m hm) :
    planarDelta m hm q=0:=by
  have h : q∈{z : PairPlane | planarDelta m hm z=0}:=interior_subset hq
  exact h

theorem planarZeroOpen_mem_of_germ (m : ℕ) (hm : 0<m) (q : PairPlane)
    (hq : planarDelta m hm=ᶠ[𝓝 q](fun _ : PairPlane=>(0:ℝ))) : q∈planarZeroOpen m hm :=
  mem_interior_iff_mem_nhds.mpr hq

/-- An actual open y-support exclusion also gives a full product zero germ. -/
theorem deltaTerm_zero_germ_y (m : ℕ) (hm : 0<m) (p : Fin 2) (q : PairPlane)
    (hq : 3*footprintGap m hm/4 < |q.2-physicalTranslation m p 1|) :
    deltaTerm m hm p=ᶠ[𝓝 q](fun _ : PairPlane=>(0:ℝ)) := by
  have hU:IsOpen {z : PairPlane | 3*footprintGap m hm/4 < |z.2-physicalTranslation m p 1|}:=
    isOpen_lt continuous_const (continuous_snd.sub continuous_const).abs
  filter_upwards [hU.mem_nhds hq] with z hz
  rw [deltaTerm,yCutoff_zero m hm _ hz.le,mul_zero]

theorem planarDelta_zero_germ_either (m : ℕ) (hm : 0<m) (q : PairPlane)
    (hq : ∀p : Fin 2,q.1-physicalTranslation m p 0∉tsupport (heightDelta m hm) ∨
      3*footprintGap m hm/4 < |q.2-physicalTranslation m p 1|) :
    planarDelta m hm=ᶠ[𝓝 q](fun _ : PairPlane=>(0:ℝ)) := by
  have hterm:∀p : Fin 2,deltaTerm m hm p=ᶠ[𝓝 q](fun _ : PairPlane=>(0:ℝ)):=by
    intro p
    rcases hq p with hx|hy
    · exact deltaTerm_zero_germ m hm p q hx
    · exact deltaTerm_zero_germ_y m hm p q hy
  filter_upwards [hterm 0,hterm 1] with z hz0 hz1
  simp only [planarDelta,Fin.sum_univ_two,hz0,hz1,add_zero]

/-- The planar zero neighborhood pulls back to one true ambient open set. -/
def preparationZeroOpen (m : ℕ) (hm : 0<m) : Set Space:=
  {w | (w 0,w 1)∈planarZeroOpen m hm}

theorem preparationZeroOpen_isOpen (m : ℕ) (hm : 0<m) : IsOpen (preparationZeroOpen m hm):=
  (planarZeroOpen_isOpen m hm).preimage ((continuous_apply 0).prodMk (continuous_apply 1))

theorem preparationZeroOpen_fixed (m : ℕ) (hm : 0<m) (tau : ℝ) (w : Space)
    (hw : w∈preparationZeroOpen m hm) : preparationMap m hm (tau,w)=w := by
  have hd:=planarZeroOpen_eq_zero m hm (w 0,w 1) hw
  rw [preparationMap_formula,hd]
  ext i
  fin_cases i <;>simp

theorem preparationZeroOpen_inverse_fixed (m : ℕ) (hm : 0<m) (tau : ℝ) (w : Space)
    (hw : w∈preparationZeroOpen m hm) : preparationInverse m hm (tau,w)=w := by
  have h:=preparation_inverse_left m hm tau w
  rwa [preparationZeroOpen_fixed m hm tau w hw] at h

theorem preparationZeroOpen_germ (m : ℕ) (hm : 0<m) (tau : ℝ) (w : Space)
    (hw : w∈preparationZeroOpen m hm) :
    (fun x=>preparationMap m hm (tau,x))=ᶠ[𝓝 w](fun x : Space=>x) := by
  filter_upwards [(preparationZeroOpen_isOpen m hm).mem_nhds hw] with x hx
  exact preparationZeroOpen_fixed m hm tau x hx

theorem preparationZeroOpen_inverse_germ (m : ℕ) (hm : 0<m) (tau : ℝ) (w : Space)
    (hw : w∈preparationZeroOpen m hm) :
    (fun x=>preparationInverse m hm (tau,x))=ᶠ[𝓝 w](fun x : Space=>x) := by
  filter_upwards [(preparationZeroOpen_isOpen m hm).mem_nhds hw] with x hx
  exact preparationZeroOpen_inverse_fixed m hm tau x hx

/-- Closed Delta support is strictly inside the four active physical phase clocks. -/
theorem delta_clock_in_active (m : ℕ) (hm : 0<m) (p i : Fin 2) (s : ℝ)
    (hs : s∈tsupport (heightDelta m hm)) :
    traversalClock m (physicalBoxTraversal p i) s∈
      DoubleTwistSeifertBoundaryHeightTrack.activeSourceClocks m := by
  have hb:=heightDelta_tsupport_interval m hm hs
  have hs0:0<s:=lt_of_lt_of_le (firstGapClock_bounds m hm).1 hb.1
  have hs1:s<2*(m:ℝ):=lt_of_le_of_lt hb.2 (lastGapClock_bounds m hm).2
  apply mem_iUnion.mpr
  refine ⟨physicalBoxTraversal p i,?_⟩
  fin_cases p <;>fin_cases i <;>norm_num [physicalBoxTraversal,traversalClock,boxStart,width] <;>
    constructor <;>linarith

/-- Exhaustive actual source recovery on the small planar Delta support. -/
theorem actual_curve_delta_source_recovery (m : ℕ) (hm : 0<m) (z : Circle) (p : Fin 2)
    (hs : projectedCurve m z 0-physicalTranslation m p 0∈tsupport (heightDelta m hm))
    (hy : |projectedCurve m z 1-physicalTranslation m p 1|≤3*footprintGap m hm/4) :
    ∃k : Fin (2*m), ∃i : Fin 2,
      z=Circle.exp (2*Real.pi/period m*traversalClock m (physicalBoxTraversal p i)
        (projectedCurve m z 0-physicalTranslation m p 0)) ∧
      traversalClock m (physicalBoxTraversal p i) (projectedCurve m z 0-physicalTranslation m p 0)∈Ico 0 (period m) ∧
      traversalClock m (physicalBoxTraversal p i) (projectedCurve m z 0-physicalTranslation m p 0)∈
        Ioo (beforeClock m (p,k) i) (afterClock m (p,k) i) ∧
      traversalClock m (physicalBoxTraversal p i) (projectedCurve m z 0-physicalTranslation m p 0)∈
        DoubleTwistSeifertBoundaryHeightTrack.activeSourceClocks m := by
  let s:=projectedCurve m z 0-physicalTranslation m p 0
  obtain ⟨k,hk,hinv⟩:=heightDelta_tsupport_inverse m hm s hs
  have hsource:s∈(cosineChart m k).source:=by
    rw [←hinv]
    exact actualInverse_mem_source m k _
  have hwindow:=cosineChart_source_range m k hsource
  have hx:|projectedCurve m z 0-crossingLocation m (p,k) 0|<1/4:=by
    change |projectedCurve m z 0-(physicalTranslation m p 0+rootParameter m k)|<1/4
    apply abs_lt.mpr
    dsimp [s] at hwindow
    constructor <;>linarith [hwindow.1,hwindow.2]
  have hy':|projectedCurve m z 1-crossingLocation m (p,k) 1|<1/4:=by
    change |projectedCurve m z 1-physicalTranslation m p 1|<1/4
    linarith [footprintGap_le_small m hm]
  obtain ⟨i,hbox,hexp,_,_⟩:=DoubleTwistCrossingNeighborhood.projectedCurve_quarterRectangle_source m (p,k) z hx hy'
  have hR:footprintGap m hm≤targetRadius m k/2:=by
    rcases hk with rfl|rfl
    · exact footprintGap_le_firstRadius_half m hm
    · exact footprintGap_le_lastRadius_half m hm
  have hc:=heightDelta_tsupport_cosine m hm hs
  have hcabs:|cosineCoordinate m s|<3*targetRadius m k/2:=by
    rw [abs_of_nonneg hc.1]
    linarith [hc.2,targetRadius_pos m k]
  refine ⟨k,i,hexp,DoubleTwistEmbedding.box_source_mem_Ico m _ _ ⟨hbox.1.le,hbox.2.le⟩,?_,delta_clock_in_active m hm p i s hs⟩
  simpa only [hinv] using strandPortalClock_small_in_cut m (p,k) i (cosineCoordinate m s) hcabs

/-- Every surviving actual old source has a full planar zero neighborhood. -/
theorem oldArc_planar_zero_germ (m : ℕ) (hm : 0<m) (d : CrossingDart m) (u : ℝ)
    (hu : u∈Icc (0:ℝ) 1) :
    planarDelta m hm=ᶠ[𝓝 (planePair (oldArc m d u))](fun _ : PairPlane=>(0:ℝ)) := by
  apply planarDelta_zero_germ_either
  intro p
  by_cases hx:(planePair (oldArc m d u)).1-physicalTranslation m p 0∈tsupport (heightDelta m hm)
  · right
    by_contra hy
    have hy':|(planePair (oldArc m d u)).2-physicalTranslation m p 1|≤3*footprintGap m hm/4:=le_of_not_gt hy
    let t:=oldClock m d u
    let z:=Circle.exp (2*Real.pi/period m*reducedClock m t)
    have he:oldArc m d u=projectedCurve m z:=by
      dsimp [oldArc,clockCurve,z,t]
      rw [clockExp_reducedClock]
    rw [he] at hx hy'
    obtain ⟨k,i,hexp,hclock,hcut,_⟩:=actual_curve_delta_source_recovery m hm z p hx hy'
    have hI:=oldClock_mem_interval m d u hu
    have hred:=reducedClock_mem_Ico m d t hI
    have heclock:reducedClock m t=traversalClock m (physicalBoxTraversal p i)
        (projectedCurve m z 0-physicalTranslation m p 0):=
      clockExp_injOn_fundamental m hred hclock hexp
    apply oldInterval_reducedClock_not_mem_cut m d ((p,k),i) t hI
    rwa [heclock]
  · exact Or.inl hx

/-- The OTHER physical translation has no closed Delta support on the whole box strip. -/
theorem otherBoxClock_not_tsupport (m : ℕ) (hm : 0<m) (p q : Fin 2) (hpq : p≠q) (s : ℝ)
    (hs : s∈Icc (-1) (width m-1)) :
    physicalTranslation m p 0+s-physicalTranslation m q 0∉tsupport (heightDelta m hm) := by
  intro hn
  have hb:=heightDelta_tsupport_interval m hm hn
  have hL:0<firstGapClock m hm:=(firstGapClock_bounds m hm).1
  have hR:lastGapClock m hm<2*(m:ℝ):=(lastGapClock_bounds m hm).2
  fin_cases p <;>fin_cases q
  · exact hpq rfl
  · norm_num [physicalTranslation,width] at hb hs
    linarith [hb.1,hs.2]
  · norm_num [physicalTranslation,width] at hb hs
    linarith [hb.2,hs.1]
  · exact hpq rfl

/-- Genuine closed padded cap coordinates avoid the SAME planar Delta, not only their axes. -/
theorem paddedCap_planar_zero_germ (m : ℕ) (hm : 0<m) (a : Fin 4) (q : PairPlane)
    (hq : q∈closedEndRectangle m hm a) :
    planarDelta m hm=ᶠ[𝓝 (planePair (endPlaneForward m hm a q))](fun _ : PairPlane=>(0:ℝ)) := by
  have hc:=closedEndRectangle_valid m hm a q hq
  have hsR:=cosineChart_source_range m (endRoot m hm a) hc.1.2.1
  have hs: endPhaseParameter m hm a q∈Icc (-1) (width m-1):=by
    have h0:0≤((endRoot m hm a).val:ℝ):=Nat.cast_nonneg _
    have htop:((endRoot m hm a).val:ℝ)+1≤2*(m:ℝ):=by
      exact_mod_cast (show (endRoot m hm a).val+1≤2*m from by have h:=(endRoot m hm a).isLt;omega)
    dsimp [rootParameter] at hsR
    dsimp [width]
    constructor <;>linarith [hsR.1,hsR.2]
  have hown:endPhaseParameter m hm a q∉tsupport (heightDelta m hm):=by
    intro hn
    have hb:=heightDelta_tsupport_interval m hm hn
    rcases closedEndRectangle_clock_gap m hm a q hq with hL|hR
    · linarith [hb.1]
    · linarith [hb.2]
  apply planarDelta_zero_germ
  intro p
  have hX:(planePair (endPlaneForward m hm a q)).1=
      physicalTranslation m (endBox m hm a) 0+endPhaseParameter m hm a q:=by
    simp only [planePair_apply,endPlaneForward,Matrix.cons_val_zero,endPhaseParameter]
    ring
  rw [hX]
  by_cases hp:p=endBox m hm a
  · subst p
    simpa only [add_sub_cancel_left] using hown
  · exact otherBoxClock_not_tsupport m hm (endBox m hm a) p (Ne.symm hp) _ hs

/-- Both closed full-cap endpoints are inside the ACTUAL padded rectangle. -/
theorem fullCap_axis_mem_padded (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : |y|≤3*endRadius m hm a/2) : (y,0)∈closedEndRectangle m hm a := by
  have hp:=fullEndWindow_spec m hm a
  change y∈Icc _ _ ∧(0:ℝ)∈Icc _ _
  have hab:=abs_le.mp hy
  constructor <;>constructor <;>linarith [hab.1,hab.2,hp.1,hp.2.2.1]

/-- Literal whole closed cap with its genuine planar open zero neighborhood. -/
theorem fullCap_planar_zero_germ (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : |y|≤3*endRadius m hm a/2) :
    planarDelta m hm=ᶠ[𝓝 (planePair (localCapPoint m hm a y 0))](fun _ : PairPlane=>(0:ℝ)) := by
  rw [←endPlaneForward_localCapPoint m hm a y 0 (by linarith [endRadius_pos m hm a])]
  exact paddedCap_planar_zero_germ m hm a (y,0) (fullCap_axis_mem_padded m hm a y hy)

/-- WHOLE actual outer Circle, from all closed old/cap sources including wraps. -/
theorem outerCircle_mem_planarZeroOpen (m : ℕ) (hm : 0<m) (z : Circle) :
    planePair (DoubleTwistSeifertCircles.actualSeifertCircle m hm none z)∈planarZeroOpen m hm := by
  have hr:DoubleTwistSeifertCircles.actualSeifertCircle m hm none z∈
      range (DoubleTwistSeifertCircles.actualSeifertCircle m hm none):=mem_range_self z
  rw [outerCircle_range_eq_four_pieces] at hr
  rcases hr with h|h
  · obtain ⟨a,ha⟩:=mem_iUnion.mp h
    obtain ⟨u,hu,he⟩:=ha
    rw [←he]
    exact planarZeroOpen_mem_of_germ m hm _ (oldArc_planar_zero_germ m hm _ u hu)
  · obtain ⟨a,ha⟩:=mem_iUnion.mp h
    rw [outerCapImage_eq_localCap_image] at ha
    obtain ⟨y,hy,he⟩:=ha
    rw [←he]
    exact planarZeroOpen_mem_of_germ m hm _ (fullCap_planar_zero_germ m hm a y (abs_le.mpr hy))

/-- One actual ambient OPEN zero set contains the entire original outer spatial boundary. -/
theorem preparation_outer_mem_zeroOpen (m : ℕ) (hm : 0<m) (z : Circle) :
    DoubleTwistSeifertGlobalBridgeCut.spatialCurve m hm z∈preparationZeroOpen m hm := by
  change planePair (DoubleTwistSeifertCircles.actualSeifertCircle m hm none z)∈planarZeroOpen m hm
  exact outerCircle_mem_planarZeroOpen m hm z

theorem preparation_outer_fixed (m : ℕ) (hm : 0<m) (tau : ℝ) (z : Circle) :
    preparationMap m hm (tau,DoubleTwistSeifertGlobalBridgeCut.spatialCurve m hm z)=
      DoubleTwistSeifertGlobalBridgeCut.spatialCurve m hm z :=
  preparationZeroOpen_fixed m hm tau _ (preparation_outer_mem_zeroOpen m hm z)

theorem preparation_outer_inverse_fixed (m : ℕ) (hm : 0<m) (tau : ℝ) (z : Circle) :
    preparationInverse m hm (tau,DoubleTwistSeifertGlobalBridgeCut.spatialCurve m hm z)=
      DoubleTwistSeifertGlobalBridgeCut.spatialCurve m hm z :=
  preparationZeroOpen_inverse_fixed m hm tau _ (preparation_outer_mem_zeroOpen m hm z)

theorem preparation_outer_germ (m : ℕ) (hm : 0<m) (tau : ℝ) (z : Circle) :
    (fun w=>preparationMap m hm (tau,w))=ᶠ[𝓝 (DoubleTwistSeifertGlobalBridgeCut.spatialCurve m hm z)](fun w : Space=>w) :=
  preparationZeroOpen_germ m hm tau _ (preparation_outer_mem_zeroOpen m hm z)

theorem preparation_outer_jets (m : ℕ) (hm : 0<m) (tau : ℝ) (k : ℕ) (z : Circle) :
    iteratedFDeriv ℝ k (fun w=>preparationMap m hm (tau,w))
      (DoubleTwistSeifertGlobalBridgeCut.spatialCurve m hm z)=
      iteratedFDeriv ℝ k (fun w : Space=>w) (DoubleTwistSeifertGlobalBridgeCut.spatialCurve m hm z) :=
  ((preparation_outer_germ m hm tau z).iteratedFDeriv ℝ k).eq_of_nhds

/-- Full original raw sources outside the four active clocks have actual zero germs. -/
theorem rawClock_off_active_zero_germ (m : ℕ) (hm : 0<m) (t : ℝ)
    (ht : t∈Ico (0:ℝ) (period m))
    (ho : t∉DoubleTwistSeifertBoundaryHeightTrack.activeSourceClocks m) :
    planarDelta m hm=ᶠ[𝓝 (planePair (projectedCurve m (Circle.exp (2*Real.pi/period m*t))))]
      (fun _ : PairPlane=>(0:ℝ)) := by
  apply planarDelta_zero_germ_either
  intro p
  by_cases hx:projectedCurve m (Circle.exp (2*Real.pi/period m*t)) 0-physicalTranslation m p 0∈tsupport (heightDelta m hm)
  · right
    by_contra hy
    have hy':|projectedCurve m (Circle.exp (2*Real.pi/period m*t)) 1-physicalTranslation m p 1|≤3*footprintGap m hm/4:=le_of_not_gt hy
    obtain ⟨_,i,hexp,hclock,_,hactive⟩:=actual_curve_delta_source_recovery m hm _ p hx hy'
    have he:t=traversalClock m (physicalBoxTraversal p i)
        (projectedCurve m (Circle.exp (2*Real.pi/period m*t)) 0-physicalTranslation m p 0):=
      clockExp_injOn_fundamental m ht hclock hexp
    exact ho (he.symm ▸ hactive)
  · exact Or.inl hx

/-- Literal new whole-source equality on the exterior runs/corners, not an endpoint isotopy assertion. -/
theorem preparedCurve_off_active_clock (m : ℕ) (hm : 0<m) (tau t : ℝ)
    (ht : t∈Ico (0:ℝ) (period m))
    (ho : t∉DoubleTwistSeifertBoundaryHeightTrack.activeSourceClocks m) :
    preparedCurve m hm (tau,Circle.exp (2*Real.pi/period m*t))=rawCurve m t := by
  have hq:(rawCurve m t 0,rawCurve m t 1)∈planarZeroOpen m hm:=by
    have h:=planarZeroOpen_mem_of_germ m hm _ (rawClock_off_active_zero_germ m hm t ht ho)
    rw [projectedCurve_scaled_exp m t ht] at h
    exact h
  rw [preparedCurve,DoubleTwistSeifertBoundaryHeightTrack.boundaryTrack_off_activeSourceClocks m hm 1 t ht ho]
  exact preparationZeroOpen_fixed m hm tau _ hq

/-- Each CLOSED original labelled box interval is the SAME newly profiled ribbon edge. -/
theorem preparedCurve_raw_box (m : ℕ) (hm : 0<m) (tau : ℝ) (b : Fin 4) (t : ℝ)
    (ht : t∈Icc (boxStart m b) (boxStart m b+width m)) :
    preparedCurve m hm (tau,Circle.exp (2*Real.pi/period m*t))=
      boxTranslation m b+SplitTwistRibbon.ribbonMap (fullPhase m)
        (profileAt m hm tau) (splitBeta m hm) (ribbonEdge (boxLabel b) (boxParameter m b t)) := by
  have hs:boxParameter m b t∈Icc (-1) (width m-1):=by
    fin_cases b <;>norm_num [boxParameter,boxStart,boxPhaseStart,boxOrientation] at ht ⊢ <;>
      constructor <;>linarith [ht.1,ht.2]
  fin_cases b
  · have h:=preparedCurve_box_clock m hm tau 0 0 (boxParameter m 0 t) hs
    change preparedCurve m hm (tau,Circle.exp (2*Real.pi/period m*traversalClock m 0 (boxParameter m 0 t)))=
      boxTranslation m 0+SplitTwistRibbon.ribbonMap (fullPhase m) (profileAt m hm tau)
        (splitBeta m hm) (ribbonEdge (boxLabel 0) (boxParameter m 0 t)) at h
    rw [DoubleTwistCrossingNeighborhood.boxParameter_traversalClock] at h
    exact h
  · have h:=preparedCurve_box_clock m hm tau 1 0 (boxParameter m 1 t) hs
    change preparedCurve m hm (tau,Circle.exp (2*Real.pi/period m*traversalClock m 1 (boxParameter m 1 t)))=
      boxTranslation m 1+SplitTwistRibbon.ribbonMap (fullPhase m) (profileAt m hm tau)
        (splitBeta m hm) (ribbonEdge (boxLabel 1) (boxParameter m 1 t)) at h
    rw [DoubleTwistCrossingNeighborhood.boxParameter_traversalClock] at h
    exact h
  · have h:=preparedCurve_box_clock m hm tau 0 1 (boxParameter m 2 t) hs
    change preparedCurve m hm (tau,Circle.exp (2*Real.pi/period m*traversalClock m 2 (boxParameter m 2 t)))=
      boxTranslation m 2+SplitTwistRibbon.ribbonMap (fullPhase m) (profileAt m hm tau)
        (splitBeta m hm) (ribbonEdge (boxLabel 2) (boxParameter m 2 t)) at h
    rw [DoubleTwistCrossingNeighborhood.boxParameter_traversalClock] at h
    exact h
  · have h:=preparedCurve_box_clock m hm tau 1 1 (boxParameter m 3 t) hs
    change preparedCurve m hm (tau,Circle.exp (2*Real.pi/period m*traversalClock m 3 (boxParameter m 3 t)))=
      boxTranslation m 3+SplitTwistRibbon.ribbonMap (fullPhase m) (profileAt m hm tau)
        (splitBeta m hm) (ribbonEdge (boxLabel 3) (boxParameter m 3 t)) at h
    rw [DoubleTwistCrossingNeighborhood.boxParameter_traversalClock] at h
    exact h
/-- Exhaustion of every original raw clock by its actual new box formula or unchanged exterior formula. -/
theorem preparedCurve_raw_source_cover (m : ℕ) (hm : 0<m) (tau t : ℝ)
    (ht : t∈Ico (0:ℝ) (period m)) :
    (∃b : Fin 4, t∈Icc (boxStart m b) (boxStart m b+width m) ∧
      preparedCurve m hm (tau,Circle.exp (2*Real.pi/period m*t))=
        boxTranslation m b+SplitTwistRibbon.ribbonMap (fullPhase m)
          (profileAt m hm tau) (splitBeta m hm) (ribbonEdge (boxLabel b) (boxParameter m b t))) ∨
    preparedCurve m hm (tau,Circle.exp (2*Real.pi/period m*t))=rawCurve m t := by
  by_cases ha:t∈DoubleTwistSeifertBoundaryHeightTrack.activeSourceClocks m
  · obtain ⟨b,hb⟩:=mem_iUnion.mp ha
    have hbox:t∈Icc (boxStart m b) (boxStart m b+width m):=by constructor <;>linarith [hb.1,hb.2]
    exact Or.inl ⟨b,hbox,preparedCurve_raw_box m hm tau b t hbox⟩
  · exact Or.inr (preparedCurve_off_active_clock m hm tau t ht ha)

/-- Whole padded cap FRAME points, at every real vertical coordinate, lie in a true ambient zero open set. -/
theorem preparation_paddedCap_mem_zeroOpen (m : ℕ) (hm : 0<m) (a : Fin 4) (q : PairPlane)
    (hq : q∈closedEndRectangle m hm a) (z : ℝ) :
    DoubleTwistSeifertGlobalPortSources.frame m hm a (attachingSides a) ![q.1,q.2,z]∈preparationZeroOpen m hm := by
  have h:=planarZeroOpen_mem_of_germ m hm _ (paddedCap_planar_zero_germ m hm a q hq)
  rw [endPlaneForward_projection_frame m hm a q z] at h
  exact h

theorem preparation_paddedCap_fixed (m : ℕ) (hm : 0<m) (tau : ℝ) (a : Fin 4) (q : PairPlane)
    (hq : q∈closedEndRectangle m hm a) (z : ℝ) :
    preparationMap m hm (tau,DoubleTwistSeifertGlobalPortSources.frame m hm a (attachingSides a) ![q.1,q.2,z])=
      DoubleTwistSeifertGlobalPortSources.frame m hm a (attachingSides a) ![q.1,q.2,z] :=
  preparationZeroOpen_fixed m hm tau _ (preparation_paddedCap_mem_zeroOpen m hm a q hq z)

theorem preparation_paddedCap_germ (m : ℕ) (hm : 0<m) (tau : ℝ) (a : Fin 4) (q : PairPlane)
    (hq : q∈closedEndRectangle m hm a) (z : ℝ) :
    (fun w=>preparationMap m hm (tau,w))=ᶠ[𝓝 (DoubleTwistSeifertGlobalPortSources.frame m hm a (attachingSides a) ![q.1,q.2,z])]
      (fun w : Space=>w) :=
  preparationZeroOpen_germ m hm tau _ (preparation_paddedCap_mem_zeroOpen m hm a q hq z)

theorem preparation_paddedCap_jets (m : ℕ) (hm : 0<m) (tau : ℝ) (k : ℕ) (a : Fin 4) (q : PairPlane)
    (hq : q∈closedEndRectangle m hm a) (z : ℝ) :
    iteratedFDeriv ℝ k (fun w=>preparationMap m hm (tau,w))
      (DoubleTwistSeifertGlobalPortSources.frame m hm a (attachingSides a) ![q.1,q.2,z])=
      iteratedFDeriv ℝ k (fun w : Space=>w)
        (DoubleTwistSeifertGlobalPortSources.frame m hm a (attachingSides a) ![q.1,q.2,z]) :=
  ((preparation_paddedCap_germ m hm tau a q hq z).iteratedFDeriv ℝ k).eq_of_nhds

/-- Generated all-real vertical slope, uniformly positive; no inverse derivative is assumed. -/
theorem preparation_vertical_slope_bound (m : ℕ) (hm : 0<m) (tau : ℝ) (q : PairPlane) (z : ℝ) :
    (1:ℝ)/2≤1+Real.smoothTransition tau*planarDelta m hm q*deriv (verticalCutoff m hm) z := by
  simpa only [neg_mul,mul_neg,sub_neg_eq_add] using
    SupportedGraphShear.fiber_slope_bound (fun p=>-planarDelta m hm p) (verticalCutoff m hm)
      (unitVerticalDerivativeBound/verticalScale m hm) (verticalCutoff_deriv_bound m hm)
      (fun p=>by simpa only [abs_neg] using planarDelta_small_slope m hm p) tau q z

/-- The whole genuine padded cap source has BOTH zero profiles and zero split height. -/
theorem paddedCap_zero_profiles (m : ℕ) (hm : 0<m) (a : Fin 4) (q : PairPlane)
    (hq : q∈closedEndRectangle m hm a) :
    carrierHeight m hm (heightLevel m hm) (endPhaseParameter m hm a q)=0 ∧
      positiveHeight m hm (endPhaseParameter m hm a q)=0 ∧
      splitBeta m hm (endPhaseParameter m hm a q)=0 := by
  have hb:splitBeta m hm (endPhaseParameter m hm a q)=0:=by
    have h:=closedEndRectangle_beta_zero m hm a q hq
    rw [endCoordinates_formula] at h
    exact h
  rcases closedEndRectangle_clock_gap m hm a q hq with hL|hR
  · exact ⟨carrierHeight_zero_left m hm _ _ (hL.le.trans (leftZeroCut_bounds m hm).1.le),
      positiveHeight_zero_left m hm _ hL.le,hb⟩
  · exact ⟨carrierHeight_zero_right m hm _ _ ((rightZeroCut_bounds m hm).2.le.trans hR.le),
      positiveHeight_zero_right m hm _ hR.le,hb⟩

/-- All eight original CLOSED rounded corners are outside the four active clock interiors. -/
theorem cornerClock_off_active (m : ℕ) (j : Fin 8) (t : ℝ)
    (ht : t∈DoubleTwistIntervals.cornerInterval m j) :
    t∉DoubleTwistSeifertBoundaryHeightTrack.activeSourceClocks m := by
  intro ha
  obtain ⟨b,hb⟩:=mem_iUnion.mp ha
  have hW:=width_ge_two m
  fin_cases j <;>fin_cases b <;>
    norm_num [DoubleTwistIntervals.cornerInterval,DoubleTwistIntervals.cornerStart,
      DoubleTwistIntervals.cornerEnd,cornerTime,radius,boxStart] at ht hb <;>
      linarith [ht.1,ht.2,hb.1,hb.2]

/-- Whole eight actual rounded pieces, including both CLOSED ends, retain their original parameterization. -/
theorem preparedCurve_whole_corner (m : ℕ) (hm : 0<m) (tau : ℝ) (j : Fin 8) (t : ℝ)
    (ht : t∈DoubleTwistIntervals.cornerInterval m j) :
    preparedCurve m hm (tau,Circle.exp (2*Real.pi/period m*t))=rawCurve m t := by
  have hI:=DoubleTwistIntervals.cornerInterval_subset m j ht
  exact preparedCurve_off_active_clock m hm tau t ⟨hI.1.le,hI.2⟩ (cornerClock_off_active m j t ht)

end KnotHolonomy.Family.DoubleTwistSeifertPositiveBandPreparation