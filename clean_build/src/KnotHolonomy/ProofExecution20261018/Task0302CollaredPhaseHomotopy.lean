import KnotHolonomy.ProofExecution20261018.Task0302ActualBandTransverseFrame

/-!
# An actual phase homotopy relative to fixed positive endpoint collars

The original trimmed endpoint cosines have a STRICT margin above the
original split threshold.  Continuity therefore supplies actual positive
collars, including points inside the trimmed interval, on which beta is
zero and the normalized relative phase is one.  A clamped spatial clock
then concentrates the standard negative-m phase inside those collars.

This file supplies the collared phase homotopy only.  It does not assert
tubular separation, a global Bowl frame, or the Gauss H2 comparison.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.CollaredPhaseHomotopy

open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine SmoothTwistBox
open DoubleTwistSeifertBandLocalGeometry DoubleTwistSeifertLensFilling
open DoubleTwistSeifertCarrierEndTrimming DoubleTwistSeifertNegativeBowl
open ActualPhaseWinding ActualBandTransverseFrame

variable (m : ℕ) (hm : 0 < m)

/-- Strict original endpoint margins, rather than the false whole-turn
phase formula at a trimmed endpoint. -/
theorem trimmed_endpoint_threshold_margin :
    splitThreshold m hm < Real.cos (fullPhase m (firstWidthClock m hm zeroWidth)) ∧
    splitThreshold m hm < Real.cos (fullPhase m (lastWidthClock m hm zeroWidth)) := by
  rw [(trimmed_endpoint_cosines m hm).1, (trimmed_endpoint_cosines m hm).2]
  constructor
  · linarith [splitThreshold_le_gap m hm, footprintGap_le_firstRadius_half m hm,
      footprintGap_pos m hm]
  · linarith [splitThreshold_le_gap m hm, footprintGap_le_lastRadius_half m hm,
      footprintGap_pos m hm]

private def realTrimmedClock (t : ℝ) : ℝ :=
  firstWidthClock m hm zeroWidth + coreClockSpeed m hm * t

private theorem realTrimmedClock_eq (t : unitInterval) :
    realTrimmedClock m hm t = trimmedClock m hm t := rfl

/-- At a point with the actual strict margin, the original beta vanishes
and the original normalized relative phase is exactly one. -/
theorem relativePhase_eq_one_of_threshold_lt (s : ℝ)
    (hs : splitThreshold m hm < Real.cos (fullPhase m s)) :
    splitBeta m hm s = 0 ∧ relativePhase m hm s = 1 := by
  have hc : 0 < Real.cos (fullPhase m s) := (splitThreshold_pos m hm).trans hs
  have hb : splitBeta m hm s = 0 := splitBeta_eq_zero m hm s (by
    rw [abs_of_pos hc]
    exact hs.le)
  refine ⟨hb, ?_⟩
  have hp := mul_pos (tangentLength_pos m hm s) hc
  have he : relativeCoefficients m hm s =
      ((tangentLength m hm s * Real.cos (fullPhase m s) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp only [relativeCoefficients, hb, zero_mul,
      Complex.ofReal_re, Complex.ofReal_im]
  apply Circle.ext
  rw [relativePhase_coe, he, Complex.norm_of_nonneg hp.le]
  rw [Complex.real_smul, Complex.ofReal_inv]
  exact inv_mul_cancel₀ (by exact_mod_cast hp.ne')

/-- An internally supplied common collar for the original actual trimmed
phase.  In particular this includes points immediately INSIDE both ends. -/
theorem exists_actual_phase_collar :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 4 ∧
      ∀ t : unitInterval, (t : ℝ) ≤ a ∨ 1 - a ≤ (t : ℝ) →
        splitThreshold m hm < Real.cos (fullPhase m (trimmedClock m hm t)) := by
  let U : Set ℝ := {t | splitThreshold m hm < Real.cos (fullPhase m (realTrimmedClock m hm t))}
  have hcont : Continuous (fun t => Real.cos (fullPhase m (realTrimmedClock m hm t))) :=
    (actualPhase_smooth m).cos.continuous.comp (by unfold realTrimmedClock; fun_prop)
  have hU : IsOpen U := isOpen_lt continuous_const hcont
  have h0 : (0 : ℝ) ∈ U := by
    simpa only [U, Set.mem_ofPred_eq, realTrimmedClock, mul_zero, add_zero] using
      (trimmed_endpoint_threshold_margin m hm).1
  have h1 : (1 : ℝ) ∈ U := by
    simpa only [U, Set.mem_ofPred_eq, realTrimmedClock, coreClockSpeed, mul_one, add_sub_cancel] using
      (trimmed_endpoint_threshold_margin m hm).2
  obtain ⟨d0, hd0, hB0⟩ := Metric.isOpen_iff.mp hU 0 h0
  obtain ⟨d1, hd1, hB1⟩ := Metric.isOpen_iff.mp hU 1 h1
  let a : ℝ := min (1 / 4) (min d0 d1 / 2)
  have ha : 0 < a := lt_min (by norm_num) (half_pos (lt_min hd0 hd1))
  have ha0 : a < d0 := by
    have hA := min_le_right (1 / 4 : ℝ) (min d0 d1 / 2)
    have hD := min_le_left d0 d1
    dsimp only [a]
    linarith
  have ha1 : a < d1 := by
    have hA := min_le_right (1 / 4 : ℝ) (min d0 d1 / 2)
    have hD := min_le_right d0 d1
    dsimp only [a]
    linarith
  refine ⟨a, ha, min_le_left _ _, ?_⟩
  intro t ht
  change t.val ∈ U
  rcases ht with ht | ht
  · apply hB0
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg t.property.1]
    exact ht.trans_lt ha0
  · apply hB1
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr t.property.2)]
    linarith

/-- A fixed actual positive width, selected only from proved geometry. -/
def phaseCollarWidth : ℝ := Classical.choose (exists_actual_phase_collar m hm)

theorem phaseCollarWidth_pos : 0 < phaseCollarWidth m hm :=
  (Classical.choose_spec (exists_actual_phase_collar m hm)).1

theorem phaseCollarWidth_le_quarter : phaseCollarWidth m hm ≤ 1 / 4 :=
  (Classical.choose_spec (exists_actual_phase_collar m hm)).2.1

theorem actual_phase_collar_margin (t : unitInterval)
    (ht : (t : ℝ) ≤ phaseCollarWidth m hm ∨ 1 - phaseCollarWidth m hm ≤ (t : ℝ)) :
    splitThreshold m hm < Real.cos (fullPhase m (trimmedClock m hm t)) :=
  (Classical.choose_spec (exists_actual_phase_collar m hm)).2.2 t ht

theorem actual_phase_collar_fixed (t : unitInterval)
    (ht : (t : ℝ) ≤ phaseCollarWidth m hm ∨ 1 - phaseCollarWidth m hm ≤ (t : ℝ)) :
    splitBeta m hm (trimmedClock m hm t) = 0 ∧ trimmedRelativeLoop m hm t = 1 :=
  relativePhase_eq_one_of_threshold_lt m hm _ (actual_phase_collar_margin m hm t ht)

/-- The SAME open collars will be fixed throughout the complete homotopy. -/
def phaseCollar : Set unitInterval :=
  {t | (t : ℝ) < phaseCollarWidth m hm ∨ 1 - phaseCollarWidth m hm < (t : ℝ)}

theorem phaseCollar_isOpen : IsOpen (phaseCollar m hm) :=
  (isOpen_lt continuous_subtype_val continuous_const).union
    (isOpen_lt continuous_const continuous_subtype_val)

theorem phaseCollar_endpoints : (0 : unitInterval) ∈ phaseCollar m hm ∧ 1 ∈ phaseCollar m hm := by
  constructor
  · exact Or.inl (phaseCollarWidth_pos m hm)
  · exact Or.inr (by change 1 - phaseCollarWidth m hm < 1; linarith [phaseCollarWidth_pos m hm])

private theorem compression_den_pos : 0 < 1 - 2 * phaseCollarWidth m hm := by
  linarith [phaseCollarWidth_le_quarter m hm]

/-- A literal continuous spatial clock, zero and one on the fixed collars,
strictly affine on the middle interval. -/
def compressionClock : C(unitInterval, unitInterval) where
  toFun t := ⟨max 0 (min 1 (((t : ℝ) - phaseCollarWidth m hm) /
    (1 - 2 * phaseCollarWidth m hm))),
      le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  continuous_toFun := (continuous_const.max (continuous_const.min
    ((continuous_subtype_val.sub continuous_const).div_const _))).subtype_mk _

theorem compressionClock_first (t : unitInterval) (ht : (t : ℝ) ≤ phaseCollarWidth m hm) :
    compressionClock m hm t = 0 := by
  apply Subtype.ext
  change max 0 (min 1 (((t : ℝ) - phaseCollarWidth m hm) /
    (1 - 2 * phaseCollarWidth m hm))) = 0
  apply max_eq_left
  exact (min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (compression_den_pos m hm).le)

theorem compressionClock_last (t : unitInterval) (ht : 1 - phaseCollarWidth m hm ≤ (t : ℝ)) :
    compressionClock m hm t = 1 := by
  apply Subtype.ext
  change max 0 (min 1 (((t : ℝ) - phaseCollarWidth m hm) /
    (1 - 2 * phaseCollarWidth m hm))) = 1
  have hq : 1 ≤ ((t : ℝ) - phaseCollarWidth m hm) / (1 - 2 * phaseCollarWidth m hm) := by
    apply (le_div_iff₀ (compression_den_pos m hm)).mpr
    linarith
  rw [min_eq_left hq]
  norm_num

theorem compressionClock_endpoints : compressionClock m hm 0 = 0 ∧ compressionClock m hm 1 = 1 :=
  ⟨compressionClock_first m hm 0 (phaseCollarWidth_pos m hm).le,
    compressionClock_last m hm 1 (by change 1 - phaseCollarWidth m hm ≤ 1; linarith [phaseCollarWidth_pos m hm])⟩

theorem compressionClock_middle (t : unitInterval)
    (ht : phaseCollarWidth m hm ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1 - phaseCollarWidth m hm) :
    (compressionClock m hm t : ℝ) =
      ((t : ℝ) - phaseCollarWidth m hm) / (1 - 2 * phaseCollarWidth m hm) := by
  have hq0 : 0 ≤ ((t : ℝ) - phaseCollarWidth m hm) / (1 - 2 * phaseCollarWidth m hm) :=
    div_nonneg (sub_nonneg.mpr ht.1) (compression_den_pos m hm).le
  have hq1 : ((t : ℝ) - phaseCollarWidth m hm) / (1 - 2 * phaseCollarWidth m hm) ≤ 1 := by
    apply (div_le_iff₀ (compression_den_pos m hm)).mpr
    linarith [ht.2]
  change max 0 (min 1 _) = _
  rw [min_eq_right hq1, max_eq_right hq0]

private theorem compressionBlend_mem (q : unitInterval × unitInterval) :
    (1 - (q.1 : ℝ)) * (q.2 : ℝ) + (q.1 : ℝ) * (compressionClock m hm q.2 : ℝ) ∈
      Icc (0 : ℝ) 1 := by
  have hτ := q.1.property
  have ht := q.2.property
  have hr := (compressionClock m hm q.2).property
  have hτ' : 0 ≤ 1 - (q.1 : ℝ) := sub_nonneg.mpr hτ.2
  constructor
  · exact add_nonneg (mul_nonneg hτ' ht.1) (mul_nonneg hτ.1 hr.1)
  · have ha := mul_le_mul_of_nonneg_left ht.2 hτ'
    have hb := mul_le_mul_of_nonneg_left hr.2 hτ.1
    nlinarith

/-- The first stage changes only the source clock; it starts with the
unaltered actual phase loop. -/
def compressionBlend : C(unitInterval × unitInterval, unitInterval) where
  toFun q := ⟨(1 - (q.1 : ℝ)) * (q.2 : ℝ) +
    (q.1 : ℝ) * (compressionClock m hm q.2 : ℝ), compressionBlend_mem m hm q⟩
  continuous_toFun := by
    have hτ : Continuous (fun q : unitInterval × unitInterval => (q.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have ht : Continuous (fun q : unitInterval × unitInterval => (q.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    have hr : Continuous (fun q : unitInterval × unitInterval => (compressionClock m hm q.2 : ℝ)) :=
      continuous_subtype_val.comp ((compressionClock m hm).continuous.comp continuous_snd)
    exact (((continuous_const.sub hτ).mul ht).add (hτ.mul hr)).subtype_mk _

theorem compressionBlend_end_times (t : unitInterval) :
    compressionBlend m hm (0, t) = t ∧ compressionBlend m hm (1, t) = compressionClock m hm t := by
  constructor <;> apply Subtype.ext <;> simp [compressionBlend]

private theorem compressionBlend_collar (τ t : unitInterval) (ht : t ∈ phaseCollar m hm) :
    (compressionBlend m hm (τ, t) : ℝ) ≤ phaseCollarWidth m hm ∨
      1 - phaseCollarWidth m hm ≤ (compressionBlend m hm (τ, t) : ℝ) := by
  rcases ht with ht | ht
  · left
    change (1 - (τ : ℝ)) * (t : ℝ) + (τ : ℝ) * (compressionClock m hm t : ℝ) ≤ _
    rw [compressionClock_first m hm t ht.le]
    have hprod := mul_nonneg τ.property.1 t.property.1
    simp only [Set.Icc.coe_zero, mul_zero, add_zero]
    nlinarith
  · right
    change _ ≤ (1 - (τ : ℝ)) * (t : ℝ) + (τ : ℝ) * (compressionClock m hm t : ℝ)
    rw [compressionClock_last m hm t ht.le]
    have hprod := mul_nonneg τ.property.1 (sub_nonneg.mpr t.property.2)
    simp only [Set.Icc.coe_one, mul_one]
    nlinarith

private def compressedLoop (γ : Path (1 : Circle) 1) : Path (1 : Circle) 1 where
  toFun t := γ (compressionClock m hm t)
  continuous_toFun := γ.continuous.comp (compressionClock m hm).continuous
  source' := by rw [(compressionClock_endpoints m hm).1]; exact γ.source
  target' := by rw [(compressionClock_endpoints m hm).2]; exact γ.target

private def compressedActualPhaseLoop : Path (1 : Circle) 1 :=
  compressedLoop m hm (trimmedRelativeLoop m hm)

/-- The target makes the original standard negative-m rotation entirely in
the middle interval, with the same fixed positive collars. -/
def collaredStandardLoop : Path (1 : Circle) 1 :=
  compressedLoop m hm (standardWindingLoop (-(m : ℤ)))

theorem collaredStandardLoop_apply (t : unitInterval) :
    collaredStandardLoop m hm t =
      Circle.exp (-(m : ℝ) * (2 * Real.pi) * (compressionClock m hm t : ℝ)) := by
  simp only [collaredStandardLoop, compressedLoop, standardWindingLoop, Int.cast_neg, Int.cast_natCast]
  rfl

theorem collaredStandardLoop_fixed (t : unitInterval) (ht : t ∈ phaseCollar m hm) :
    collaredStandardLoop m hm t = 1 := by
  change standardWindingLoop (-(m : ℤ)) (compressionClock m hm t) = 1
  rcases ht with ht | ht
  · rw [compressionClock_first m hm t ht.le]
    exact Path.source _
  · rw [compressionClock_last m hm t ht.le]
    exact Path.target _

private def actualToCompressedHomotopy :
    (trimmedRelativeLoop m hm).toContinuousMap.HomotopyRel
      (compressedActualPhaseLoop m hm).toContinuousMap (phaseCollar m hm) where
  toFun q := trimmedRelativeLoop m hm (compressionBlend m hm q)
  continuous_toFun := (trimmedRelativeLoop m hm).continuous.comp (compressionBlend m hm).continuous
  map_zero_left t := by rw [(compressionBlend_end_times m hm t).1]; rfl
  map_one_left t := by rw [(compressionBlend_end_times m hm t).2]; rfl
  prop' τ t ht := by
    change trimmedRelativeLoop m hm (compressionBlend m hm (τ, t)) = trimmedRelativeLoop m hm t
    rw [(actual_phase_collar_fixed m hm _ (compressionBlend_collar m hm τ t ht)).2,
      (actual_phase_collar_fixed m hm t (ht.elim (fun h => Or.inl h.le) (fun h => Or.inr h.le))).2]

private def compressedToStandardHomotopy :
    (compressedActualPhaseLoop m hm).toContinuousMap.HomotopyRel
      (collaredStandardLoop m hm).toContinuousMap (phaseCollar m hm) where
  toFun q := trimmedRelativeToStandardHomotopy m hm (q.1, compressionClock m hm q.2)
  continuous_toFun := (trimmedRelativeToStandardHomotopy m hm).continuous.comp
    (continuous_fst.prodMk ((compressionClock m hm).continuous.comp continuous_snd))
  map_zero_left t := (trimmedRelativeToStandardHomotopy m hm).apply_zero _
  map_one_left t := (trimmedRelativeToStandardHomotopy m hm).apply_one _
  prop' τ t ht := by
    change trimmedRelativeToStandardHomotopy m hm (τ, compressionClock m hm t) =
      trimmedRelativeLoop m hm (compressionClock m hm t)
    apply (trimmedRelativeToStandardHomotopy m hm).eq_fst
    rcases ht with ht | ht
    · rw [compressionClock_first m hm t ht.le]
      simp
    · rw [compressionClock_last m hm t ht.le]
      simp

/-- The complete native homotopy RELATIVE TO THE SAME OPEN COLLARS.
The source is exactly the actual trimmed phase, and all values are Circle. -/
def collaredPhaseHomotopy :
    (trimmedRelativeLoop m hm).toContinuousMap.HomotopyRel
      (collaredStandardLoop m hm).toContinuousMap (phaseCollar m hm) :=
  (actualToCompressedHomotopy m hm).trans (compressedToStandardHomotopy m hm)

theorem collaredPhaseHomotopy_fixed (τ t : unitInterval) (ht : t ∈ phaseCollar m hm) :
    collaredPhaseHomotopy m hm (τ, t) = 1 := by
  rw [(collaredPhaseHomotopy m hm).eq_fst τ ht]
  exact (actual_phase_collar_fixed m hm t
    (ht.elim (fun h => Or.inl h.le) (fun h => Or.inr h.le))).2

theorem collaredPhaseHomotopy_ne_zero (q : unitInterval × unitInterval) :
    (collaredPhaseHomotopy m hm q : ℂ) ≠ 0 :=
  (collaredPhaseHomotopy m hm q).coe_ne_zero

/-- The same constructed homotopy is based, by the proved inclusion of
both endpoints in the fixed positive open collars. -/
def collaredPhaseBasedHomotopy :
    (trimmedRelativeLoop m hm).Homotopy (collaredStandardLoop m hm) where
  toHomotopy := (collaredPhaseHomotopy m hm).toHomotopy
  prop' τ t ht := by
    apply (collaredPhaseHomotopy m hm).eq_fst
    rcases ht with rfl | ht
    · exact (phaseCollar_endpoints m hm).1
    · have ht1 : t = 1 := ht
      subst t
      exact (phaseCollar_endpoints m hm).2

/-- Literal binding to the actual inverse-band derivative normalization
from G3; the source is not an arbitrary winding certificate. -/
def actualWidthCollaredHomotopy :
    (actualWidthPhaseLoop m hm).toContinuousMap.HomotopyRel
      (collaredStandardLoop m hm).toContinuousMap (phaseCollar m hm) :=
  (collaredPhaseHomotopy m hm).cast
    (congrArg Path.toContinuousMap (actualWidthPhaseLoop_eq_trimmed m hm).symm) rfl

theorem actualWidthCollaredHomotopy_fixed (τ t : unitInterval) (ht : t ∈ phaseCollar m hm) :
    actualWidthCollaredHomotopy m hm (τ, t) = 1 := by
  change collaredPhaseHomotopy m hm (τ, t) = 1
  exact collaredPhaseHomotopy_fixed m hm τ t ht

theorem actualWidthCollaredHomotopy_ne_zero (q : unitInterval × unitInterval) :
    (actualWidthCollaredHomotopy m hm q : ℂ) ≠ 0 :=
  (actualWidthCollaredHomotopy m hm q).coe_ne_zero

/-- Joint continuity of the ORIGINAL endpoint-matched physical-width
extension; no separate transverse coordinate function is substituted. -/
theorem expandedWidth_joint_continuous :
    Continuous (fun q : unitInterval × ℝ => expandedWidth m hm q.1 q.2) := by
  have ht : Continuous (fun q : unitInterval × ℝ => (q.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hF : Continuous (fun q : unitInterval × ℝ =>
      capRatio (endRadius m hm (physicalEnd (Fin.rev (0 : Fin 2)) 0)) q.2) :=
    (capRatio_continuous _ (endRadius_pos m hm _)).comp continuous_snd
  have hL : Continuous (fun q : unitInterval × ℝ =>
      capRatio (endRadius m hm (physicalEnd (Fin.rev (0 : Fin 2)) 1)) q.2) :=
    (capRatio_continuous _ (endRadius_pos m hm _)).comp continuous_snd
  exact (((continuous_const.sub ht).mul hF).add (ht.mul hL)).subtype_mk _

theorem expandedClock_joint_continuous :
    Continuous (fun q : unitInterval × ℝ => expandedClock m hm q.1 q.2) := by
  have hW := expandedWidth_joint_continuous m hm
  have hF := (firstWidthClock m hm).continuous.comp hW
  have hL := (lastWidthClock m hm).continuous.comp hW
  exact hF.add ((hL.sub hF).mul (continuous_subtype_val.comp continuous_fst))

/-- A common collar remains phase ONE for an internally chosen positive
FINITE physical width.  The collar is strictly smaller than the fixed
collars above, so the same constructed homotopy is fixed on it as well.
The actual off-center expanded clock is retained throughout the statement. -/
theorem exists_actual_thick_phase_collar :
    ∃ a : ℝ, 0 < a ∧ a < phaseCollarWidth m hm ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ (t : unitInterval) (y : ℝ),
        ((t : ℝ) ≤ a ∨ 1 - a ≤ (t : ℝ)) → |y| < δ →
          splitThreshold m hm < Real.cos (fullPhase m (expandedClock m hm t y)) ∧
          splitBeta m hm (expandedClock m hm t y) = 0 ∧
          relativePhase m hm (expandedClock m hm t y) = 1 := by
  let U : Set (unitInterval × ℝ) :=
    {q | splitThreshold m hm < Real.cos (fullPhase m (expandedClock m hm q.1 q.2))}
  have hcont : Continuous (fun q : unitInterval × ℝ =>
      Real.cos (fullPhase m (expandedClock m hm q.1 q.2))) :=
    (actualPhase_smooth m).cos.continuous.comp (expandedClock_joint_continuous m hm)
  have hU : IsOpen U := isOpen_lt continuous_const hcont
  have h0 : ((0 : unitInterval), (0 : ℝ)) ∈ U := by
    change splitThreshold m hm < Real.cos (fullPhase m (expandedClock m hm 0 0))
    rw [expandedClock_zero]
    exact actual_phase_collar_margin m hm 0 (Or.inl (phaseCollarWidth_pos m hm).le)
  have h1 : ((1 : unitInterval), (0 : ℝ)) ∈ U := by
    change splitThreshold m hm < Real.cos (fullPhase m (expandedClock m hm 1 0))
    rw [expandedClock_zero]
    apply actual_phase_collar_margin
    right
    change 1 - phaseCollarWidth m hm ≤ 1
    linarith [phaseCollarWidth_pos m hm]
  obtain ⟨d0, hd0, hB0⟩ := Metric.isOpen_iff.mp hU (0, 0) h0
  obtain ⟨d1, hd1, hB1⟩ := Metric.isOpen_iff.mp hU (1, 0) h1
  let δ : ℝ := min d0 d1 / 2
  have hδ : 0 < δ := half_pos (lt_min hd0 hd1)
  have hδ0 : δ < d0 := by
    dsimp only [δ]
    linarith [min_le_left d0 d1]
  have hδ1 : δ < d1 := by
    dsimp only [δ]
    linarith [min_le_right d0 d1]
  let a : ℝ := min (phaseCollarWidth m hm / 2) δ
  have ha : 0 < a := lt_min (half_pos (phaseCollarWidth_pos m hm)) hδ
  have haC : a < phaseCollarWidth m hm := by
    have hA := min_le_left (phaseCollarWidth m hm / 2) δ
    dsimp only [a]
    linarith [phaseCollarWidth_pos m hm]
  have haδ : a ≤ δ := min_le_right _ _
  refine ⟨a, ha, haC, δ, hδ, ?_⟩
  intro t y ht hy
  have hmem : (t, y) ∈ U := by
    rcases ht with ht | ht
    · apply hB0
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      constructor
      · change dist (t : ℝ) 0 < d0
        rw [Real.dist_eq, sub_zero, abs_of_nonneg t.property.1]
        exact (ht.trans haδ).trans_lt hδ0
      · change dist y 0 < d0
        rw [Real.dist_eq, sub_zero]
        exact hy.trans hδ0
    · apply hB1
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      constructor
      · change dist (t : ℝ) 1 < d1
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr t.property.2)]
        linarith
      · change dist y 0 < d1
        rw [Real.dist_eq, sub_zero]
        exact hy.trans hδ1
  exact ⟨hmem, relativePhase_eq_one_of_threshold_lt m hm _ hmem⟩

/-- The chosen homotopy is fixed on every smaller closed collar.  This is
the precise consumer for the actual finite-width collar just supplied. -/
theorem actualWidthCollaredHomotopy_fixed_of_le (a : ℝ) (ha : a < phaseCollarWidth m hm)
    (τ t : unitInterval) (ht : (t : ℝ) ≤ a ∨ 1 - a ≤ (t : ℝ)) :
    actualWidthCollaredHomotopy m hm (τ, t) = 1 := by
  apply actualWidthCollaredHomotopy_fixed
  rcases ht with ht | ht
  · exact Or.inl (ht.trans_lt ha)
  · right
    linarith

end KnotHolonomy.ProofExecution20261018.Task0302.CollaredPhaseHomotopy
