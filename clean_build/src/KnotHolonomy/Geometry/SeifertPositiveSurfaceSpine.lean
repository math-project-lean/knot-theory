import KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
import KnotHolonomy.Family.DoubleTwistSeifertCarrierEndTrimming
import KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl
import KnotHolonomy.Geometry.FiniteMultigraphHomology
import KnotHolonomy.Topology.SingularLoopNaturality
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Order.IntermediateValue

/-! Actual full-source rectangle and graph spine for the positive Seifert surface.
The frozen-input initial stage proves scalar cap and Bowl support.
The SAME carrier maps, homotopies, physical H1 basis and native consumers are
subsequent outputs of this module, not certificate hypotheses. -/

noncomputable section
open Set Function Filter Topology
open scoped unitInterval Manifold ContDiff

set_option maxHeartbeats 2000000

namespace KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine

open OrientedCrossingSmoothing
open Family.DoubleTwistSeifertBandDomain

abbrev Width := ↥(Set.Icc (-1 : ℝ) 1)
abbrev Rect := unitInterval × Width

def capRatio (R y : ℝ) : ℝ := y / capGap R (R / 2) y

theorem capBump_even (R y : ℝ) : capBump R (-y) = capBump R y := by
  simp [capBump, neg_div]

theorem capGap_even (R y : ℝ) :
    capGap R (R / 2) (-y) = capGap R (R / 2) y := by
  simp [capGap, capRadicand, capBump_even]

theorem capRatio_neg (R y : ℝ) : capRatio R (-y) = -capRatio R y := by
  simp [capRatio, capGap_even, neg_div]

@[simp] theorem capRatio_zero (R : ℝ) : capRatio R 0 = 0 := by
  simp [capRatio]

theorem capRatio_continuous (R : ℝ) (hR : 0 < R) : Continuous (capRatio R) := by
  have hhalf : 0 < R / 2 := by linarith
  exact continuous_id.div (capGap_smooth R (R / 2) hhalf).continuous
    (fun y => (capGap_pos R (R / 2) hhalf y).ne')

theorem capRatio_mem_Icc (R : ℝ) (hR : 0 < R) (y : ℝ) :
    capRatio R y ∈ Set.Icc (-1) 1 := by
  have hg : 0 < capGap R (R / 2) y := capGap_pos R (R / 2) (by linarith) y
  have hb := capGap_ge_abs R hR y
  apply abs_le.mp
  unfold capRatio
  rw [abs_div, abs_of_pos hg]
  exact (div_le_one hg).mpr hb

theorem capRatio_one (R : ℝ) (hR : 0 < R) : capRatio R R = 1 := by
  have hgap := capGap_outside R (R / 2) hR R (by rw [abs_of_pos hR])
  rw [capRatio, hgap, abs_of_pos hR, div_self hR.ne']

theorem capRatio_neg_one (R : ℝ) (hR : 0 < R) : capRatio R (-R) = -1 := by
  rw [capRatio_neg, capRatio_one R hR]

private theorem capRatio_lt_of_nonneg (R : ℝ) (hR : 0 < R)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ R) :
    capRatio R a < capRatio R b := by
  have hh : 0 < R / 2 := by linarith
  have hga := capGap_pos R (R / 2) hh a
  have hgb := capGap_pos R (R / 2) hh b
  have hb0 : 0 < b := lt_of_le_of_lt ha hab
  by_cases ha0 : a = 0
  · subst a
    rw [capRatio_zero]
    exact div_pos hb0 hgb
  have ha0' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have har : a < R := lt_of_lt_of_le hab hb
  have haR : 0 < a / R := div_pos ha0' hR
  have haR1 : a / R < 1 := (div_lt_one hR).mpr har
  have harg : 0 < 1 - (a / R) ^ 2 := by nlinarith
  have hBa : 0 < capBump R a := Real.smoothTransition.pos_of_pos harg
  have hdiv : a / R < b / R := div_lt_div_of_pos_right hab hR
  have hbR : 0 < b / R := div_pos hb0 hR
  have hargs : 1 - (b / R) ^ 2 ≤ 1 - (a / R) ^ 2 := by nlinarith
  have hB : capBump R b ≤ capBump R a := Real.smoothTransition.monotone hargs
  have hs : a ^ 2 < b ^ 2 := by nlinarith
  have hmul1 := mul_le_mul_of_nonneg_left hB (sq_nonneg a)
  have hmul2 := mul_lt_mul_of_pos_right hs hBa
  have hd : 0 < b ^ 2 * capBump R a - a ^ 2 * capBump R b := by linarith
  have hid :
      (b * capGap R (R / 2) a) ^ 2 - (a * capGap R (R / 2) b) ^ 2 =
        (R / 2) ^ 2 * (b ^ 2 * capBump R a - a ^ 2 * capBump R b) := by
    rw [mul_pow, mul_pow, capGap_sq R (R / 2) hh a, capGap_sq R (R / 2) hh b]
    unfold capRadicand
    ring
  have hcross : 0 < (b * capGap R (R / 2) a) ^ 2 -
      (a * capGap R (R / 2) b) ^ 2 := by
    rw [hid]
    exact mul_pos (sq_pos_of_pos hh) hd
  have hmulnon : 0 ≤ a * capGap R (R / 2) b := mul_nonneg ha hgb.le
  have hmulpos : 0 < b * capGap R (R / 2) a := mul_pos hb0 hga
  have horder : a * capGap R (R / 2) b < b * capGap R (R / 2) a := by nlinarith
  exact (div_lt_div_iff₀ hga hgb).mpr horder

theorem capRatio_strictMonoOn (R : ℝ) (hR : 0 < R) :
    StrictMonoOn (capRatio R) (Set.Icc (-R) R) := by
  intro a ha b hb hab
  by_cases ha0 : 0 ≤ a
  · exact capRatio_lt_of_nonneg R hR a b ha0 hab hb.2
  by_cases hb0 : b ≤ 0
  · have h := capRatio_lt_of_nonneg R hR (-b) (-a) (by linarith)
      (by linarith) (by linarith [ha.1])
    rw [capRatio_neg, capRatio_neg] at h
    linarith
  have ha' : a < 0 := lt_of_not_ge ha0
  have hb' : 0 < b := lt_of_not_ge hb0
  have hga := capGap_pos R (R / 2) (by linarith : 0 < R / 2) a
  have hgb := capGap_pos R (R / 2) (by linarith : 0 < R / 2) b
  exact lt_trans (div_neg_of_neg_of_pos ha' hga) (div_pos hb' hgb)


def capRatioMap (R : ℝ) (hR : 0 < R) : C(↥(Set.Icc (-R) R), Width) where
  toFun y := ⟨capRatio R y, capRatio_mem_Icc R hR y⟩
  continuous_toFun := ((capRatio_continuous R hR).comp continuous_subtype_val).subtype_mk _

theorem capRatioMap_injective (R : ℝ) (hR : 0 < R) :
    Function.Injective (capRatioMap R hR) := by
  intro a b h
  apply Subtype.ext
  exact (capRatio_strictMonoOn R hR).injOn a.property b.property (congrArg Subtype.val h)

theorem capRatioMap_surjective (R : ℝ) (hR : 0 < R) :
    Function.Surjective (capRatioMap R hR) := by
  intro u
  have hmem : (u : ℝ) ∈ Set.Icc (capRatio R (-R)) (capRatio R R) := by
    rw [capRatio_neg_one R hR, capRatio_one R hR]
    exact u.property
  obtain ⟨y, hy, heq⟩ := intermediate_value_Icc (by linarith : -R ≤ R)
    (capRatio_continuous R hR).continuousOn hmem
  exact ⟨⟨y, hy⟩, Subtype.ext heq⟩

def capRatioHomeomorph (R : ℝ) (hR : 0 < R) : ↥(Set.Icc (-R) R) ≃ₜ Width := by
  let _ : CompactSpace ↥(Set.Icc (-R) R) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact (Equiv.ofBijective (capRatioMap R hR)
    ⟨capRatioMap_injective R hR, capRatioMap_surjective R hR⟩).toHomeomorphOfContinuousClosed
      (capRatioMap R hR).continuous (capRatioMap R hR).continuous.isClosedMap

theorem capRatioHomeomorph_apply (R : ℝ) (hR : 0 < R)
    (y : ↥(Set.Icc (-R) R)) :
    ((capRatioHomeomorph R hR y : Width) : ℝ) = capRatio R y := rfl

def capY (R : ℝ) (hR : 0 < R) (u : Width) : ℝ :=
  ((capRatioHomeomorph R hR).symm u).val

theorem capY_continuous (R : ℝ) (hR : 0 < R) : Continuous (capY R hR) :=
  continuous_subtype_val.comp (capRatioHomeomorph R hR).symm.continuous

theorem capY_bound (R : ℝ) (hR : 0 < R) (u : Width) : |capY R hR u| ≤ R :=
  abs_le.mpr ((capRatioHomeomorph R hR).symm u).property

theorem capY_ratio (R : ℝ) (hR : 0 < R) (u : Width) :
    capY R hR u / capGap R (R / 2) (capY R hR u) = (u : ℝ) := by
  have h := congrArg (fun x : Width => (x : ℝ))
    ((capRatioHomeomorph R hR).apply_symm_apply u)
  change capRatio R (capY R hR u) = (u : ℝ) at h
  exact h

theorem capY_eq_mul_gap (R : ℝ) (hR : 0 < R) (u : Width) :
    capY R hR u = (u : ℝ) * capGap R (R / 2) (capY R hR u) :=
  (div_eq_iff (capGap_pos R (R / 2) (by linarith) (capY R hR u)).ne').mp (capY_ratio R hR u)

theorem capY_zero (R : ℝ) (hR : 0 < R) :
    capY R hR ⟨0, by constructor <;> norm_num⟩ = 0 := by
  let y : ↥(Set.Icc (-R) R) := ⟨0, by constructor <;> linarith⟩
  have hy : capRatioHomeomorph R hR y = ⟨0, by constructor <;> norm_num⟩ := by
    apply Subtype.ext
    exact capRatio_zero R
  have h := congrArg Subtype.val ((capRatioHomeomorph R hR).symm_apply_apply y)
  rw [hy] at h
  exact h

theorem capY_neg_one (R : ℝ) (hR : 0 < R) :
    capY R hR ⟨-1, by constructor <;> norm_num⟩ = -R := by
  let y : ↥(Set.Icc (-R) R) := ⟨-R, by constructor <;> linarith⟩
  have hy : capRatioHomeomorph R hR y = ⟨-1, by constructor <;> norm_num⟩ := by
    apply Subtype.ext
    exact capRatio_neg_one R hR
  have h := congrArg Subtype.val ((capRatioHomeomorph R hR).symm_apply_apply y)
  rw [hy] at h
  exact h

theorem capY_one (R : ℝ) (hR : 0 < R) :
    capY R hR ⟨1, by constructor <;> norm_num⟩ = R := by
  let y : ↥(Set.Icc (-R) R) := ⟨R, by constructor <;> linarith⟩
  have hy : capRatioHomeomorph R hR y = ⟨1, by constructor <;> norm_num⟩ := by
    apply Subtype.ext
    exact capRatio_one R hR
  have h := congrArg Subtype.val ((capRatioHomeomorph R hR).symm_apply_apply y)
  rw [hy] at h
  exact h


theorem capRatio_le_iff (R : ℝ) (hR : 0 < R) (a b : ℝ)
    (ha : a ∈ Set.Icc (-R) R) (hb : b ∈ Set.Icc (-R) R) :
    capRatio R a ≤ capRatio R b ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hn
    have hs := capRatio_strictMonoOn R hR hb ha (lt_of_not_ge hn)
    exact not_lt_of_ge h hs
  · intro h
    rcases lt_or_eq_of_le h with hlt | rfl
    · exact (capRatio_strictMonoOn R hR ha hb hlt).le
    · exact le_refl _

theorem capGate_iff_clockBound (R : ℝ) (hR : 0 < R)
    (u : Width) (c : ℝ) (hc : 0 ≤ c) :
    (|(u : ℝ) * c| ≤ R ∧ c ≤ capGap R (R / 2) ((u : ℝ) * c)) ↔
      c ≤ capGap R (R / 2) (capY R hR u) := by
  have hh : 0 < R / 2 := by linarith
  by_cases hu0 : (u : ℝ) = 0
  · have hu : u = ⟨0, by constructor <;> norm_num⟩ := Subtype.ext hu0
    rw [hu]
    simp [capY_zero, hR.le]
  let y0 := capY R hR u
  let g0 := capGap R (R / 2) y0
  have hg0 : 0 < g0 := capGap_pos R (R / 2) hh y0
  have hy0 : y0 = (u : ℝ) * g0 := capY_eq_mul_gap R hR u
  have hy0mem : y0 ∈ Set.Icc (-R) R := abs_le.mp (capY_bound R hR u)
  have hf0 : capRatio R y0 = (u : ℝ) := capY_ratio R hR u
  constructor
  · rintro ⟨hguard, hgate⟩
    have hymem : (u : ℝ) * c ∈ Set.Icc (-R) R := abs_le.mp hguard
    have hg : 0 < capGap R (R / 2) ((u : ℝ) * c) :=
      capGap_pos R (R / 2) hh _
    by_cases hu : 0 < (u : ℝ)
    · have hf : capRatio R ((u : ℝ) * c) ≤ (u : ℝ) := by
        apply (div_le_iff₀ hg).mpr
        exact mul_le_mul_of_nonneg_left hgate hu.le
      have horder : (u : ℝ) * c ≤ y0 :=
        (capRatio_le_iff R hR _ _ hymem hy0mem).mp (by simpa only [hf0] using hf)
      rw [hy0] at horder
      exact le_of_mul_le_mul_left horder hu
    · have hu' : (u : ℝ) < 0 := lt_of_le_of_ne (le_of_not_gt hu) hu0
      have hf : (u : ℝ) ≤ capRatio R ((u : ℝ) * c) := by
        apply (le_div_iff₀ hg).mpr
        exact mul_le_mul_of_nonpos_left hgate hu'.le
      have horder : y0 ≤ (u : ℝ) * c :=
        (capRatio_le_iff R hR _ _ hy0mem hymem).mp (by simpa only [hf0] using hf)
      rw [hy0] at horder
      exact (mul_le_mul_left_of_neg hu').mp horder
  · intro hbound
    have hguard : |(u : ℝ) * c| ≤ R := calc
      |(u : ℝ) * c| = |(u : ℝ)| * c := by rw [abs_mul, abs_of_nonneg hc]
      _ ≤ |(u : ℝ)| * g0 := mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
      _ = |y0| := by rw [hy0, abs_mul, abs_of_pos hg0]
      _ ≤ R := capY_bound R hR u
    refine ⟨hguard, ?_⟩
    have hymem : (u : ℝ) * c ∈ Set.Icc (-R) R := abs_le.mp hguard
    have hg : 0 < capGap R (R / 2) ((u : ℝ) * c) :=
      capGap_pos R (R / 2) hh _
    by_cases hu : 0 < (u : ℝ)
    · have horder : (u : ℝ) * c ≤ y0 := by
        rw [hy0]
        exact mul_le_mul_of_nonneg_left hbound hu.le
      have hf := (capRatio_le_iff R hR _ _ hymem hy0mem).mpr horder
      rw [hf0] at hf
      have hm := (div_le_iff₀ hg).mp hf
      exact le_of_mul_le_mul_left hm hu
    · have hu' : (u : ℝ) < 0 := lt_of_le_of_ne (le_of_not_gt hu) hu0
      have horder : y0 ≤ (u : ℝ) * c := by
        rw [hy0]
        exact mul_le_mul_of_nonpos_left hbound hu'.le
      have hf := (capRatio_le_iff R hR _ _ hy0mem hymem).mpr horder
      rw [hf0] at hf
      have hm := (le_div_iff₀ hg).mp hf
      exact (mul_le_mul_left_of_neg hu').mp hm


open Family.DoubleTwistSeifertCarrierEndTrimming
open Family.DoubleTwistSeifertPermutation (zeroHalf lastHalf)
open Family.DoubleTwistCrossingIndex (rootParameter)
open Family.DoubleTwistSeifertOuterPlanarCarrier
  (firstCapIndex lastCapIndex halfCos_strictAntiOn cosine_firstCell cosine_lastCell)

/-- Order on the actual first quarter, supplied by the proved smooth-transition half-cell. -/
theorem firstQuarterCosine_strictAnti (m : ℕ) (hm : 0 < m) :
    StrictAntiOn (cosineCoordinate m)
      (Set.Icc (firstClock m hm - 1 / 4) (firstClock m hm + 1 / 4)) := by
  intro a ha b hb hab
  rw [firstClock_eq] at ha hb
  have ha' : a ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hb' : b ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hb.1], by linarith [hb.2]⟩
  rw [cosine_firstCell m hm a ha', cosine_firstCell m hm b hb']
  exact halfCos_strictAntiOn ha' hb' hab

/-- Order on the actual last quarter, using the exact reflected half-cell formula. -/
theorem lastQuarterCosine_strictMono (m : ℕ) (hm : 0 < m) :
    StrictMonoOn (cosineCoordinate m)
      (Set.Icc (lastClock m hm - 1 / 4) (lastClock m hm + 1 / 4)) := by
  intro a ha b hb hab
  rw [lastClock_eq] at ha hb
  have ha' : a ∈ Set.Icc (2 * (m : ℝ) - 1) (2 * (m : ℝ)) :=
    ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hb' : b ∈ Set.Icc (2 * (m : ℝ) - 1) (2 * (m : ℝ)) :=
    ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hta : 2 * (m : ℝ) - a ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [ha'.2], by linarith [ha'.1]⟩
  have htb : 2 * (m : ℝ) - b ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hb'.2], by linarith [hb'.1]⟩
  rw [cosine_lastCell m hm a ha', cosine_lastCell m hm b hb']
  exact halfCos_strictAntiOn htb hta (by linarith)

/-- The two physical first attachments select the same original first crossing root. -/
theorem firstEndRoot_eq (m : ℕ) (hm : 0 < m) (p : Fin 2) :
    endRoot m hm (firstCapIndex p) = zeroHalf m hm := by
  rw [endRoot_eq_vector]
  fin_cases p <;> simp [firstCapIndex]

/-- The two physical last attachments select the same original last crossing root. -/
theorem lastEndRoot_eq (m : ℕ) (hm : 0 < m) (p : Fin 2) :
    endRoot m hm (lastCapIndex p) = lastHalf m hm := by
  rw [endRoot_eq_vector]
  fin_cases p <;> simp [lastCapIndex]

private theorem firstActualInverse_quarter (m : ℕ) (hm : 0 < m) (c : ℝ) :
    actualInverse m (zeroHalf m hm) c ∈
      Set.Icc (firstClock m hm - 1 / 4) (firstClock m hm + 1 / 4) := by
  have h := cosineChart_source_range m (zeroHalf m hm)
    (actualInverse_mem_source m (zeroHalf m hm) c)
  exact ⟨h.1.le, h.2.le⟩

private theorem lastActualInverse_quarter (m : ℕ) (hm : 0 < m) (c : ℝ) :
    actualInverse m (lastHalf m hm) c ∈
      Set.Icc (lastClock m hm - 1 / 4) (lastClock m hm + 1 / 4) := by
  have h := cosineChart_source_range m (lastHalf m hm)
    (actualInverse_mem_source m (lastHalf m hm) c)
  exact ⟨h.1.le, h.2.le⟩

theorem firstInverseClock_bounds (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (c : ℝ) (hc : 0 < c) (hsmall : c < 3 * firstRadius m hm / 2) :
    coarseLower m hm < actualInverse m (endRoot m hm (firstCapIndex p)) c ∧
      actualInverse m (endRoot m hm (firstCapIndex p)) c < firstClock m hm := by
  rw [firstEndRoot_eq]
  have hR := firstRadius_pos m hm
  have hval : cosineCoordinate m (actualInverse m (zeroHalf m hm) c) = c := by
    rw [cosineCoordinate_actualInverse, safeClamp_identity _ (targetRadius_pos _ _)]
    change |c| ≤ 4 * firstRadius m hm
    rw [abs_of_pos hc]
    linarith
  have hlval : cosineCoordinate m (coarseLower m hm) = 3 * firstRadius m hm / 2 := by
    rw [coarseLower, cosineCoordinate_actualInverse,
      safeClamp_identity _ (targetRadius_pos _ _)]
    change |3 * firstRadius m hm / 2| ≤ 4 * firstRadius m hm
    rw [abs_of_pos (by positivity)]
    linarith
  have hrval : cosineCoordinate m (firstClock m hm) = 0 :=
    cosineCoordinate_root m (zeroHalf m hm)
  have ha := firstActualInverse_quarter m hm c
  have hl : coarseLower m hm ∈
      Set.Icc (firstClock m hm - 1 / 4) (firstClock m hm + 1 / 4) :=
    firstActualInverse_quarter m hm _
  have hr : firstClock m hm ∈
      Set.Icc (firstClock m hm - 1 / 4) (firstClock m hm + 1 / 4) :=
    ⟨by linarith, by linarith⟩
  constructor
  · by_contra hn
    have hh := (firstQuarterCosine_strictAnti m hm).antitoneOn ha hl (le_of_not_gt hn)
    rw [hval, hlval] at hh
    linarith
  · by_contra hn
    have hh := (firstQuarterCosine_strictAnti m hm).antitoneOn hr ha (le_of_not_gt hn)
    rw [hval, hrval] at hh
    linarith

theorem lastInverseClock_bounds (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (c : ℝ) (hc : 0 < c) (hsmall : c < 3 * lastRadius m hm / 2) :
    lastClock m hm < actualInverse m (endRoot m hm (lastCapIndex p)) c ∧
      actualInverse m (endRoot m hm (lastCapIndex p)) c < coarseUpper m hm := by
  rw [lastEndRoot_eq]
  have hR := lastRadius_pos m hm
  have hval : cosineCoordinate m (actualInverse m (lastHalf m hm) c) = c := by
    rw [cosineCoordinate_actualInverse, safeClamp_identity _ (targetRadius_pos _ _)]
    change |c| ≤ 4 * lastRadius m hm
    rw [abs_of_pos hc]
    linarith
  have hrval : cosineCoordinate m (coarseUpper m hm) = 3 * lastRadius m hm / 2 := by
    rw [coarseUpper, cosineCoordinate_actualInverse,
      safeClamp_identity _ (targetRadius_pos _ _)]
    change |3 * lastRadius m hm / 2| ≤ 4 * lastRadius m hm
    rw [abs_of_pos (by positivity)]
    linarith
  have hlval : cosineCoordinate m (lastClock m hm) = 0 :=
    cosineCoordinate_root m (lastHalf m hm)
  have ha := lastActualInverse_quarter m hm c
  have hr : coarseUpper m hm ∈
      Set.Icc (lastClock m hm - 1 / 4) (lastClock m hm + 1 / 4) :=
    lastActualInverse_quarter m hm _
  have hl : lastClock m hm ∈
      Set.Icc (lastClock m hm - 1 / 4) (lastClock m hm + 1 / 4) :=
    ⟨by linarith, by linarith⟩
  constructor
  · by_contra hn
    have hh := (lastQuarterCosine_strictMono m hm).monotoneOn ha hl (le_of_not_gt hn)
    rw [hval, hlval] at hh
    linarith
  · by_contra hn
    have hh := (lastQuarterCosine_strictMono m hm).monotoneOn hr ha (le_of_not_gt hn)
    rw [hval, hrval] at hh
    linarith

private theorem capGap_core_lt (R : ℝ) (hR : 0 < R) (y : ℝ) (hy : |y| ≤ R) :
    capGap R (R / 2) y < 3 * R / 2 := by
  have hs := capGap_sq R (R / 2) (by linarith : 0 < R / 2) y
  have hb := capBump_le_one R y
  have hy2 : y ^ 2 ≤ R ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg y) hR.le).mpr hy
  have hb2 := mul_le_mul_of_nonneg_left hb (sq_nonneg (R / 2))
  have hg := capGap_pos R (R / 2) (by linarith : 0 < R / 2) y
  unfold capRadicand at hs
  nlinarith [sq_pos_of_pos hR]

def firstWidthClock (m : ℕ) (hm : 0 < m) : C(Width, ℝ) where
  toFun u := actualInverse m (endRoot m hm (firstCapIndex 0))
    (capGap (firstRadius m hm) (firstRadius m hm / 2)
      (capY (firstRadius m hm) (firstRadius_pos m hm) u))
  continuous_toFun :=
    (actualInverse_smooth m _).continuous.comp
      ((capGap_smooth _ _ (by linarith [firstRadius_pos m hm])).continuous.comp
        (capY_continuous _ (firstRadius_pos m hm)))

def lastWidthClock (m : ℕ) (hm : 0 < m) : C(Width, ℝ) where
  toFun u := actualInverse m (endRoot m hm (lastCapIndex 0))
    (capGap (lastRadius m hm) (lastRadius m hm / 2)
      (capY (lastRadius m hm) (lastRadius_pos m hm) u))
  continuous_toFun :=
    (actualInverse_smooth m _).continuous.comp
      ((capGap_smooth _ _ (by linarith [lastRadius_pos m hm])).continuous.comp
        (capY_continuous _ (lastRadius_pos m hm)))

theorem widthClock_bounds (m : ℕ) (hm : 0 < m) (u : Width) :
    coarseLower m hm < firstWidthClock m hm u ∧
      firstWidthClock m hm u < firstClock m hm ∧
      firstClock m hm < lastClock m hm ∧
      lastClock m hm < lastWidthClock m hm u ∧
      lastWidthClock m hm u < coarseUpper m hm := by
  let yF := capY (firstRadius m hm) (firstRadius_pos m hm) u
  let yL := capY (lastRadius m hm) (lastRadius_pos m hm) u
  have hF := firstInverseClock_bounds m hm 0
    (capGap (firstRadius m hm) (firstRadius m hm / 2) yF)
    (capGap_pos _ _ (by linarith [firstRadius_pos m hm]) yF)
    (capGap_core_lt _ (firstRadius_pos m hm) yF
      (capY_bound _ (firstRadius_pos m hm) u))
  have hL := lastInverseClock_bounds m hm 0
    (capGap (lastRadius m hm) (lastRadius m hm / 2) yL)
    (capGap_pos _ _ (by linarith [lastRadius_pos m hm]) yL)
    (capGap_core_lt _ (lastRadius_pos m hm) yL
      (capY_bound _ (lastRadius_pos m hm) u))
  exact ⟨hF.1, hF.2, firstClock_lt_lastClock m hm, hL.1, hL.2⟩

private theorem strictAntiOn_le_iff {f : ℝ → ℝ} {S : Set ℝ}
    (hf : StrictAntiOn f S) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    f a ≤ f b ↔ b ≤ a := by
  constructor
  · intro h
    by_contra hn
    exact (hf ha hb (lt_of_not_ge hn)).not_ge h
  · exact hf.antitoneOn hb ha

private theorem strictMonoOn_le_iff {f : ℝ → ℝ} {S : Set ℝ}
    (hf : StrictMonoOn f S) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    f a ≤ f b ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hn
    exact (hf hb ha (lt_of_not_ge hn)).not_ge h
  · exact hf.monotoneOn ha hb

theorem firstWidthClock_cosine (m : ℕ) (hm : 0 < m) (u : Width) :
    cosineCoordinate m (firstWidthClock m hm u) =
      capGap (firstRadius m hm) (firstRadius m hm / 2)
        (capY (firstRadius m hm) (firstRadius_pos m hm) u) := by
  change cosineCoordinate m (actualInverse m (endRoot m hm (firstCapIndex 0)) _) = _
  rw [firstEndRoot_eq, cosineCoordinate_actualInverse,
    safeClamp_identity _ (targetRadius_pos _ _)]
  change |capGap (firstRadius m hm) (firstRadius m hm / 2)
    (capY (firstRadius m hm) (firstRadius_pos m hm) u)| ≤ 4 * firstRadius m hm
  rw [abs_of_pos (capGap_pos _ _ (by linarith [firstRadius_pos m hm]) _)]
  linarith [capGap_core_lt _ (firstRadius_pos m hm)
    (capY (firstRadius m hm) (firstRadius_pos m hm) u)
    (capY_bound _ (firstRadius_pos m hm) u), firstRadius_pos m hm]

theorem lastWidthClock_cosine (m : ℕ) (hm : 0 < m) (u : Width) :
    cosineCoordinate m (lastWidthClock m hm u) =
      capGap (lastRadius m hm) (lastRadius m hm / 2)
        (capY (lastRadius m hm) (lastRadius_pos m hm) u) := by
  change cosineCoordinate m (actualInverse m (endRoot m hm (lastCapIndex 0)) _) = _
  rw [lastEndRoot_eq, cosineCoordinate_actualInverse,
    safeClamp_identity _ (targetRadius_pos _ _)]
  change |capGap (lastRadius m hm) (lastRadius m hm / 2)
    (capY (lastRadius m hm) (lastRadius_pos m hm) u)| ≤ 4 * lastRadius m hm
  rw [abs_of_pos (capGap_pos _ _ (by linarith [lastRadius_pos m hm]) _)]
  linarith [capGap_core_lt _ (lastRadius_pos m hm)
    (capY (lastRadius m hm) (lastRadius_pos m hm) u)
    (capY_bound _ (lastRadius_pos m hm) u), lastRadius_pos m hm]

private theorem firstTail_quarter (m : ℕ) (hm : 0 < m) (s : ℝ)
    (hL : coarseLower m hm ≤ s) (hF : s ≤ firstClock m hm) :
    s ∈ Set.Icc (firstClock m hm - 1 / 4) (firstClock m hm + 1 / 4) := by
  constructor
  · rw [firstClock_eq]
    linarith [coarseLower_quarter m hm]
  · linarith

private theorem lastTail_quarter (m : ℕ) (hm : 0 < m) (s : ℝ)
    (hL : lastClock m hm ≤ s) (hU : s ≤ coarseUpper m hm) :
    s ∈ Set.Icc (lastClock m hm - 1 / 4) (lastClock m hm + 1 / 4) := by
  constructor
  · linarith
  · rw [lastClock_eq]
    linarith [coarseUpper_quarter m hm]

theorem firstTail_cosine_nonneg (m : ℕ) (hm : 0 < m) (s : ℝ)
    (hL : coarseLower m hm ≤ s) (hF : s ≤ firstClock m hm) :
    0 ≤ cosineCoordinate m s := by
  have hr : firstClock m hm ∈
      Set.Icc (firstClock m hm - 1 / 4) (firstClock m hm + 1 / 4) :=
    ⟨by linarith, by linarith⟩
  have h := (firstQuarterCosine_strictAnti m hm).antitoneOn
    (firstTail_quarter m hm s hL hF) hr hF
  simpa only [firstClock, cosineCoordinate_root] using h

theorem lastTail_cosine_nonneg (m : ℕ) (hm : 0 < m) (s : ℝ)
    (hL : lastClock m hm ≤ s) (hU : s ≤ coarseUpper m hm) :
    0 ≤ cosineCoordinate m s := by
  have hr : lastClock m hm ∈
      Set.Icc (lastClock m hm - 1 / 4) (lastClock m hm + 1 / 4) :=
    ⟨by linarith, by linarith⟩
  have h := (lastQuarterCosine_strictMono m hm).monotoneOn hr
    (lastTail_quarter m hm s hL hU) hL
  simpa only [lastClock, cosineCoordinate_root] using h

private theorem firstEndGate_iff_widthClock (m : ℕ) (hm : 0 < m)
    (x : EuclideanSpace ℝ (Fin 2)) (hx : |x 1| ≤ 1)
    (hL : coarseLower m hm ≤ x 0) :
    x ∈ firstEndGate m hm ↔ firstWidthClock m hm ⟨x 1, abs_le.mp hx⟩ ≤ x 0 := by
  let u : Width := ⟨x 1, abs_le.mp hx⟩
  change (firstClock m hm ≤ x 0 ∨
    (|(u : ℝ) * cosineCoordinate m (x 0)| ≤ firstRadius m hm ∧
      cosineCoordinate m (x 0) ≤ capGap (firstRadius m hm) (firstRadius m hm / 2)
        ((u : ℝ) * cosineCoordinate m (x 0)))) ↔ firstWidthClock m hm u ≤ x 0
  by_cases hs : firstClock m hm ≤ x 0
  · constructor
    · intro _
      exact (widthClock_bounds m hm u).2.1.le.trans hs
    · intro _
      exact Or.inl hs
  · simp only [hs, false_or]
    have hq := firstTail_quarter m hm (x 0) hL (le_of_not_ge hs)
    have ha : firstWidthClock m hm u ∈
        Set.Icc (firstClock m hm - 1 / 4) (firstClock m hm + 1 / 4) := by
      change actualInverse m (endRoot m hm (firstCapIndex 0)) _ ∈ _
      rw [firstEndRoot_eq]
      exact firstActualInverse_quarter m hm _
    have hcap := capGate_iff_clockBound (firstRadius m hm) (firstRadius_pos m hm) u
      (cosineCoordinate m (x 0)) (firstTail_cosine_nonneg m hm _ hL (le_of_not_ge hs))
    have horder : cosineCoordinate m (x 0) ≤
        capGap (firstRadius m hm) (firstRadius m hm / 2)
          (capY (firstRadius m hm) (firstRadius_pos m hm) u) ↔
        firstWidthClock m hm u ≤ x 0 := by
      rw [← firstWidthClock_cosine]
      exact strictAntiOn_le_iff (firstQuarterCosine_strictAnti m hm) hq ha
    exact hcap.trans horder

private theorem lastEndGate_iff_widthClock (m : ℕ) (hm : 0 < m)
    (x : EuclideanSpace ℝ (Fin 2)) (hx : |x 1| ≤ 1)
    (hU : x 0 ≤ coarseUpper m hm) :
    x ∈ lastEndGate m hm ↔ x 0 ≤ lastWidthClock m hm ⟨x 1, abs_le.mp hx⟩ := by
  let u : Width := ⟨x 1, abs_le.mp hx⟩
  change (x 0 ≤ lastClock m hm ∨
    (|(u : ℝ) * cosineCoordinate m (x 0)| ≤ lastRadius m hm ∧
      cosineCoordinate m (x 0) ≤ capGap (lastRadius m hm) (lastRadius m hm / 2)
        ((u : ℝ) * cosineCoordinate m (x 0)))) ↔ x 0 ≤ lastWidthClock m hm u
  by_cases hs : x 0 ≤ lastClock m hm
  · constructor
    · intro _
      exact hs.trans (widthClock_bounds m hm u).2.2.2.1.le
    · intro _
      exact Or.inl hs
  · simp only [hs, false_or]
    have hq := lastTail_quarter m hm (x 0) (le_of_not_ge hs) hU
    have hb : lastWidthClock m hm u ∈
        Set.Icc (lastClock m hm - 1 / 4) (lastClock m hm + 1 / 4) := by
      change actualInverse m (endRoot m hm (lastCapIndex 0)) _ ∈ _
      rw [lastEndRoot_eq]
      exact lastActualInverse_quarter m hm _
    have hcap := capGate_iff_clockBound (lastRadius m hm) (lastRadius_pos m hm) u
      (cosineCoordinate m (x 0)) (lastTail_cosine_nonneg m hm _ (le_of_not_ge hs) hU)
    have horder : cosineCoordinate m (x 0) ≤
        capGap (lastRadius m hm) (lastRadius m hm / 2)
          (capY (lastRadius m hm) (lastRadius_pos m hm) u) ↔
        x 0 ≤ lastWidthClock m hm u := by
      rw [← lastWidthClock_cosine]
      exact strictMonoOn_le_iff (lastQuarterCosine_strictMono m hm) hq hb
    exact hcap.trans horder

theorem trimmedBandSource_iff_width (m : ℕ) (hm : 0 < m)
    (x : EuclideanSpace ℝ (Fin 2)) (hx : |x 1| ≤ 1) :
    x ∈ trimmedBandSource m hm ↔
      firstWidthClock m hm ⟨x 1, abs_le.mp hx⟩ ≤ x 0 ∧
        x 0 ≤ lastWidthClock m hm ⟨x 1, abs_le.mp hx⟩ := by
  constructor
  · intro h
    have hL : coarseLower m hm ≤ x 0 := h.1.1.2.1
    have hU : x 0 ≤ coarseUpper m hm := h.1.1.2.2
    exact ⟨(firstEndGate_iff_widthClock m hm x hx hL).mp h.1.2,
      (lastEndGate_iff_widthClock m hm x hx hU).mp h.2⟩
  · intro h
    have hw := widthClock_bounds m hm (⟨x 1, abs_le.mp hx⟩ : Width)
    have hL : coarseLower m hm ≤ x 0 := hw.1.le.trans h.1
    have hU : x 0 ≤ coarseUpper m hm := h.2.trans hw.2.2.2.2.le
    have hbox : x ∈ boxBandSource m := by
      refine ⟨⟨?_, ?_⟩, hx⟩
      · linarith [coarseLower_quarter m hm]
      · change x 0 ≤ Family.DoubleTwistLayout.width m - 1
        unfold Family.DoubleTwistLayout.width
        linarith [coarseUpper_quarter m hm]
    exact ⟨⟨⟨hbox, hL, hU⟩, (firstEndGate_iff_widthClock m hm x hx hL).mpr h.1⟩,
      (lastEndGate_iff_widthClock m hm x hx hU).mpr h.2⟩

private theorem widthClock_gap_pos (m : ℕ) (hm : 0 < m) (u : Width) :
    0 < lastWidthClock m hm u - firstWidthClock m hm u := by
  have h := widthClock_bounds m hm u
  exact sub_pos.mpr (h.2.1.trans (h.2.2.1.trans h.2.2.2.1))

def bandRectanglePoint (m : ℕ) (hm : 0 < m) (q : Rect) :
    EuclideanSpace ℝ (Fin 2) :=
  bandCoordinates.symm
    (firstWidthClock m hm q.2 +
      (lastWidthClock m hm q.2 - firstWidthClock m hm q.2) * (q.1 : ℝ),
      (q.2 : ℝ))

@[simp] theorem bandRectanglePoint_clock (m : ℕ) (hm : 0 < m) (q : Rect) :
    bandRectanglePoint m hm q 0 = firstWidthClock m hm q.2 +
      (lastWidthClock m hm q.2 - firstWidthClock m hm q.2) * (q.1 : ℝ) :=
  congrArg Prod.fst (bandCoordinates.apply_symm_apply
    (firstWidthClock m hm q.2 +
      (lastWidthClock m hm q.2 - firstWidthClock m hm q.2) * (q.1 : ℝ), (q.2 : ℝ)))

@[simp] theorem bandRectanglePoint_width (m : ℕ) (hm : 0 < m) (q : Rect) :
    bandRectanglePoint m hm q 1 = (q.2 : ℝ) :=
  congrArg Prod.snd (bandCoordinates.apply_symm_apply
    (firstWidthClock m hm q.2 +
      (lastWidthClock m hm q.2 - firstWidthClock m hm q.2) * (q.1 : ℝ), (q.2 : ℝ)))

theorem bandRectanglePoint_mem (m : ℕ) (hm : 0 < m) (q : Rect) :
    bandRectanglePoint m hm q ∈ trimmedBandSource m hm := by
  have hx : |bandRectanglePoint m hm q 1| ≤ 1 := by
    rw [bandRectanglePoint_width]
    exact abs_le.mpr q.2.property
  apply (trimmedBandSource_iff_width m hm _ hx).mpr
  have hu : (⟨bandRectanglePoint m hm q 1, abs_le.mp hx⟩ : Width) = q.2 :=
    Subtype.ext (bandRectanglePoint_width m hm q)
  rw [hu, bandRectanglePoint_clock]
  change firstWidthClock m hm q.2 ≤ firstWidthClock m hm q.2 +
      (lastWidthClock m hm q.2 - firstWidthClock m hm q.2) * (q.1 : ℝ) ∧
    firstWidthClock m hm q.2 +
      (lastWidthClock m hm q.2 - firstWidthClock m hm q.2) * (q.1 : ℝ) ≤
        lastWidthClock m hm q.2
  have hd := widthClock_gap_pos m hm q.2
  constructor
  · nlinarith [mul_nonneg hd.le q.1.property.1]
  · nlinarith [mul_nonneg hd.le (sub_nonneg.mpr q.1.property.2)]

def bandRectangleMap (m : ℕ) (hm : 0 < m) (q : Rect) :
    ↥(trimmedBandSource m hm) := ⟨bandRectanglePoint m hm q, bandRectanglePoint_mem m hm q⟩

/-- The explicit normalized-clock inverse on the WHOLE actual trimmed source. -/
def bandRectangleInverse (m : ℕ) (hm : 0 < m) (x : ↥(trimmedBandSource m hm)) : Rect := by
  let u : Width := ⟨(x : EuclideanSpace ℝ (Fin 2)) 1, abs_le.mp x.property.1.1.1.2⟩
  have hs := (trimmedBandSource_iff_width m hm (x : EuclideanSpace ℝ (Fin 2))
    x.property.1.1.1.2).mp x.property
  have hd := widthClock_gap_pos m hm u
  refine (⟨((x : EuclideanSpace ℝ (Fin 2)) 0 - firstWidthClock m hm u) /
    (lastWidthClock m hm u - firstWidthClock m hm u), ⟨?_, ?_⟩⟩, u)
  · exact div_nonneg (sub_nonneg.mpr hs.1) hd.le
  · apply (div_le_iff₀ hd).mpr
    simpa only [one_mul] using sub_le_sub_right hs.2 (firstWidthClock m hm u)

@[simp] theorem bandRectangleInverse_width (m : ℕ) (hm : 0 < m)
    (x : ↥(trimmedBandSource m hm)) :
    ((bandRectangleInverse m hm x).2 : ℝ) = (x : EuclideanSpace ℝ (Fin 2)) 1 := rfl

theorem bandRectangleInverse_clock (m : ℕ) (hm : 0 < m) (x : ↥(trimmedBandSource m hm)) :
    ((bandRectangleInverse m hm x).1 : ℝ) =
      ((x : EuclideanSpace ℝ (Fin 2)) 0 -
        firstWidthClock m hm ⟨(x : EuclideanSpace ℝ (Fin 2)) 1, abs_le.mp x.property.1.1.1.2⟩) /
      (lastWidthClock m hm ⟨(x : EuclideanSpace ℝ (Fin 2)) 1, abs_le.mp x.property.1.1.1.2⟩ -
        firstWidthClock m hm ⟨(x : EuclideanSpace ℝ (Fin 2)) 1, abs_le.mp x.property.1.1.1.2⟩) := rfl

private def bandRectangleEquiv (m : ℕ) (hm : 0 < m) :
    Rect ≃ ↥(trimmedBandSource m hm) where
  toFun := bandRectangleMap m hm
  invFun := bandRectangleInverse m hm
  left_inv q := by
    apply Prod.ext
    · apply Subtype.ext
      rw [bandRectangleInverse_clock]
      simp only [bandRectangleMap, bandRectanglePoint_clock, bandRectanglePoint_width]
      change (firstWidthClock m hm q.2 +
        (lastWidthClock m hm q.2 - firstWidthClock m hm q.2) * (q.1 : ℝ) -
        firstWidthClock m hm q.2) /
        (lastWidthClock m hm q.2 - firstWidthClock m hm q.2) = (q.1 : ℝ)
      exact (div_eq_iff (widthClock_gap_pos m hm q.2).ne').mpr (by ring)
    · apply Subtype.ext
      rw [bandRectangleInverse_width]
      exact bandRectanglePoint_width m hm q
  right_inv x := by
    let u : Width := ⟨(x : EuclideanSpace ℝ (Fin 2)) 1, abs_le.mp x.property.1.1.1.2⟩
    apply Subtype.ext
    apply bandCoordinates.injective
    apply Prod.ext
    · change bandRectanglePoint m hm (bandRectangleInverse m hm x) 0 =
        (x : EuclideanSpace ℝ (Fin 2)) 0
      rw [bandRectanglePoint_clock]
      change firstWidthClock m hm u +
        (lastWidthClock m hm u - firstWidthClock m hm u) *
          (((x : EuclideanSpace ℝ (Fin 2)) 0 - firstWidthClock m hm u) /
            (lastWidthClock m hm u - firstWidthClock m hm u)) =
        (x : EuclideanSpace ℝ (Fin 2)) 0
      field_simp [(widthClock_gap_pos m hm u).ne']
      ring
    · change bandRectanglePoint m hm (bandRectangleInverse m hm x) 1 =
        (x : EuclideanSpace ℝ (Fin 2)) 1
      rw [bandRectanglePoint_width, bandRectangleInverse_width]

private theorem bandRectangleMap_continuous (m : ℕ) (hm : 0 < m) :
    Continuous (bandRectangleMap m hm) := by
  have hA : Continuous (fun q : Rect => firstWidthClock m hm q.2) :=
    (firstWidthClock m hm).continuous.comp continuous_snd
  have hB : Continuous (fun q : Rect => lastWidthClock m hm q.2) :=
    (lastWidthClock m hm).continuous.comp continuous_snd
  have hS : Continuous (fun q : Rect => (q.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hU : Continuous (fun q : Rect => (q.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hp : Continuous (bandRectanglePoint m hm) :=
    bandCoordinates.symm.continuous.comp ((hA.add ((hB.sub hA).mul hS)).prodMk hU)
  exact hp.subtype_mk _

/-- Exact whole-source topological rectangle, with the explicit normalized-clock inverse. -/
def bandRectangleHomeomorph (m : ℕ) (hm : 0 < m) :
    Rect ≃ₜ ↥(trimmedBandSource m hm) :=
  (bandRectangleEquiv m hm).toHomeomorphOfContinuousClosed
    (bandRectangleMap_continuous m hm) (bandRectangleMap_continuous m hm).isClosedMap

theorem bandRectangleHomeomorph_formula (m : ℕ) (hm : 0 < m) (q : Rect) :
    (bandRectangleHomeomorph m hm q : EuclideanSpace ℝ (Fin 2)) =
      bandCoordinates.symm
        (firstWidthClock m hm q.2 +
          (lastWidthClock m hm q.2 - firstWidthClock m hm q.2) * (q.1 : ℝ), (q.2 : ℝ)) := rfl

theorem bandRectangleHomeomorph_symm_formula (m : ℕ) (hm : 0 < m)
    (x : ↥(trimmedBandSource m hm)) :
    (bandRectangleHomeomorph m hm).symm x = bandRectangleInverse m hm x := rfl
private def compactDescent
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace X] [T2Space Y]
    (q : C(X, Y)) (hq : Function.Surjective q) (f : C(X, Z))
    (hf : ∀ a b, q a = q b → f a = f b) : C(Y, Z) where
  toFun y := f (hq y).choose
  continuous_toFun := by
    apply (IsQuotientMap.of_surjective_continuous hq q.continuous).continuous_iff.mpr
    change Continuous (fun x => f (hq (q x)).choose)
    have hfn : (fun x => f (hq (q x)).choose) = f := by
      funext x
      exact hf _ _ (hq (q x)).choose_spec
    rw [hfn]
    exact f.continuous

private theorem compactDescent_comp
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace X] [T2Space Y]
    (q : C(X, Y)) (hq : Function.Surjective q) (f : C(X, Z))
    (hf : ∀ a b, q a = q b → f a = f b) (a : X) :
    compactDescent q hq f hf (q a) = f a :=
  hf _ _ (hq (q a)).choose_spec

private theorem bowlNullhomotopic (m : ℕ) (hm : 0 < m) :
    (ContinuousMap.id (Family.DoubleTwistSeifertNegativeBowl.Bowl m hm)).Nullhomotopic := by
  let _ := Family.DoubleTwistSeifertNegativeBowl.bowl_contractibleSpace m hm
  exact id_nullhomotopic _

def bowlBase (m : ℕ) (hm : 0 < m) :
    Family.DoubleTwistSeifertNegativeBowl.Bowl m hm :=
  (bowlNullhomotopic m hm).choose

def bowlContraction (m : ℕ) (hm : 0 < m) :
    ContinuousMap.Homotopy
      (ContinuousMap.id (Family.DoubleTwistSeifertNegativeBowl.Bowl m hm))
      (ContinuousMap.const (Family.DoubleTwistSeifertNegativeBowl.Bowl m hm) (bowlBase m hm)) :=
  (bowlNullhomotopic m hm).choose_spec.some


/-- The literal compact cone used to shrink transverse attachment width. -/
abbrev WidthCone :=
  {rv : unitInterval × Width // |(rv.2 : ℝ)| ≤ 1 - (rv.1 : ℝ)}

instance widthConeCompactSpace : CompactSpace WidthCone := by
  have hclosed : IsClosed
      {rv : unitInterval × Width | |(rv.2 : ℝ)| ≤ 1 - (rv.1 : ℝ)} :=
    isClosed_le
      (continuous_abs.comp (continuous_subtype_val.comp continuous_snd))
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
  exact isCompact_iff_compactSpace.mp hclosed.isCompact

private theorem widthCone_scaled_bound (r : unitInterval) (u : Width) :
    |(1 - (r : ℝ)) * (u : ℝ)| ≤ 1 - (r : ℝ) := by
  have hr : 0 ≤ 1 - (r : ℝ) := sub_nonneg.mpr r.property.2
  rw [abs_mul, abs_of_nonneg hr]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (abs_le.mpr u.property) hr

private def widthConeScaledWidth (r : unitInterval) (u : Width) : Width :=
  ⟨(1 - (r : ℝ)) * (u : ℝ),
    abs_le.mp ((widthCone_scaled_bound r u).trans (by linarith [r.property.1]))⟩

def widthConePresentation : C(unitInterval × Width, WidthCone) where
  toFun q := ⟨(q.1, widthConeScaledWidth q.1 q.2), widthCone_scaled_bound q.1 q.2⟩
  continuous_toFun := by
    have hW : Continuous (fun q : unitInterval × Width =>
        (1 - (q.1 : ℝ)) * (q.2 : ℝ)) :=
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd)
    have hscaled : Continuous (fun q : unitInterval × Width =>
        widthConeScaledWidth q.1 q.2) := hW.subtype_mk _
    exact (continuous_fst.prodMk hscaled).subtype_mk _

@[simp] theorem widthConePresentation_time (q : unitInterval × Width) :
    (widthConePresentation q).val.1 = q.1 := rfl

@[simp] theorem widthConePresentation_width (q : unitInterval × Width) :
    ((widthConePresentation q).val.2 : ℝ) = (1 - (q.1 : ℝ)) * (q.2 : ℝ) := rfl

theorem widthConePresentation_surjective : Function.Surjective widthConePresentation := by
  intro z
  by_cases hr : (z.val.1 : ℝ) = 1
  · have hz : (z.val.2 : ℝ) = 0 := by
      have h := z.property
      rw [hr, sub_self] at h
      exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
    refine ⟨(z.val.1, ⟨0, by constructor <;> norm_num⟩), ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (1 - (z.val.1 : ℝ)) * 0 = (z.val.2 : ℝ)
      simp only [mul_zero, hz]
  · have hp : 0 < 1 - (z.val.1 : ℝ) :=
      sub_pos.mpr (lt_of_le_of_ne z.val.1.property.2 hr)
    let u : Width := ⟨(z.val.2 : ℝ) / (1 - (z.val.1 : ℝ)), by
      apply abs_le.mp
      rw [abs_div, abs_of_pos hp]
      apply (div_le_iff₀ hp).mpr
      simpa only [one_mul] using z.property⟩
    refine ⟨(z.val.1, u), ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (1 - (z.val.1 : ℝ)) *
        ((z.val.2 : ℝ) / (1 - (z.val.1 : ℝ))) = (z.val.2 : ℝ)
      field_simp [hp.ne']

private def bowlAxisOnProduct (m : ℕ) (hm : 0 < m)
    (A : C(Width, Family.DoubleTwistSeifertNegativeBowl.Bowl m hm)) :
    C(unitInterval × Width, Family.DoubleTwistSeifertNegativeBowl.Bowl m hm) where
  toFun q := bowlContraction m hm (q.1, A q.2)
  continuous_toFun := (bowlContraction m hm).continuous.comp
    (continuous_fst.prodMk (A.continuous.comp continuous_snd))

private theorem bowlAxisOnProduct_fiber (m : ℕ) (hm : 0 < m)
    (A : C(Width, Family.DoubleTwistSeifertNegativeBowl.Bowl m hm))
    (a b : unitInterval × Width) (h : widthConePresentation a = widthConePresentation b) :
    bowlAxisOnProduct m hm A a = bowlAxisOnProduct m hm A b := by
  have hr : a.1 = b.1 := congrArg (fun c : WidthCone => c.val.1) h
  by_cases ha : (a.1 : ℝ) = 1
  · have ha' : a.1 = 1 := Subtype.ext ha
    have hb' : b.1 = 1 := hr.symm.trans ha'
    change bowlContraction m hm (a.1, A a.2) = bowlContraction m hm (b.1, A b.2)
    rw [ha', hb', (bowlContraction m hm).apply_one, (bowlContraction m hm).apply_one]
    rfl
  · have hp : 0 < 1 - (a.1 : ℝ) :=
      sub_pos.mpr (lt_of_le_of_ne a.1.property.2 ha)
    have hw : (1 - (a.1 : ℝ)) * (a.2 : ℝ) =
        (1 - (b.1 : ℝ)) * (b.2 : ℝ) :=
      congrArg (fun c : WidthCone => (c.val.2 : ℝ)) h
    rw [← hr] at hw
    have hab : a.2 = b.2 := Subtype.ext (mul_left_cancel₀ hp.ne' hw)
    rw [Prod.ext hr hab]

/-- Generated cone fill supplier. The argument A is an actual attachment map, not a fill certificate. -/
private def bowlConeFill (m : ℕ) (hm : 0 < m)
    (A : C(Width, Family.DoubleTwistSeifertNegativeBowl.Bowl m hm)) :
    C(WidthCone, Family.DoubleTwistSeifertNegativeBowl.Bowl m hm) :=
  compactDescent widthConePresentation widthConePresentation_surjective
    (bowlAxisOnProduct m hm A) (bowlAxisOnProduct_fiber m hm A)

private theorem bowlConeFill_present (m : ℕ) (hm : 0 < m)
    (A : C(Width, Family.DoubleTwistSeifertNegativeBowl.Bowl m hm))
    (r : unitInterval) (u : Width) :
    bowlConeFill m hm A (widthConePresentation (r, u)) =
      bowlContraction m hm (r, A u) :=
  compactDescent_comp widthConePresentation widthConePresentation_surjective
    (bowlAxisOnProduct m hm A) (bowlAxisOnProduct_fiber m hm A) (r, u)

/-- One literal vertex and the two ordered physical band edges. -/
abbrev Vertex := PUnit
abbrev Edge := Fin 2
def source : Edge → Vertex := fun _ => PUnit.unit
def target : Edge → Vertex := fun _ => PUnit.unit
abbrev Graph := KnotHolonomy.Topology.FiniteMultigraphRealization.Realization source target

def graphBase : Graph :=
  KnotHolonomy.Topology.FiniteMultigraphRealization.vertexMap source target PUnit.unit

theorem bouquet_connected :
    (KnotHolonomy.Topology.FiniteMultigraphRealization.underlying source target).Connected :=
  ⟨SimpleGraph.Preconnected.of_subsingleton⟩

def bouquetTree : KnotHolonomy.Topology.FiniteMultigraphTreeCover.SpanningTree source target :=
  KnotHolonomy.Topology.FiniteMultigraphTreeCover.spanningTreeOfConnected
    source target bouquet_connected

/-- No enumeration choice: the non-tree-edge coordinate is its original physical p=0,1 label. -/
def physicalNonTreeEquiv :
    KnotHolonomy.Topology.FiniteMultigraphTreeCover.NonTreeEdge source target bouquetTree ≃ Fin 2 where
  toFun e := e.val
  invFun p := ⟨p,
    KnotHolonomy.Topology.FiniteMultigraphTreeCover.loop_not_treeEdge
      source target bouquetTree p rfl⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

@[simp] theorem physicalNonTreeEquiv_apply
    (e : KnotHolonomy.Topology.FiniteMultigraphTreeCover.NonTreeEdge source target bouquetTree) :
    physicalNonTreeEquiv e = e.val := rfl

@[simp] theorem physicalNonTreeEquiv_symm_val (p : Fin 2) :
    (physicalNonTreeEquiv.symm p).val = p := rfl

def graphGeneratorLoop (p : Fin 2) : Path graphBase graphBase :=
  KnotHolonomy.Topology.FiniteMultigraphTreeCover.generatorLoop
    source target bouquetTree PUnit.unit (physicalNonTreeEquiv.symm p)

def graphH1Physical : SurfaceHomology.H1Q Graph ≃ₗ[ℚ] (Fin 2 → ℚ) :=
  (FiniteMultigraphHomology.graphH1EquivOriginal source target bouquetTree PUnit.unit).trans
    (KnotHolonomy.Topology.FiniteFreeHomologyAlgebra.coordinateReindex ℚ physicalNonTreeEquiv)

theorem graphH1Physical_generator (p : Fin 2) (q : ℚ) :
    graphH1Physical (q • KnotHolonomy.Topology.SingularLoopClass.loopClass (graphGeneratorLoop p)) =
      Pi.single p q := by
  change KnotHolonomy.Topology.FiniteFreeHomologyAlgebra.coordinateReindex ℚ physicalNonTreeEquiv
    (FiniteMultigraphHomology.graphH1EquivOriginal source target bouquetTree PUnit.unit
      (q • KnotHolonomy.Topology.SingularLoopClass.loopClass
        (KnotHolonomy.Topology.FiniteMultigraphTreeCover.generatorLoop
          source target bouquetTree PUnit.unit (physicalNonTreeEquiv.symm p)))) = _
  rw [FiniteMultigraphHomology.graphH1EquivOriginal_loop,
    KnotHolonomy.Topology.FiniteFreeHomologyAlgebra.coordinateReindex_single]
  simp only [Equiv.apply_symm_apply]

/-- The literal time/rectangle domain for the three closed pieces of the surface homotopy. -/
private abbrev BandHomotopyDomain := unitInterval × Rect

private def bandLeftPiece : Set BandHomotopyDomain :=
  {q | 3 * (q.2.1 : ℝ) ≤ (q.1 : ℝ)}

private def bandMiddlePiece : Set BandHomotopyDomain :=
  {q | (q.1 : ℝ) ≤ 3 * (q.2.1 : ℝ) ∧
    (q.1 : ℝ) ≤ 3 * (1 - (q.2.1 : ℝ))}

private def bandRightPiece : Set BandHomotopyDomain :=
  {q | 3 * (1 - (q.2.1 : ℝ)) ≤ (q.1 : ℝ)}

private theorem bandTime_continuous :
    Continuous (fun q : BandHomotopyDomain => (q.1 : ℝ)) :=
  continuous_subtype_val.comp continuous_fst

private theorem bandLongitudinal_continuous :
    Continuous (fun q : BandHomotopyDomain => (q.2.1 : ℝ)) :=
  continuous_subtype_val.comp (continuous_fst.comp continuous_snd)

private theorem bandWidth_continuous :
    Continuous (fun q : BandHomotopyDomain => (q.2.2 : ℝ)) :=
  continuous_subtype_val.comp (continuous_snd.comp continuous_snd)

private theorem bandLeftPiece_closed : IsClosed bandLeftPiece :=
  isClosed_le (continuous_const.mul bandLongitudinal_continuous) bandTime_continuous

private theorem bandMiddlePiece_closed : IsClosed bandMiddlePiece :=
  (isClosed_le bandTime_continuous
    (continuous_const.mul bandLongitudinal_continuous)).inter
  (isClosed_le bandTime_continuous
    (continuous_const.mul (continuous_const.sub bandLongitudinal_continuous)))

private theorem bandRightPiece_closed : IsClosed bandRightPiece :=
  isClosed_le
    (continuous_const.mul (continuous_const.sub bandLongitudinal_continuous)) bandTime_continuous

private theorem bandPieces_cover (q : BandHomotopyDomain) :
    q ∈ bandLeftPiece ∨ q ∈ bandMiddlePiece ∨ q ∈ bandRightPiece := by
  by_cases hL : 3 * (q.2.1 : ℝ) ≤ (q.1 : ℝ)
  · exact Or.inl hL
  · by_cases hR : 3 * (1 - (q.2.1 : ℝ)) ≤ (q.1 : ℝ)
    · exact Or.inr (Or.inr hR)
    · exact Or.inr (Or.inl ⟨le_of_not_ge hL, le_of_not_ge hR⟩)

private theorem bandLeftRight_disjoint : Disjoint bandLeftPiece bandRightPiece := by
  apply Set.disjoint_left.mpr
  intro q hL hR
  change 3 * (q.2.1 : ℝ) ≤ (q.1 : ℝ) at hL
  change 3 * (1 - (q.2.1 : ℝ)) ≤ (q.1 : ℝ) at hR
  linarith [q.1.property.2]

private theorem bandMiddle_denominator_pos (q : BandHomotopyDomain) :
    0 < 1 - 2 * (q.1 : ℝ) / 3 := by
  linarith [q.1.property.2]


private theorem bandLeft_parameter_mem (q : ↥bandLeftPiece) :
    (q.val.1 : ℝ) - 3 * (q.val.2.1 : ℝ) ∈ unitInterval := by
  refine ⟨sub_nonneg.mpr q.property, ?_⟩
  linarith [q.val.1.property.2, q.val.2.1.property.1]

private theorem bandRight_parameter_mem (q : ↥bandRightPiece) :
    (q.val.1 : ℝ) - 3 * (1 - (q.val.2.1 : ℝ)) ∈ unitInterval := by
  refine ⟨sub_nonneg.mpr q.property, ?_⟩
  linarith [q.val.1.property.2, q.val.2.1.property.2]

private theorem bandMiddle_parameter_mem (q : ↥bandMiddlePiece) :
    ((q.val.2.1 : ℝ) - (q.val.1 : ℝ) / 3) /
      (1 - 2 * (q.val.1 : ℝ) / 3) ∈ unitInterval := by
  have hd := bandMiddle_denominator_pos q.val
  constructor
  · apply div_nonneg _ hd.le
    linarith [q.property.1]
  · apply (div_le_iff₀ hd).mpr
    linarith [q.property.2]
private def bandLeftConeCoordinate : C(↥bandLeftPiece, WidthCone) where
  toFun q :=
    ⟨(⟨(q.val.1 : ℝ) - 3 * (q.val.2.1 : ℝ), by
        refine ⟨sub_nonneg.mpr q.property, ?_⟩
        linarith [q.val.1.property.2, q.val.2.1.property.1]⟩,
      widthConeScaledWidth q.val.1 q.val.2.2), by
        have h := widthCone_scaled_bound q.val.1 q.val.2.2
        change |(1 - (q.val.1 : ℝ)) * (q.val.2.2 : ℝ)| ≤
          1 - ((q.val.1 : ℝ) - 3 * (q.val.2.1 : ℝ))
        linarith [q.val.2.1.property.1]⟩
  continuous_toFun := by
    have ht := bandTime_continuous.comp (continuous_subtype_val : Continuous
      (Subtype.val : ↥bandLeftPiece → BandHomotopyDomain))
    have hs := bandLongitudinal_continuous.comp (continuous_subtype_val : Continuous
      (Subtype.val : ↥bandLeftPiece → BandHomotopyDomain))
    have hu := bandWidth_continuous.comp (continuous_subtype_val : Continuous
      (Subtype.val : ↥bandLeftPiece → BandHomotopyDomain))
    have hr : Continuous (fun q : ↥bandLeftPiece =>
        (⟨(q.val.1 : ℝ) - 3 * (q.val.2.1 : ℝ), bandLeft_parameter_mem q⟩ : unitInterval)) :=
      (ht.sub (continuous_const.mul hs)).subtype_mk _
    have hw : Continuous (fun q : ↥bandLeftPiece =>
        widthConeScaledWidth q.val.1 q.val.2.2) :=
      ((continuous_const.sub ht).mul hu).subtype_mk _
    exact (hr.prodMk hw).subtype_mk _

private def bandRightConeCoordinate : C(↥bandRightPiece, WidthCone) where
  toFun q :=
    ⟨(⟨(q.val.1 : ℝ) - 3 * (1 - (q.val.2.1 : ℝ)), by
        refine ⟨sub_nonneg.mpr q.property, ?_⟩
        linarith [q.val.1.property.2, q.val.2.1.property.2]⟩,
      widthConeScaledWidth q.val.1 q.val.2.2), by
        have h := widthCone_scaled_bound q.val.1 q.val.2.2
        change |(1 - (q.val.1 : ℝ)) * (q.val.2.2 : ℝ)| ≤
          1 - ((q.val.1 : ℝ) - 3 * (1 - (q.val.2.1 : ℝ)))
        linarith [q.val.2.1.property.2]⟩
  continuous_toFun := by
    have ht := bandTime_continuous.comp (continuous_subtype_val : Continuous
      (Subtype.val : ↥bandRightPiece → BandHomotopyDomain))
    have hs := bandLongitudinal_continuous.comp (continuous_subtype_val : Continuous
      (Subtype.val : ↥bandRightPiece → BandHomotopyDomain))
    have hu := bandWidth_continuous.comp (continuous_subtype_val : Continuous
      (Subtype.val : ↥bandRightPiece → BandHomotopyDomain))
    have hr : Continuous (fun q : ↥bandRightPiece =>
        (⟨(q.val.1 : ℝ) - 3 * (1 - (q.val.2.1 : ℝ)), bandRight_parameter_mem q⟩ : unitInterval)) :=
      (ht.sub (continuous_const.mul (continuous_const.sub hs))).subtype_mk _
    have hw : Continuous (fun q : ↥bandRightPiece =>
        widthConeScaledWidth q.val.1 q.val.2.2) :=
      ((continuous_const.sub ht).mul hu).subtype_mk _
    exact (hr.prodMk hw).subtype_mk _

private def bandMiddleRectangleCoordinate : C(↥bandMiddlePiece, Rect) where
  toFun q :=
    (⟨((q.val.2.1 : ℝ) - (q.val.1 : ℝ) / 3) /
        (1 - 2 * (q.val.1 : ℝ) / 3), by
        have hd := bandMiddle_denominator_pos q.val
        constructor
        · apply div_nonneg _ hd.le
          linarith [q.property.1]
        · apply (div_le_iff₀ hd).mpr
          linarith [q.property.2]⟩,
      widthConeScaledWidth q.val.1 q.val.2.2)
  continuous_toFun := by
    have ht := bandTime_continuous.comp (continuous_subtype_val : Continuous
      (Subtype.val : ↥bandMiddlePiece → BandHomotopyDomain))
    have hs := bandLongitudinal_continuous.comp (continuous_subtype_val : Continuous
      (Subtype.val : ↥bandMiddlePiece → BandHomotopyDomain))
    have hu := bandWidth_continuous.comp (continuous_subtype_val : Continuous
      (Subtype.val : ↥bandMiddlePiece → BandHomotopyDomain))
    have hr : Continuous (fun q : ↥bandMiddlePiece =>
        (⟨((q.val.2.1 : ℝ) - (q.val.1 : ℝ) / 3) /
          (1 - 2 * (q.val.1 : ℝ) / 3), bandMiddle_parameter_mem q⟩ : unitInterval)) :=
      ((hs.sub (ht.div_const 3)).div
        (continuous_const.sub ((continuous_const.mul ht).div_const 3))
        (fun q => (bandMiddle_denominator_pos q.val).ne')).subtype_mk _
    have hw : Continuous (fun q : ↥bandMiddlePiece =>
        widthConeScaledWidth q.val.1 q.val.2.2) :=
      ((continuous_const.sub ht).mul hu).subtype_mk _
    exact hr.prodMk hw

private theorem bandLeftMiddle_seam (q : BandHomotopyDomain)
    (hL : q ∈ bandLeftPiece) (hM : q ∈ bandMiddlePiece) :
    ((bandLeftConeCoordinate ⟨q, hL⟩).val.1 : ℝ) = 0 ∧
      ((bandMiddleRectangleCoordinate ⟨q, hM⟩).1 : ℝ) = 0 := by
  have he : (q.1 : ℝ) = 3 * (q.2.1 : ℝ) := le_antisymm hM.1 hL
  constructor
  · change (q.1 : ℝ) - 3 * (q.2.1 : ℝ) = 0
    linarith
  · change ((q.2.1 : ℝ) - (q.1 : ℝ) / 3) / (1 - 2 * (q.1 : ℝ) / 3) = 0
    rw [show (q.2.1 : ℝ) - (q.1 : ℝ) / 3 = 0 by linarith, zero_div]

private theorem bandMiddleRight_seam (q : BandHomotopyDomain)
    (hM : q ∈ bandMiddlePiece) (hR : q ∈ bandRightPiece) :
    ((bandMiddleRectangleCoordinate ⟨q, hM⟩).1 : ℝ) = 1 ∧
      ((bandRightConeCoordinate ⟨q, hR⟩).val.1 : ℝ) = 0 := by
  have he : (q.1 : ℝ) = 3 * (1 - (q.2.1 : ℝ)) := le_antisymm hM.2 hR
  constructor
  · change ((q.2.1 : ℝ) - (q.1 : ℝ) / 3) / (1 - 2 * (q.1 : ℝ) / 3) = 1
    apply (div_eq_iff (bandMiddle_denominator_pos q).ne').mpr
    linarith
  · change (q.1 : ℝ) - 3 * (1 - (q.2.1 : ℝ)) = 0
    linarith

def endpointClock : Fin 2 → unitInterval := ![0, 1]

def physicalEnd (p ε : Fin 2) : Fin 4 :=
  if ε = 0 then firstCapIndex p else lastCapIndex p

theorem firstEndRadius_eq (m : ℕ) (hm : 0 < m) (p : Fin 2) :
    endRadius m hm (firstCapIndex p) = firstRadius m hm := by
  rw [endRadius_eq_vector]
  fin_cases p <;> simp [firstCapIndex]

theorem lastEndRadius_eq (m : ℕ) (hm : 0 < m) (p : Fin 2) :
    endRadius m hm (lastCapIndex p) = lastRadius m hm := by
  rw [endRadius_eq_vector]
  fin_cases p <;> simp [lastCapIndex]

def endY (m : ℕ) (hm : 0 < m) (p ε : Fin 2) (u : Width) : ℝ :=
  capY (endRadius m hm (physicalEnd p ε)) (endRadius_pos m hm (physicalEnd p ε)) u

def endYHomeomorph (m : ℕ) (hm : 0 < m) (p ε : Fin 2) :
    Width ≃ₜ ↥(Set.Icc (-(endRadius m hm (physicalEnd p ε))) (endRadius m hm (physicalEnd p ε))) :=
  (capRatioHomeomorph (endRadius m hm (physicalEnd p ε))
    (endRadius_pos m hm (physicalEnd p ε))).symm

theorem endY_continuous (m : ℕ) (hm : 0 < m) (p ε : Fin 2) :
    Continuous (endY m hm p ε) :=
  capY_continuous _ (endRadius_pos m hm (physicalEnd p ε))

theorem endY_bound (m : ℕ) (hm : 0 < m) (p ε : Fin 2) (u : Width) :
    |endY m hm p ε u| ≤ endRadius m hm (physicalEnd p ε) :=
  capY_bound _ (endRadius_pos m hm (physicalEnd p ε)) u

theorem endY_range (m : ℕ) (hm : 0 < m) (p ε : Fin 2) :
    Set.range (endY m hm p ε) =
      Set.Icc (-(endRadius m hm (physicalEnd p ε))) (endRadius m hm (physicalEnd p ε)) := by
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    exact abs_le.mp (endY_bound m hm p ε u)
  · intro hy
    let v : ↥(Set.Icc (-(endRadius m hm (physicalEnd p ε))) (endRadius m hm (physicalEnd p ε))) :=
      ⟨y, hy⟩
    refine ⟨(endYHomeomorph m hm p ε).symm v, ?_⟩
    exact congrArg Subtype.val ((endYHomeomorph m hm p ε).apply_symm_apply v)

theorem endY_zero (m : ℕ) (hm : 0 < m) (p ε : Fin 2) :
    endY m hm p ε ⟨0, by constructor <;> norm_num⟩ = 0 :=
  capY_zero _ (endRadius_pos m hm (physicalEnd p ε))

theorem endY_neg_one (m : ℕ) (hm : 0 < m) (p ε : Fin 2) :
    endY m hm p ε ⟨-1, by constructor <;> norm_num⟩ = -(endRadius m hm (physicalEnd p ε)) :=
  capY_neg_one _ (endRadius_pos m hm (physicalEnd p ε))

theorem endY_one (m : ℕ) (hm : 0 < m) (p ε : Fin 2) :
    endY m hm p ε ⟨1, by constructor <;> norm_num⟩ = endRadius m hm (physicalEnd p ε) :=
  capY_one _ (endRadius_pos m hm (physicalEnd p ε))

private theorem endY_first (m : ℕ) (hm : 0 < m) (p : Fin 2) (u : Width) :
    endY m hm p 0 u = capY (firstRadius m hm) (firstRadius_pos m hm) u := by
  simp [endY, physicalEnd, firstEndRadius_eq]

private theorem endY_last (m : ℕ) (hm : 0 < m) (p : Fin 2) (u : Width) :
    endY m hm p 1 u = capY (lastRadius m hm) (lastRadius_pos m hm) u := by
  simp [endY, physicalEnd, lastEndRadius_eq]

private theorem endCoordinates_axis_clock (m : ℕ) (hm : 0 < m) (a : Fin 4) (y : ℝ) :
    endCoordinates m hm a (y, 0) 0 = endClock m hm a y := by
  rw [endCoordinates_formula]
  simp

private theorem endCoordinates_axis_width (m : ℕ) (hm : 0 < m) (a : Fin 4) (y : ℝ) :
    endCoordinates m hm a (y, 0) 1 = y / cosineCoordinate m (endClock m hm a y) := by
  rw [endCoordinates_formula]
  simp

private theorem endClock_endY_first (m : ℕ) (hm : 0 < m) (p : Fin 2) (u : Width) :
    endClock m hm (physicalEnd p 0) (endY m hm p 0 u) = firstWidthClock m hm u := by
  simp [endClock_formula, physicalEnd, endY, firstEndRoot_eq, firstEndRadius_eq, firstWidthClock]

private theorem endClock_endY_last (m : ℕ) (hm : 0 < m) (p : Fin 2) (u : Width) :
    endClock m hm (physicalEnd p 1) (endY m hm p 1 u) = lastWidthClock m hm u := by
  simp [endClock_formula, physicalEnd, endY, lastEndRoot_eq, lastEndRadius_eq, lastWidthClock]

private theorem bandRectangle_first_end (m : ℕ) (hm : 0 < m) (p : Fin 2) (u : Width) :
    (bandRectangleHomeomorph m hm (endpointClock 0, u) : EuclideanSpace ℝ (Fin 2)) =
      endCoordinates m hm (physicalEnd p 0) (endY m hm p 0 u, 0) := by
  apply bandCoordinates.injective
  apply Prod.ext
  · change bandRectanglePoint m hm (endpointClock 0, u) 0 =
      endCoordinates m hm (physicalEnd p 0) (endY m hm p 0 u, 0) 0
    rw [bandRectanglePoint_clock, endCoordinates_axis_clock, endClock_endY_first]
    simp [endpointClock]
  · change bandRectanglePoint m hm (endpointClock 0, u) 1 =
      endCoordinates m hm (physicalEnd p 0) (endY m hm p 0 u, 0) 1
    rw [bandRectanglePoint_width, endCoordinates_axis_width,
      endClock_endY_first, firstWidthClock_cosine, endY_first]
    exact (capY_ratio _ (firstRadius_pos m hm) u).symm

private theorem bandRectangle_last_end (m : ℕ) (hm : 0 < m) (p : Fin 2) (u : Width) :
    (bandRectangleHomeomorph m hm (endpointClock 1, u) : EuclideanSpace ℝ (Fin 2)) =
      endCoordinates m hm (physicalEnd p 1) (endY m hm p 1 u, 0) := by
  apply bandCoordinates.injective
  apply Prod.ext
  · change bandRectanglePoint m hm (endpointClock 1, u) 0 =
      endCoordinates m hm (physicalEnd p 1) (endY m hm p 1 u, 0) 0
    rw [bandRectanglePoint_clock, endCoordinates_axis_clock, endClock_endY_last]
    change firstWidthClock m hm u +
      (lastWidthClock m hm u - firstWidthClock m hm u) * (1 : ℝ) = lastWidthClock m hm u
    ring
  · change bandRectanglePoint m hm (endpointClock 1, u) 1 =
      endCoordinates m hm (physicalEnd p 1) (endY m hm p 1 u, 0) 1
    rw [bandRectanglePoint_width, endCoordinates_axis_width,
      endClock_endY_last, lastWidthClock_cosine, endY_last]
    exact (capY_ratio _ (lastRadius_pos m hm) u).symm

/-- Exact dictionary for all four CLOSED end edges, including the cap cusp endpoints. -/
theorem bandRectangle_end (m : ℕ) (hm : 0 < m) (p ε : Fin 2) (u : Width) :
    (bandRectangleHomeomorph m hm (endpointClock ε, u) : EuclideanSpace ℝ (Fin 2)) =
      endCoordinates m hm (physicalEnd p ε) (endY m hm p ε u, 0) := by
  fin_cases ε
  · exact bandRectangle_first_end m hm p u
  · exact bandRectangle_last_end m hm p u

private instance bandLeftCompactSpace : CompactSpace ↥bandLeftPiece :=
  isCompact_iff_compactSpace.mp bandLeftPiece_closed.isCompact

private instance bandMiddleCompactSpace : CompactSpace ↥bandMiddlePiece :=
  isCompact_iff_compactSpace.mp bandMiddlePiece_closed.isCompact

private instance bandRightCompactSpace : CompactSpace ↥bandRightPiece :=
  isCompact_iff_compactSpace.mp bandRightPiece_closed.isCompact

private abbrev BandPieces := ↥bandLeftPiece ⊕ (↥bandMiddlePiece ⊕ ↥bandRightPiece)

private def bandPiecePresentation : C(BandPieces, BandHomotopyDomain) where
  toFun := Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
  continuous_toFun := continuous_subtype_val.sumElim
    (continuous_subtype_val.sumElim continuous_subtype_val)

private theorem bandPiecePresentation_surjective : Function.Surjective bandPiecePresentation := by
  intro q
  rcases bandPieces_cover q with hL | hM | hR
  · exact ⟨Sum.inl ⟨q, hL⟩, rfl⟩
  · exact ⟨Sum.inr (Sum.inl ⟨q, hM⟩), rfl⟩
  · exact ⟨Sum.inr (Sum.inr ⟨q, hR⟩), rfl⟩

section ClosedBandDescent
variable {S : Type*} [TopologicalSpace S]
variable (fL : C(↥bandLeftPiece, S)) (fM : C(↥bandMiddlePiece, S))
  (fR : C(↥bandRightPiece, S))
variable (hLM : ∀ (q : BandHomotopyDomain) (hL : q ∈ bandLeftPiece)
  (hM : q ∈ bandMiddlePiece), fL ⟨q, hL⟩ = fM ⟨q, hM⟩)
variable (hMR : ∀ (q : BandHomotopyDomain) (hM : q ∈ bandMiddlePiece)
  (hR : q ∈ bandRightPiece), fM ⟨q, hM⟩ = fR ⟨q, hR⟩)

private def bandClosedRaw : C(BandPieces, S) where
  toFun := Sum.elim fL (Sum.elim fM fR)
  continuous_toFun := fL.continuous.sumElim (fM.continuous.sumElim fR.continuous)

include hLM hMR in
private theorem bandClosedRaw_fiber (a b : BandPieces)
    (hab : bandPiecePresentation a = bandPiecePresentation b) :
    bandClosedRaw fL fM fR a = bandClosedRaw fL fM fR b := by
  rcases a with a | a | a <;> rcases b with b | b | b
  all_goals
    rcases a with ⟨qa, ha⟩
    rcases b with ⟨qb, hb⟩
    change qa = qb at hab
    subst qb
  · rfl
  · exact hLM qa ha hb
  · exact False.elim (Set.disjoint_left.mp bandLeftRight_disjoint ha hb)
  · exact (hLM qa hb ha).symm
  · rfl
  · exact hMR qa ha hb
  · exact False.elim (Set.disjoint_left.mp bandLeftRight_disjoint hb ha)
  · exact (hMR qa hb ha).symm
  · rfl

/-- Actual compact closed-piece gluing: the only compatibility inputs are pointwise seam equations. -/
private def bandClosedPieceDescent : C(BandHomotopyDomain, S) :=
  compactDescent bandPiecePresentation bandPiecePresentation_surjective
    (bandClosedRaw fL fM fR) (bandClosedRaw_fiber fL fM fR hLM hMR)

private theorem bandClosedPieceDescent_left (q : ↥bandLeftPiece) :
    bandClosedPieceDescent fL fM fR hLM hMR q.val = fL q :=
  compactDescent_comp bandPiecePresentation bandPiecePresentation_surjective
    (bandClosedRaw fL fM fR) (bandClosedRaw_fiber fL fM fR hLM hMR) (Sum.inl q)

private theorem bandClosedPieceDescent_middle (q : ↥bandMiddlePiece) :
    bandClosedPieceDescent fL fM fR hLM hMR q.val = fM q :=
  compactDescent_comp bandPiecePresentation bandPiecePresentation_surjective
    (bandClosedRaw fL fM fR) (bandClosedRaw_fiber fL fM fR hLM hMR) (Sum.inr (Sum.inl q))

private theorem bandClosedPieceDescent_right (q : ↥bandRightPiece) :
    bandClosedPieceDescent fL fM fR hLM hMR q.val = fR q :=
  compactDescent_comp bandPiecePresentation bandPiecePresentation_surjective
    (bandClosedRaw fL fM fR) (bandClosedRaw_fiber fL fM fR hLM hMR) (Sum.inr (Sum.inr q))

end ClosedBandDescent

private def bandBoundaryLeft (m : ℕ) (hm : 0 < m) {S : Type*} [TopologicalSpace S]
    (J : C(Family.DoubleTwistSeifertNegativeBowl.Bowl m hm, S))
    (A : C(Width, Family.DoubleTwistSeifertNegativeBowl.Bowl m hm)) :
    C(↥bandLeftPiece, S) :=
  J.comp ((bowlConeFill m hm A).comp bandLeftConeCoordinate)

private def bandBoundaryMiddle {S : Type*} [TopologicalSpace S] (B : C(Rect, S)) :
    C(↥bandMiddlePiece, S) :=
  B.comp bandMiddleRectangleCoordinate

private def bandBoundaryRight (m : ℕ) (hm : 0 < m) {S : Type*} [TopologicalSpace S]
    (J : C(Family.DoubleTwistSeifertNegativeBowl.Bowl m hm, S))
    (A : C(Width, Family.DoubleTwistSeifertNegativeBowl.Bowl m hm)) :
    C(↥bandRightPiece, S) :=
  J.comp ((bowlConeFill m hm A).comp bandRightConeCoordinate)

private theorem bandBoundaryLeftMiddle (m : ℕ) (hm : 0 < m) {S : Type*} [TopologicalSpace S]
    (J : C(Family.DoubleTwistSeifertNegativeBowl.Bowl m hm, S)) (B : C(Rect, S))
    (A : C(Width, Family.DoubleTwistSeifertNegativeBowl.Bowl m hm))
    (h0 : ∀ u : Width, B (0, u) = J (A u))
    (q : BandHomotopyDomain) (hL : q ∈ bandLeftPiece) (hM : q ∈ bandMiddlePiece) :
    bandBoundaryLeft m hm J A ⟨q, hL⟩ = bandBoundaryMiddle B ⟨q, hM⟩ := by
  let u := widthConeScaledWidth q.1 q.2.2
  have hs := bandLeftMiddle_seam q hL hM
  have hc : bandLeftConeCoordinate ⟨q, hL⟩ = widthConePresentation (0, u) := by
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext hs.1
    · apply Subtype.ext
      change (u : ℝ) = (1 - (0 : ℝ)) * (u : ℝ)
      ring
  have hr : bandMiddleRectangleCoordinate ⟨q, hM⟩ = (0, u) :=
    Prod.ext (Subtype.ext hs.2) rfl
  change J (bowlConeFill m hm A (bandLeftConeCoordinate ⟨q, hL⟩)) =
    B (bandMiddleRectangleCoordinate ⟨q, hM⟩)
  rw [hc, hr, bowlConeFill_present, (bowlContraction m hm).apply_zero]
  exact (h0 u).symm

private theorem bandBoundaryMiddleRight (m : ℕ) (hm : 0 < m) {S : Type*} [TopologicalSpace S]
    (J : C(Family.DoubleTwistSeifertNegativeBowl.Bowl m hm, S)) (B : C(Rect, S))
    (A : C(Width, Family.DoubleTwistSeifertNegativeBowl.Bowl m hm))
    (h1 : ∀ u : Width, B (1, u) = J (A u))
    (q : BandHomotopyDomain) (hM : q ∈ bandMiddlePiece) (hR : q ∈ bandRightPiece) :
    bandBoundaryMiddle B ⟨q, hM⟩ = bandBoundaryRight m hm J A ⟨q, hR⟩ := by
  let u := widthConeScaledWidth q.1 q.2.2
  have hs := bandMiddleRight_seam q hM hR
  have hc : bandRightConeCoordinate ⟨q, hR⟩ = widthConePresentation (0, u) := by
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext hs.2
    · apply Subtype.ext
      change (u : ℝ) = (1 - (0 : ℝ)) * (u : ℝ)
      ring
  have hr : bandMiddleRectangleCoordinate ⟨q, hM⟩ = (1, u) :=
    Prod.ext (Subtype.ext hs.1) rfl
  change B (bandMiddleRectangleCoordinate ⟨q, hM⟩) =
    J (bowlConeFill m hm A (bandRightConeCoordinate ⟨q, hR⟩))
  rw [hc, hr, bowlConeFill_present, (bowlContraction m hm).apply_zero]
  exact h1 u

/-- The three literal formulae form a continuous map; actual Bowl contraction supplies both fills. -/
private def bandBoundaryHomotopy (m : ℕ) (hm : 0 < m) {S : Type*} [TopologicalSpace S]
    (J : C(Family.DoubleTwistSeifertNegativeBowl.Bowl m hm, S)) (B : C(Rect, S))
    (A0 A1 : C(Width, Family.DoubleTwistSeifertNegativeBowl.Bowl m hm))
    (h0 : ∀ u : Width, B (0, u) = J (A0 u))
    (h1 : ∀ u : Width, B (1, u) = J (A1 u)) : C(BandHomotopyDomain, S) :=
  bandClosedPieceDescent (bandBoundaryLeft m hm J A0) (bandBoundaryMiddle B)
    (bandBoundaryRight m hm J A1) (bandBoundaryLeftMiddle m hm J B A0 h0)
    (bandBoundaryMiddleRight m hm J B A1 h1)

section BandBoundaryEvaluations
variable (m : ℕ) (hm : 0 < m) {S : Type*} [TopologicalSpace S]
variable (J : C(Family.DoubleTwistSeifertNegativeBowl.Bowl m hm, S)) (B : C(Rect, S))
variable (A0 A1 : C(Width, Family.DoubleTwistSeifertNegativeBowl.Bowl m hm))
variable (h0 : ∀ u : Width, B (0, u) = J (A0 u))
variable (h1 : ∀ u : Width, B (1, u) = J (A1 u))

private theorem bandBoundaryHomotopy_left (q : ↥bandLeftPiece) :
    bandBoundaryHomotopy m hm J B A0 A1 h0 h1 q.val =
      J (bowlConeFill m hm A0 (bandLeftConeCoordinate q)) :=
  bandClosedPieceDescent_left (bandBoundaryLeft m hm J A0) (bandBoundaryMiddle B)
    (bandBoundaryRight m hm J A1) (bandBoundaryLeftMiddle m hm J B A0 h0)
    (bandBoundaryMiddleRight m hm J B A1 h1) q

private theorem bandBoundaryHomotopy_middle (q : ↥bandMiddlePiece) :
    bandBoundaryHomotopy m hm J B A0 A1 h0 h1 q.val =
      B (bandMiddleRectangleCoordinate q) :=
  bandClosedPieceDescent_middle (bandBoundaryLeft m hm J A0) (bandBoundaryMiddle B)
    (bandBoundaryRight m hm J A1) (bandBoundaryLeftMiddle m hm J B A0 h0)
    (bandBoundaryMiddleRight m hm J B A1 h1) q

private theorem bandBoundaryHomotopy_right (q : ↥bandRightPiece) :
    bandBoundaryHomotopy m hm J B A0 A1 h0 h1 q.val =
      J (bowlConeFill m hm A1 (bandRightConeCoordinate q)) :=
  bandClosedPieceDescent_right (bandBoundaryLeft m hm J A0) (bandBoundaryMiddle B)
    (bandBoundaryRight m hm J A1) (bandBoundaryLeftMiddle m hm J B A0 h0)
    (bandBoundaryMiddleRight m hm J B A1 h1) q

private theorem bandBoundaryHomotopy_zero (z : Rect) :
    bandBoundaryHomotopy m hm J B A0 A1 h0 h1 (0, z) = B z := by
  have hM : (0, z) ∈ bandMiddlePiece := by
    change (0 : ℝ) ≤ 3 * (z.1 : ℝ) ∧ (0 : ℝ) ≤ 3 * (1 - (z.1 : ℝ))
    constructor <;> nlinarith [z.1.property.1, z.1.property.2]
  rw [bandBoundaryHomotopy_middle m hm J B A0 A1 h0 h1 ⟨(0, z), hM⟩]
  have hc : bandMiddleRectangleCoordinate ⟨(0, z), hM⟩ = z := by
    apply Prod.ext
    · apply Subtype.ext
      change ((z.1 : ℝ) - (0 : ℝ) / 3) / (1 - 2 * (0 : ℝ) / 3) = (z.1 : ℝ)
      ring
    · apply Subtype.ext
      change (1 - (0 : ℝ)) * (z.2 : ℝ) = (z.2 : ℝ)
      ring
  rw [hc]

private theorem bandBoundaryHomotopy_first_end (t : unitInterval) (u : Width) :
    bandBoundaryHomotopy m hm J B A0 A1 h0 h1 (t, (0, u)) =
      J (bowlContraction m hm (t, A0 u)) := by
  have hL : (t, (0, u)) ∈ bandLeftPiece := by
    change 3 * (0 : ℝ) ≤ (t : ℝ)
    simpa only [mul_zero] using t.property.1
  rw [bandBoundaryHomotopy_left m hm J B A0 A1 h0 h1 ⟨(t, (0, u)), hL⟩]
  have hc : bandLeftConeCoordinate ⟨(t, (0, u)), hL⟩ = widthConePresentation (t, u) := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      change (t : ℝ) - 3 * (0 : ℝ) = (t : ℝ)
      ring
    · rfl
  rw [hc, bowlConeFill_present]

private theorem bandBoundaryHomotopy_last_end (t : unitInterval) (u : Width) :
    bandBoundaryHomotopy m hm J B A0 A1 h0 h1 (t, (1, u)) =
      J (bowlContraction m hm (t, A1 u)) := by
  have hR : (t, (1, u)) ∈ bandRightPiece := by
    change 3 * (1 - (1 : ℝ)) ≤ (t : ℝ)
    simpa only [sub_self, mul_zero] using t.property.1
  rw [bandBoundaryHomotopy_right m hm J B A0 A1 h0 h1 ⟨(t, (1, u)), hR⟩]
  have hc : bandRightConeCoordinate ⟨(t, (1, u)), hR⟩ = widthConePresentation (t, u) := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      change (t : ℝ) - 3 * (1 - (1 : ℝ)) = (t : ℝ)
      ring
    · rfl
  rw [hc, bowlConeFill_present]

private theorem bandBoundaryHomotopy_one_width_independent
    (s : unitInterval) (u v : Width) :
    bandBoundaryHomotopy m hm J B A0 A1 h0 h1 (1, (s, u)) =
      bandBoundaryHomotopy m hm J B A0 A1 h0 h1 (1, (s, v)) := by
  rcases bandPieces_cover (1, (s, u)) with hL | hM | hR
  · have hL' : (1, (s, v)) ∈ bandLeftPiece := hL
    rw [bandBoundaryHomotopy_left m hm J B A0 A1 h0 h1 ⟨(1, (s, u)), hL⟩,
      bandBoundaryHomotopy_left m hm J B A0 A1 h0 h1 ⟨(1, (s, v)), hL'⟩]
    apply congrArg J
    apply congrArg (bowlConeFill m hm A0)
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (1 - (1 : ℝ)) * (u : ℝ) = (1 - (1 : ℝ)) * (v : ℝ)
      ring
  · have hM' : (1, (s, v)) ∈ bandMiddlePiece := hM
    rw [bandBoundaryHomotopy_middle m hm J B A0 A1 h0 h1 ⟨(1, (s, u)), hM⟩,
      bandBoundaryHomotopy_middle m hm J B A0 A1 h0 h1 ⟨(1, (s, v)), hM'⟩]
    apply congrArg B
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (1 - (1 : ℝ)) * (u : ℝ) = (1 - (1 : ℝ)) * (v : ℝ)
      ring
  · have hR' : (1, (s, v)) ∈ bandRightPiece := hR
    rw [bandBoundaryHomotopy_right m hm J B A0 A1 h0 h1 ⟨(1, (s, u)), hR⟩,
      bandBoundaryHomotopy_right m hm J B A0 A1 h0 h1 ⟨(1, (s, v)), hR'⟩]
    apply congrArg J
    apply congrArg (bowlConeFill m hm A1)
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (1 - (1 : ℝ)) * (u : ℝ) = (1 - (1 : ℝ)) * (v : ℝ)
      ring

end BandBoundaryEvaluations

private def intervalClamp : C(ℝ, unitInterval) where
  toFun x := ⟨max 0 (min 1 x), ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
  continuous_toFun := (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

def graphKappa : C(unitInterval, unitInterval) :=
  intervalClamp.comp ⟨fun s => 3 * (s : ℝ) - 1,
    (continuous_const.mul continuous_subtype_val).sub continuous_const⟩

theorem graphKappa_left (s : unitInterval) (hs : 3 * (s : ℝ) ≤ 1) :
    graphKappa s = 0 := by
  apply Subtype.ext
  change max (0 : ℝ) (min 1 (3 * (s : ℝ) - 1)) = 0
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

theorem graphKappa_middle (s : unitInterval)
    (hL : 1 ≤ 3 * (s : ℝ)) (hR : 1 ≤ 3 * (1 - (s : ℝ))) :
    (graphKappa s : ℝ) = 3 * (s : ℝ) - 1 := by
  change max (0 : ℝ) (min 1 (3 * (s : ℝ) - 1)) = 3 * (s : ℝ) - 1
  rw [min_eq_right (by linarith)]
  exact max_eq_right (by linarith)

theorem graphKappa_right (s : unitInterval) (hs : 3 * (1 - (s : ℝ)) ≤ 1) :
    graphKappa s = 1 := by
  apply Subtype.ext
  change max (0 : ℝ) (min 1 (3 * (s : ℝ) - 1)) = 1
  rw [min_eq_left (by linarith)]
  norm_num

@[simp] theorem graphKappa_zero : graphKappa 0 = 0 := graphKappa_left 0 (by norm_num)
@[simp] theorem graphKappa_one : graphKappa 1 = 1 := graphKappa_right 1 (by norm_num)

/-- The literal clock of the tree generator: constant/edge/constant with breakpoints 1/2 and 3/4. -/
def graphGeneratorClock : C(unitInterval, unitInterval) :=
  intervalClamp.comp ⟨fun s => 4 * (s : ℝ) - 2,
    (continuous_const.mul continuous_subtype_val).sub continuous_const⟩

@[simp] theorem graphGeneratorClock_zero : graphGeneratorClock 0 = 0 := by
  apply Subtype.ext
  norm_num [graphGeneratorClock, intervalClamp]

@[simp] theorem graphGeneratorClock_one : graphGeneratorClock 1 = 1 := by
  apply Subtype.ext
  norm_num [graphGeneratorClock, intervalClamp]

/-- The clock for core segment plus the two Bowl connector segments, with physical orientation. -/
def physicalCoreClock : C(unitInterval, unitInterval) where
  toFun s := ⟨(2 * (s : ℝ) + max 0 (2 * (s : ℝ) - 1)) / 3, by
    constructor
    · apply div_nonneg _ (by norm_num)
      exact add_nonneg (mul_nonneg (by norm_num) s.property.1) (le_max_left _ _)
    · have hx : max (0 : ℝ) (2 * (s : ℝ) - 1) ≤ 1 :=
        max_le (by norm_num) (by linarith [s.property.2])
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr
      linarith [s.property.2]⟩
  continuous_toFun := by
    have h : Continuous (fun s : unitInterval =>
        (2 * (s : ℝ) + max 0 (2 * (s : ℝ) - 1)) / 3) :=
      ((continuous_const.mul continuous_subtype_val).add
        (continuous_const.max ((continuous_const.mul continuous_subtype_val).sub continuous_const))).div_const 3
    exact h.subtype_mk _

@[simp] theorem physicalCoreClock_zero : physicalCoreClock 0 = 0 := by
  apply Subtype.ext
  norm_num [physicalCoreClock]

@[simp] theorem physicalCoreClock_one : physicalCoreClock 1 = 1 := by
  apply Subtype.ext
  norm_num [physicalCoreClock]

private def interpolateClocks (a b : C(unitInterval, unitInterval)) :
    ContinuousMap.Homotopy a b where
  toFun q := ⟨(1 - (q.1 : ℝ)) * (a q.2 : ℝ) + (q.1 : ℝ) * (b q.2 : ℝ), by
    have ht : 0 ≤ 1 - (q.1 : ℝ) := sub_nonneg.mpr q.1.property.2
    constructor
    · exact add_nonneg (mul_nonneg ht (a q.2).property.1)
        (mul_nonneg q.1.property.1 (b q.2).property.1)
    · calc
        (1 - (q.1 : ℝ)) * (a q.2 : ℝ) + (q.1 : ℝ) * (b q.2 : ℝ) ≤
          (1 - (q.1 : ℝ)) * 1 + (q.1 : ℝ) * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (a q.2).property.2 ht)
              (mul_le_mul_of_nonneg_left (b q.2).property.2 q.1.property.1)
        _ = 1 := by ring⟩
  continuous_toFun := by
    have ht : Continuous (fun q : unitInterval × unitInterval => (q.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have ha : Continuous (fun q : unitInterval × unitInterval => (a q.2 : ℝ)) :=
      continuous_subtype_val.comp (a.continuous.comp continuous_snd)
    have hb : Continuous (fun q : unitInterval × unitInterval => (b q.2 : ℝ)) :=
      continuous_subtype_val.comp (b.continuous.comp continuous_snd)
    exact (((continuous_const.sub ht).mul ha).add (ht.mul hb)).subtype_mk _
  map_zero_left s := by
    apply Subtype.ext
    change (1 - (0 : ℝ)) * (a s : ℝ) + (0 : ℝ) * (b s : ℝ) = (a s : ℝ)
    ring
  map_one_left s := by
    apply Subtype.ext
    change (1 - (1 : ℝ)) * (a s : ℝ) + (1 : ℝ) * (b s : ℝ) = (b s : ℝ)
    ring

def graphClockHomotopy : ContinuousMap.Homotopy graphKappa (ContinuousMap.id unitInterval) :=
  interpolateClocks graphKappa (ContinuousMap.id unitInterval)

def physicalClockHomotopy : ContinuousMap.Homotopy graphGeneratorClock physicalCoreClock :=
  interpolateClocks graphGeneratorClock physicalCoreClock

theorem graphClockHomotopy_zero (t : unitInterval) : graphClockHomotopy (t, 0) = 0 := by
  apply Subtype.ext
  change (1 - (t : ℝ)) * (graphKappa 0 : ℝ) + (t : ℝ) * (0 : ℝ) = 0
  rw [graphKappa_zero]
  change (1 - (t : ℝ)) * (0 : ℝ) + (t : ℝ) * (0 : ℝ) = 0
  ring

theorem graphClockHomotopy_one (t : unitInterval) : graphClockHomotopy (t, 1) = 1 := by
  apply Subtype.ext
  change (1 - (t : ℝ)) * (graphKappa 1 : ℝ) + (t : ℝ) * (1 : ℝ) = 1
  rw [graphKappa_one]
  change (1 - (t : ℝ)) * (1 : ℝ) + (t : ℝ) * (1 : ℝ) = 1
  ring

theorem physicalClockHomotopy_zero (t : unitInterval) : physicalClockHomotopy (t, 0) = 0 := by
  apply Subtype.ext
  change (1 - (t : ℝ)) * (graphGeneratorClock 0 : ℝ) + (t : ℝ) * (physicalCoreClock 0 : ℝ) = 0
  rw [graphGeneratorClock_zero, physicalCoreClock_zero]
  change (1 - (t : ℝ)) * (0 : ℝ) + (t : ℝ) * (0 : ℝ) = 0
  ring

theorem physicalClockHomotopy_one (t : unitInterval) : physicalClockHomotopy (t, 1) = 1 := by
  apply Subtype.ext
  change (1 - (t : ℝ)) * (graphGeneratorClock 1 : ℝ) + (t : ℝ) * (physicalCoreClock 1 : ℝ) = 1
  rw [graphGeneratorClock_one, physicalCoreClock_one]
  change (1 - (t : ℝ)) * (1 : ℝ) + (t : ℝ) * (1 : ℝ) = 1
  ring

open KnotHolonomy.Topology.FiniteMultigraphRealization
  (Raw Normal quotientContinuousMap quotientMap quotientMap_surjective
    edgeMap edgeMap_zero edgeMap_one jointDescent jointDescent_mk)

private def graphClockRaw : C(unitInterval × Raw Vertex Edge, Graph) where
  toFun q := Sum.elim (fun _ : Vertex => graphBase)
    (fun ps : Edge × unitInterval => edgeMap source target ps.1 (graphClockHomotopy (q.1, ps.2))) q.2
  continuous_toFun := by
    have hL : Continuous (fun _ : unitInterval × Vertex => graphBase) := continuous_const
    have hp : Continuous (fun q : unitInterval × (Edge × unitInterval) =>
        (q.2.1, graphClockHomotopy (q.1, q.2.2))) :=
      (continuous_fst.comp continuous_snd).prodMk
        (graphClockHomotopy.continuous.comp
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
    have hR : Continuous (fun q : unitInterval × (Edge × unitInterval) =>
        edgeMap source target q.2.1 (graphClockHomotopy (q.1, q.2.2))) :=
      (quotientContinuousMap source target).continuous.comp (continuous_inr.comp hp)
    have hwhole := (hL.sumElim hR).comp
      (Homeomorph.prodSumDistrib (X := unitInterval) (Y := Vertex)
        (Z := Edge × unitInterval)).continuous
    convert hwhole using 1
    funext q
    rcases q with ⟨t, v | ps⟩ <;> rfl

private def graphClockNormal (t : unitInterval) : Normal Vertex Edge → Graph
  | Sum.inl _ => graphBase
  | Sum.inr (p, s) =>
      edgeMap source target p
        (graphClockHomotopy (t, ⟨s.val, ⟨s.property.1.le, s.property.2.le⟩⟩))

private theorem graphClockRaw_normalized (t : unitInterval) (a : Raw Vertex Edge) :
    graphClockRaw (t, a) = graphClockNormal t (KnotHolonomy.Topology.FiniteMultigraphRealization.normalize source target a) := by
  rcases a with v | ⟨p, s⟩
  · rfl
  · by_cases h0 : (s : ℝ) = 0
    · have hs : s = 0 := Subtype.ext h0
      subst s
      simp [graphClockRaw, KnotHolonomy.Topology.FiniteMultigraphRealization.normalize, graphClockNormal, graphClockHomotopy_zero,
        edgeMap_zero, graphBase, source]
    · by_cases h1 : (s : ℝ) = 1
      · have hs : s = 1 := Subtype.ext h1
        subst s
        simp [graphClockRaw, KnotHolonomy.Topology.FiniteMultigraphRealization.normalize, graphClockNormal, graphClockHomotopy_one,
          edgeMap_one, graphBase, target]
      · simp only [graphClockRaw, KnotHolonomy.Topology.FiniteMultigraphRealization.normalize, dite_eq_right h0, dite_eq_right h1, graphClockNormal]
        rfl

private theorem graphClockRaw_fiber (t : unitInterval) (a b : Raw Vertex Edge)
    (h : KnotHolonomy.Topology.FiniteMultigraphRealization.normalize source target a = KnotHolonomy.Topology.FiniteMultigraphRealization.normalize source target b) :
    graphClockRaw (t, a) = graphClockRaw (t, b) := by
  rw [graphClockRaw_normalized, graphClockRaw_normalized, h]

def graphClockJoint : C(unitInterval × Graph, Graph) :=
  jointDescent source target graphClockRaw graphClockRaw_fiber

theorem graphClockJoint_vertex (t : unitInterval) :
    graphClockJoint (t, graphBase) = graphBase :=
  jointDescent_mk source target graphClockRaw graphClockRaw_fiber t (Sum.inl PUnit.unit)

theorem graphClockJoint_edge (t s : unitInterval) (p : Fin 2) :
    graphClockJoint (t, edgeMap source target p s) =
      edgeMap source target p (graphClockHomotopy (t, s)) :=
  jointDescent_mk source target graphClockRaw graphClockRaw_fiber t (Sum.inr (p, s))

def graphKappaMap : C(Graph, Graph) where
  toFun x := graphClockJoint (0, x)
  continuous_toFun := graphClockJoint.continuous.comp (continuous_const.prodMk continuous_id)

/-- Actual homotopy on the SAME graph quotient, generated by the endpoint-compatible interval clock. -/
def graphKappaHomotopy : ContinuousMap.Homotopy graphKappaMap (ContinuousMap.id Graph) where
  toContinuousMap := graphClockJoint
  map_zero_left _ := rfl
  map_one_left x := by
    rcases quotientMap_surjective source target x with ⟨a, rfl⟩
    rcases a with v | ⟨p, s⟩
    · cases v
      exact graphClockJoint_vertex 1
    · change graphClockJoint (1, edgeMap source target p s) = edgeMap source target p s
      simpa only [ContinuousMap.Homotopy.apply_one, ContinuousMap.id_apply] using
        graphClockJoint_edge 1 s p

private theorem graphGeneratorClock_left (s : unitInterval) (h : (s : ℝ) ≤ 1 / 2) :
    graphGeneratorClock s = 0 := by
  apply Subtype.ext
  change max 0 (min 1 (4 * (s : ℝ) - 2)) = 0
  rw [max_eq_left]
  exact (min_le_right _ _).trans (by linarith)

private theorem graphGeneratorClock_middle (s : unitInterval)
    (h0 : 1 / 2 ≤ (s : ℝ)) (h1 : (s : ℝ) ≤ 3 / 4) :
    (graphGeneratorClock s : ℝ) = 4 * (s : ℝ) - 2 := by
  change max 0 (min 1 (4 * (s : ℝ) - 2)) = 4 * (s : ℝ) - 2
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

private theorem graphGeneratorClock_right (s : unitInterval) (h : 3 / 4 ≤ (s : ℝ)) :
    graphGeneratorClock s = 1 := by
  apply Subtype.ext
  change max 0 (min 1 (4 * (s : ℝ) - 2)) = 1
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

private theorem constantSandwich_clock {S : Type*} [TopologicalSpace S]
    {b : S} (γ : Path b b) (s : unitInterval) :
    ((Path.refl b).trans (γ.trans (Path.refl b).symm)) s =
      γ (graphGeneratorClock s) := by
  by_cases h0 : (s : ℝ) ≤ 1 / 2
  · rw [Path.trans_apply, dite_eq_left h0, graphGeneratorClock_left s h0]
    exact γ.source.symm
  · rw [Path.trans_apply, dite_eq_right h0]
    by_cases h1 : (s : ℝ) ≤ 3 / 4
    · have hi : (2 * (s : ℝ) - 1 : ℝ) ≤ 1 / 2 := by linarith
      rw [Path.trans_apply, dite_eq_left hi]
      apply congrArg γ
      apply Subtype.ext
      change 2 * (2 * (s : ℝ) - 1) = (graphGeneratorClock s : ℝ)
      rw [graphGeneratorClock_middle s (by linarith) h1]
      ring
    · have hi : ¬ (2 * (s : ℝ) - 1 : ℝ) ≤ 1 / 2 := by linarith
      rw [Path.trans_apply, dite_eq_right hi, graphGeneratorClock_right s (by linarith)]
      exact γ.target.symm

/-- Exact point formula for the actual spanning-tree generator, retaining physical edge p. -/
theorem graphGeneratorLoop_clock (p : Fin 2) (s : unitInterval) :
    graphGeneratorLoop p s = edgeMap source target p (graphGeneratorClock s) := by
  simp only [graphGeneratorLoop,
    KnotHolonomy.Topology.FiniteMultigraphTreeCover.generatorLoop,
    physicalNonTreeEquiv_symm_val, source, target,
    KnotHolonomy.Topology.FiniteMultigraphTreeCover.treePath_root]
  exact constantSandwich_clock
    (KnotHolonomy.Topology.FiniteMultigraphRealization.edgePath source target p) s


/-- Generated endpoint-fixed path homotopy between the tree-generator and physical-core clocks. -/
private def clockPathHomotopy {S : Type*} [TopologicalSpace S] {a b : S} (γ : Path a b) :
    Path.Homotopy
      (γ.reparam graphGeneratorClock graphGeneratorClock.continuous
        graphGeneratorClock_zero graphGeneratorClock_one)
      (γ.reparam physicalCoreClock physicalCoreClock.continuous
        physicalCoreClock_zero physicalCoreClock_one) where
  toFun q := γ (physicalClockHomotopy q)
  continuous_toFun := γ.continuous.comp physicalClockHomotopy.continuous
  map_zero_left s := by
    change γ (physicalClockHomotopy (0, s)) = γ (graphGeneratorClock s)
    rw [ContinuousMap.Homotopy.apply_zero]
  map_one_left s := by
    change γ (physicalClockHomotopy (1, s)) = γ (physicalCoreClock s)
    rw [ContinuousMap.Homotopy.apply_one]
  prop' t s hs := by
    rcases (show s = 0 ∨ s = 1 by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hs) with rfl | rfl
    · change γ (physicalClockHomotopy (t, 0)) = γ (graphGeneratorClock 0)
      rw [physicalClockHomotopy_zero, graphGeneratorClock_zero]
    · change γ (physicalClockHomotopy (t, 1)) = γ (graphGeneratorClock 1)
      rw [physicalClockHomotopy_one, graphGeneratorClock_one]


/-- Fixed transverse centre used by the physical connector/core loop dictionary. -/
def zeroWidth : Width := ⟨0, by constructor <;> norm_num⟩

private def firstThirdClock : C(unitInterval, unitInterval) where
  toFun s := ⟨(s : ℝ) / 3, by
    constructor <;> linarith [s.property.1, s.property.2]⟩
  continuous_toFun := by
    have h : Continuous (fun s : unitInterval => (s : ℝ) / 3) :=
      continuous_subtype_val.div_const 3
    exact h.subtype_mk (fun s => by
      constructor <;> linarith [s.property.1, s.property.2])

private def middleThirdClock : C(unitInterval, unitInterval) where
  toFun s := ⟨((s : ℝ) + 1) / 3, by
    constructor <;> linarith [s.property.1, s.property.2]⟩
  continuous_toFun := by
    have h : Continuous (fun s : unitInterval => ((s : ℝ) + 1) / 3) :=
      (continuous_subtype_val.add continuous_const).div_const 3
    exact h.subtype_mk (fun s => by
      constructor <;> linarith [s.property.1, s.property.2])

private def lastThirdClock : C(unitInterval, unitInterval) where
  toFun s := ⟨((s : ℝ) + 2) / 3, by
    constructor <;> linarith [s.property.1, s.property.2]⟩
  continuous_toFun := by
    have h : Continuous (fun s : unitInterval => ((s : ℝ) + 2) / 3) :=
      (continuous_subtype_val.add continuous_const).div_const 3
    exact h.subtype_mk (fun s => by
      constructor <;> linarith [s.property.1, s.property.2])

section GeneratedThirdEvaluations
variable (m : ℕ) (hm : 0 < m) {S : Type*} [TopologicalSpace S]
  (J : C(Family.DoubleTwistSeifertNegativeBowl.Bowl m hm, S)) (B : C(Rect, S))
  (A0 A1 : C(Width, Family.DoubleTwistSeifertNegativeBowl.Bowl m hm))
  (h0 : ∀ u : Width, B (0, u) = J (A0 u))
  (h1 : ∀ u : Width, B (1, u) = J (A1 u))

private theorem bandBoundaryHomotopy_firstThird (s : unitInterval) :
    bandBoundaryHomotopy m hm J B A0 A1 h0 h1 (1, (firstThirdClock s, zeroWidth)) =
      J (bowlContraction m hm (unitInterval.symm s, A0 zeroWidth)) := by
  have hL : (1, (firstThirdClock s, zeroWidth)) ∈ bandLeftPiece := by
    change 3 * ((s : ℝ) / 3) ≤ (1 : ℝ)
    linarith [s.property.2]
  rw [bandBoundaryHomotopy_left m hm J B A0 A1 h0 h1
    ⟨(1, (firstThirdClock s, zeroWidth)), hL⟩]
  have hc : bandLeftConeCoordinate ⟨(1, (firstThirdClock s, zeroWidth)), hL⟩ =
      widthConePresentation (unitInterval.symm s, zeroWidth) := by
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext
    · change (1 : ℝ) - 3 * ((s : ℝ) / 3) = 1 - (s : ℝ)
      ring
    · change (1 - (1 : ℝ)) * (0 : ℝ) = (1 - (1 - (s : ℝ))) * (0 : ℝ)
      ring
  rw [hc, bowlConeFill_present]

private theorem bandBoundaryHomotopy_middleThird (s : unitInterval) :
    bandBoundaryHomotopy m hm J B A0 A1 h0 h1 (1, (middleThirdClock s, zeroWidth)) =
      B (s, zeroWidth) := by
  have hM : (1, (middleThirdClock s, zeroWidth)) ∈ bandMiddlePiece := by
    change (1 : ℝ) ≤ 3 * (((s : ℝ) + 1) / 3) ∧
      (1 : ℝ) ≤ 3 * (1 - (((s : ℝ) + 1) / 3))
    constructor <;> linarith [s.property.1, s.property.2]
  rw [bandBoundaryHomotopy_middle m hm J B A0 A1 h0 h1
    ⟨(1, (middleThirdClock s, zeroWidth)), hM⟩]
  have hc : bandMiddleRectangleCoordinate ⟨(1, (middleThirdClock s, zeroWidth)), hM⟩ =
      (s, zeroWidth) := by
    apply Prod.ext <;> apply Subtype.ext
    · change ((((s : ℝ) + 1) / 3) - (1 : ℝ) / 3) /
        (1 - 2 * (1 : ℝ) / 3) = (s : ℝ)
      ring
    · change (1 - (1 : ℝ)) * (0 : ℝ) = 0
      ring
  rw [hc]

private theorem bandBoundaryHomotopy_lastThird (s : unitInterval) :
    bandBoundaryHomotopy m hm J B A0 A1 h0 h1 (1, (lastThirdClock s, zeroWidth)) =
      J (bowlContraction m hm (s, A1 zeroWidth)) := by
  have hR : (1, (lastThirdClock s, zeroWidth)) ∈ bandRightPiece := by
    change 3 * (1 - (((s : ℝ) + 2) / 3)) ≤ (1 : ℝ)
    linarith [s.property.1]
  rw [bandBoundaryHomotopy_right m hm J B A0 A1 h0 h1
    ⟨(1, (lastThirdClock s, zeroWidth)), hR⟩]
  have hc : bandRightConeCoordinate ⟨(1, (lastThirdClock s, zeroWidth)), hR⟩ =
      widthConePresentation (s, zeroWidth) := by
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext
    · change (1 : ℝ) - 3 * (1 - (((s : ℝ) + 2) / 3)) = (s : ℝ)
      ring
    · change (1 - (1 : ℝ)) * (0 : ℝ) = (1 - (s : ℝ)) * (0 : ℝ)
      ring
  rw [hc, bowlConeFill_present]

end GeneratedThirdEvaluations


section GeneratedPhysicalPaths
variable (m : ℕ) (hm : 0 < m) {S : Type*} [TopologicalSpace S]
  (J : C(Family.DoubleTwistSeifertNegativeBowl.Bowl m hm, S)) (B : C(Rect, S))
  (A0 A1 : C(Width, Family.DoubleTwistSeifertNegativeBowl.Bowl m hm))
  (h0 : ∀ u : Width, B (0, u) = J (A0 u))
  (h1 : ∀ u : Width, B (1, u) = J (A1 u))

private def generatedSpinePath : Path (J (bowlBase m hm)) (J (bowlBase m hm)) where
  toFun s := bandBoundaryHomotopy m hm J B A0 A1 h0 h1 (1, (s, zeroWidth))
  continuous_toFun := (bandBoundaryHomotopy m hm J B A0 A1 h0 h1).continuous.comp
    (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  source' := by
    rw [bandBoundaryHomotopy_first_end]
    simpa only [ContinuousMap.const_apply] using
      congrArg J ((bowlContraction m hm).apply_one (A0 zeroWidth))
  target' := by
    rw [bandBoundaryHomotopy_last_end]
    simpa only [ContinuousMap.const_apply] using
      congrArg J ((bowlContraction m hm).apply_one (A1 zeroWidth))

private def generatedStartConnector : Path (J (bowlBase m hm)) (J (A0 zeroWidth)) where
  toFun s := J (bowlContraction m hm (unitInterval.symm s, A0 zeroWidth))
  continuous_toFun := J.continuous.comp ((bowlContraction m hm).continuous.comp
    (unitInterval.symmHomeomorph.continuous.prodMk continuous_const))
  source' := by
    simpa only [unitInterval.symm_zero, ContinuousMap.const_apply] using
      congrArg J ((bowlContraction m hm).apply_one (A0 zeroWidth))
  target' := by
    simpa only [unitInterval.symm_one, ContinuousMap.id_apply] using
      congrArg J ((bowlContraction m hm).apply_zero (A0 zeroWidth))

private def generatedCorePath : Path (J (A0 zeroWidth)) (J (A1 zeroWidth)) where
  toFun s := B (s, zeroWidth)
  continuous_toFun := B.continuous.comp (continuous_id.prodMk continuous_const)
  source' := h0 zeroWidth
  target' := h1 zeroWidth

private def generatedEndConnector : Path (J (A1 zeroWidth)) (J (bowlBase m hm)) where
  toFun s := J (bowlContraction m hm (s, A1 zeroWidth))
  continuous_toFun := J.continuous.comp ((bowlContraction m hm).continuous.comp
    (continuous_id.prodMk continuous_const))
  source' := by
    simpa only [ContinuousMap.id_apply] using
      congrArg J ((bowlContraction m hm).apply_zero (A1 zeroWidth))
  target' := by
    simpa only [ContinuousMap.const_apply] using
      congrArg J ((bowlContraction m hm).apply_one (A1 zeroWidth))

private def generatedPhysicalCoreLoop : Path (J (bowlBase m hm)) (J (bowlBase m hm)) :=
  (generatedStartConnector m hm J A0).trans
    ((generatedCorePath m hm J B A0 A1 h0 h1).trans (generatedEndConnector m hm J A1))

/-- Actual concatenation clock dictionary, generated from the three band-map evaluations. -/
private theorem generatedPhysicalCoreLoop_clock (s : unitInterval) :
    generatedPhysicalCoreLoop m hm J B A0 A1 h0 h1 s =
      generatedSpinePath m hm J B A0 A1 h0 h1 (physicalCoreClock s) := by
  change ((generatedStartConnector m hm J A0).trans
    ((generatedCorePath m hm J B A0 A1 h0 h1).trans (generatedEndConnector m hm J A1))) s = _
  by_cases hs : (s : ℝ) ≤ 1 / 2
  · rw [Path.trans_apply, dite_eq_left hs]
    let r : unitInterval := ⟨2 * (s : ℝ), by
      constructor <;> linarith [s.property.1]⟩
    have hf : physicalCoreClock s = firstThirdClock r := by
      apply Subtype.ext
      change (2 * (s : ℝ) + max 0 (2 * (s : ℝ) - 1)) / 3 = (2 * (s : ℝ)) / 3
      rw [max_eq_left (by linarith)]
      ring
    change J (bowlContraction m hm (unitInterval.symm r, A0 zeroWidth)) =
      bandBoundaryHomotopy m hm J B A0 A1 h0 h1 (1, (physicalCoreClock s, zeroWidth))
    rw [hf]
    exact (bandBoundaryHomotopy_firstThird m hm J B A0 A1 h0 h1 r).symm
  · rw [Path.trans_apply, dite_eq_right hs]
    by_cases hs' : (s : ℝ) ≤ 3 / 4
    · have hi : (2 * (s : ℝ) - 1 : ℝ) ≤ 1 / 2 := by linarith
      rw [Path.trans_apply, dite_eq_left hi]
      let r : unitInterval := ⟨4 * (s : ℝ) - 2, by
        constructor <;> linarith⟩
      have hf : physicalCoreClock s = middleThirdClock r := by
        apply Subtype.ext
        change (2 * (s : ℝ) + max 0 (2 * (s : ℝ) - 1)) / 3 =
          ((4 * (s : ℝ) - 2) + 1) / 3
        rw [max_eq_right (by linarith)]
        ring
      change B (⟨2 * (2 * (s : ℝ) - 1), by
        constructor <;> linarith⟩, zeroWidth) =
        bandBoundaryHomotopy m hm J B A0 A1 h0 h1 (1, (physicalCoreClock s, zeroWidth))
      have hr : (⟨2 * (2 * (s : ℝ) - 1), by
          constructor <;> linarith⟩ : unitInterval) = r := by
        apply Subtype.ext
        change 2 * (2 * (s : ℝ) - 1) = 4 * (s : ℝ) - 2
        ring
      rw [hr, hf]
      exact (bandBoundaryHomotopy_middleThird m hm J B A0 A1 h0 h1 r).symm
    · have hi : ¬ (2 * (s : ℝ) - 1 : ℝ) ≤ 1 / 2 := by linarith
      rw [Path.trans_apply, dite_eq_right hi]
      let r : unitInterval := ⟨4 * (s : ℝ) - 3, by
        constructor <;> linarith [s.property.2]⟩
      have hf : physicalCoreClock s = lastThirdClock r := by
        apply Subtype.ext
        change (2 * (s : ℝ) + max 0 (2 * (s : ℝ) - 1)) / 3 =
          ((4 * (s : ℝ) - 3) + 2) / 3
        rw [max_eq_right (by linarith)]
        ring
      change J (bowlContraction m hm (⟨2 * (2 * (s : ℝ) - 1) - 1, by
        constructor <;> linarith [s.property.2]⟩, A1 zeroWidth)) =
        bandBoundaryHomotopy m hm J B A0 A1 h0 h1 (1, (physicalCoreClock s, zeroWidth))
      have hr : (⟨2 * (2 * (s : ℝ) - 1) - 1, by
          constructor <;> linarith [s.property.2]⟩ : unitInterval) = r := by
        apply Subtype.ext
        change 2 * (2 * (s : ℝ) - 1) - 1 = 4 * (s : ℝ) - 3
        ring
      rw [hr, hf]
      exact (bandBoundaryHomotopy_lastThird m hm J B A0 A1 h0 h1 r).symm

private theorem generatedSpine_physicalCoreLoop :
    Path.Homotopic
      ((generatedSpinePath m hm J B A0 A1 h0 h1).reparam
        graphGeneratorClock graphGeneratorClock.continuous graphGeneratorClock_zero graphGeneratorClock_one)
      (generatedPhysicalCoreLoop m hm J B A0 A1 h0 h1) := by
  have hp : generatedPhysicalCoreLoop m hm J B A0 A1 h0 h1 =
      (generatedSpinePath m hm J B A0 A1 h0 h1).reparam
        physicalCoreClock physicalCoreClock.continuous physicalCoreClock_zero physicalCoreClock_one := by
    ext s
    exact generatedPhysicalCoreLoop_clock m hm J B A0 A1 h0 h1 s
  rw [hp]
  exact ⟨clockPathHomotopy (generatedSpinePath m hm J B A0 A1 h0 h1)⟩

end GeneratedPhysicalPaths


section GeneratedGraphInclusion
variable (m : ℕ) (hm : 0 < m) {S : Type*} [TopologicalSpace S]
  (J : C(Family.DoubleTwistSeifertNegativeBowl.Bowl m hm, S))
  (B : Fin 2 → C(Rect, S))
  (A0 A1 : Fin 2 → C(Width, Family.DoubleTwistSeifertNegativeBowl.Bowl m hm))
  (h0 : ∀ (p : Fin 2) (u : Width), B p (0, u) = J (A0 p u))
  (h1 : ∀ (p : Fin 2) (u : Width), B p (1, u) = J (A1 p u))

private def generatedGraphRaw : C(Raw Vertex Edge, S) where
  toFun a := Sum.elim (fun _ : Vertex => J (bowlBase m hm))
    (fun ps : Edge × unitInterval =>
      generatedSpinePath m hm J (B ps.1) (A0 ps.1) (A1 ps.1) (h0 ps.1) (h1 ps.1) ps.2) a
  continuous_toFun := by
    have hp : Continuous (fun p : Fin 2 =>
        (generatedSpinePath m hm J (B p) (A0 p) (A1 p) (h0 p) (h1 p)).toContinuousMap) :=
      continuous_of_discreteTopology
    have hE : Continuous (fun ps : Edge × unitInterval =>
        generatedSpinePath m hm J (B ps.1) (A0 ps.1) (A1 ps.1) (h0 ps.1) (h1 ps.1) ps.2) :=
      continuous_eval.comp ((hp.comp continuous_fst).prodMk continuous_snd)
    exact continuous_const.sumElim hE

private def generatedGraphNormal : Normal Vertex Edge → S
  | Sum.inl _ => J (bowlBase m hm)
  | Sum.inr (p, s) =>
      generatedSpinePath m hm J (B p) (A0 p) (A1 p) (h0 p) (h1 p)
        ⟨s.val, ⟨s.property.1.le, s.property.2.le⟩⟩

private theorem generatedGraphRaw_normalized (a : Raw Vertex Edge) :
    generatedGraphRaw m hm J B A0 A1 h0 h1 a =
      generatedGraphNormal m hm J B A0 A1 h0 h1
        (KnotHolonomy.Topology.FiniteMultigraphRealization.normalize source target a) := by
  rcases a with v | ⟨p, s⟩
  · rfl
  · by_cases hzero : (s : ℝ) = 0
    · have hs : s = 0 := Subtype.ext hzero
      subst s
      simp [generatedGraphRaw, generatedGraphNormal,
        KnotHolonomy.Topology.FiniteMultigraphRealization.normalize]
    · by_cases hone : (s : ℝ) = 1
      · have hs : s = 1 := Subtype.ext hone
        subst s
        simp [generatedGraphRaw, generatedGraphNormal,
          KnotHolonomy.Topology.FiniteMultigraphRealization.normalize]
      · simp only [generatedGraphRaw, generatedGraphNormal,
          KnotHolonomy.Topology.FiniteMultigraphRealization.normalize,
          dite_eq_right hzero, dite_eq_right hone]
        rfl

private theorem generatedGraphRaw_fiber (a b : Raw Vertex Edge)
    (h : quotientContinuousMap source target a = quotientContinuousMap source target b) :
    generatedGraphRaw m hm J B A0 A1 h0 h1 a =
      generatedGraphRaw m hm J B A0 A1 h0 h1 b := by
  have hn := (KnotHolonomy.Topology.FiniteMultigraphRealization.quotientMap_eq_iff
    source target a b).mp h
  rw [generatedGraphRaw_normalized, generatedGraphRaw_normalized, hn]

/-- Generated graph map; its spine edges and endpoint compatibility come from actual Bowl contraction. -/
private def generatedGraphI : C(Graph, S) :=
  compactDescent (quotientContinuousMap source target) (quotientMap_surjective source target)
    (generatedGraphRaw m hm J B A0 A1 h0 h1)
    (generatedGraphRaw_fiber m hm J B A0 A1 h0 h1)

private theorem generatedGraphI_vertex :
    generatedGraphI m hm J B A0 A1 h0 h1 graphBase = J (bowlBase m hm) :=
  compactDescent_comp (quotientContinuousMap source target) (quotientMap_surjective source target)
    (generatedGraphRaw m hm J B A0 A1 h0 h1)
    (generatedGraphRaw_fiber m hm J B A0 A1 h0 h1) (Sum.inl PUnit.unit)

private theorem generatedGraphI_edge (p : Fin 2) (s : unitInterval) :
    generatedGraphI m hm J B A0 A1 h0 h1 (edgeMap source target p s) =
      generatedSpinePath m hm J (B p) (A0 p) (A1 p) (h0 p) (h1 p) s :=
  compactDescent_comp (quotientContinuousMap source target) (quotientMap_surjective source target)
    (generatedGraphRaw m hm J B A0 A1 h0 h1)
    (generatedGraphRaw_fiber m hm J B A0 A1 h0 h1) (Sum.inr (p, s))

private def generatedGraphGeneratorLoop (p : Fin 2) :
    Path (J (bowlBase m hm)) (J (bowlBase m hm)) :=
  ((graphGeneratorLoop p).map (generatedGraphI m hm J B A0 A1 h0 h1).continuous).cast
    (generatedGraphI_vertex m hm J B A0 A1 h0 h1).symm
    (generatedGraphI_vertex m hm J B A0 A1 h0 h1).symm

private theorem generatedGraphGeneratorLoop_clock (p : Fin 2) (s : unitInterval) :
    generatedGraphGeneratorLoop m hm J B A0 A1 h0 h1 p s =
      generatedSpinePath m hm J (B p) (A0 p) (A1 p) (h0 p) (h1 p) (graphGeneratorClock s) := by
  change generatedGraphI m hm J B A0 A1 h0 h1 (graphGeneratorLoop p s) = _
  rw [graphGeneratorLoop_clock, generatedGraphI_edge]

private theorem generatedGraphGeneratorLoop_physicalCoreLoop (p : Fin 2) :
    Path.Homotopic (generatedGraphGeneratorLoop m hm J B A0 A1 h0 h1 p)
      (generatedPhysicalCoreLoop m hm J (B p) (A0 p) (A1 p) (h0 p) (h1 p)) := by
  have hp : generatedGraphGeneratorLoop m hm J B A0 A1 h0 h1 p =
      (generatedSpinePath m hm J (B p) (A0 p) (A1 p) (h0 p) (h1 p)).reparam
        graphGeneratorClock graphGeneratorClock.continuous
        graphGeneratorClock_zero graphGeneratorClock_one := by
    ext s
    exact generatedGraphGeneratorLoop_clock m hm J B A0 A1 h0 h1 p s
  rw [hp]
  exact generatedSpine_physicalCoreLoop m hm J (B p) (A0 p) (A1 p) (h0 p) (h1 p)

end GeneratedGraphInclusion


/-- Actual compact presentation domain, with frozen Bowl and the whole closed rectangles. -/
abbrev SurfaceRaw (m : ℕ) (hm : 0 < m) :=
  Family.DoubleTwistSeifertNegativeBowl.Bowl m hm ⊕ (Fin 2 × Rect)

instance surfaceRawCompactSpace (m : ℕ) (hm : 0 < m) : CompactSpace (SurfaceRaw m hm) := by
  let := Family.DoubleTwistSeifertNegativeBowl.bowl_compactSpace m hm
  infer_instance

private def surfaceRhoRaw (m : ℕ) (hm : 0 < m) : C(SurfaceRaw m hm, Graph) where
  toFun a := Sum.elim (fun _ => graphBase)
    (fun pz : Fin 2 × Rect => edgeMap source target pz.1 pz.2.1) a
  continuous_toFun := by
    have hE : Continuous (fun pz : Fin 2 × Rect => edgeMap source target pz.1 pz.2.1) :=
      (quotientContinuousMap source target).continuous.comp
        (continuous_inr.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
    exact continuous_const.sumElim hE

private theorem surfaceRhoRaw_firstEnd (m : ℕ) (hm : 0 < m) (p : Fin 2) (u : Width) :
    surfaceRhoRaw m hm (Sum.inr (p, (0, u))) = graphBase := by
  change edgeMap source target p 0 = graphBase
  exact edgeMap_zero source target p

private theorem surfaceRhoRaw_lastEnd (m : ℕ) (hm : 0 < m) (p : Fin 2) (u : Width) :
    surfaceRhoRaw m hm (Sum.inr (p, (1, u))) = graphBase := by
  change edgeMap source target p 1 = graphBase
  exact edgeMap_one source target p

section GeneratedSurfaceTimeRaw
variable (m : ℕ) (hm : 0 < m) {S : Type*} [TopologicalSpace S]
  (J : C(Family.DoubleTwistSeifertNegativeBowl.Bowl m hm, S))
  (B : Fin 2 → C(Rect, S))
  (A0 A1 : Fin 2 → C(Width, Family.DoubleTwistSeifertNegativeBowl.Bowl m hm))
  (h0 : ∀ (p : Fin 2) (u : Width), B p (0, u) = J (A0 p u))
  (h1 : ∀ (p : Fin 2) (u : Width), B p (1, u) = J (A1 p u))

private def generatedSurfacePresentation : C(SurfaceRaw m hm, S) where
  toFun a := Sum.elim J (fun pz : Fin 2 × Rect => B pz.1 pz.2) a
  continuous_toFun := by
    have hp : Continuous B := continuous_of_discreteTopology
    have hE : Continuous (fun pz : Fin 2 × Rect => B pz.1 pz.2) :=
      continuous_eval.comp ((hp.comp continuous_fst).prodMk continuous_snd)
    exact J.continuous.sumElim hE

/-- Generated raw time map on the literal Bowl plus physical whole rectangles. -/
private def generatedSurfaceTimeRaw : C(unitInterval × SurfaceRaw m hm, S) where
  toFun q := Sum.elim (fun x => J (bowlContraction m hm (q.1, x)))
    (fun pz : Fin 2 × Rect =>
      bandBoundaryHomotopy m hm J (B pz.1) (A0 pz.1) (A1 pz.1) (h0 pz.1) (h1 pz.1)
        (q.1, pz.2)) q.2
  continuous_toFun := by
    have hL : Continuous (fun q : unitInterval × Family.DoubleTwistSeifertNegativeBowl.Bowl m hm =>
        J (bowlContraction m hm q)) :=
      J.continuous.comp (bowlContraction m hm).continuous
    have hp : Continuous (fun p : Fin 2 =>
        bandBoundaryHomotopy m hm J (B p) (A0 p) (A1 p) (h0 p) (h1 p)) :=
      continuous_of_discreteTopology
    have hR : Continuous (fun q : unitInterval × (Fin 2 × Rect) =>
        bandBoundaryHomotopy m hm J (B q.2.1) (A0 q.2.1) (A1 q.2.1) (h0 q.2.1) (h1 q.2.1)
          (q.1, q.2.2)) :=
      continuous_eval.comp (((hp.comp (continuous_fst.comp continuous_snd))).prodMk
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
    have hwhole := (hL.sumElim hR).comp
      (Homeomorph.prodSumDistrib (X := unitInterval)
        (Y := Family.DoubleTwistSeifertNegativeBowl.Bowl m hm)
        (Z := Fin 2 × Rect)).continuous
    convert hwhole using 1
    funext q
    rcases q with ⟨t, x | pz⟩ <;> rfl

private theorem generatedSurfaceTimeRaw_zero (a : SurfaceRaw m hm) :
    generatedSurfaceTimeRaw m hm J B A0 A1 h0 h1 (0, a) =
      generatedSurfacePresentation m hm J B a := by
  rcases a with x | ⟨p, z⟩
  · change J (bowlContraction m hm (0, x)) = J x
    rw [ContinuousMap.Homotopy.apply_zero]
    rfl
  · exact bandBoundaryHomotopy_zero m hm J (B p) (A0 p) (A1 p) (h0 p) (h1 p) z

private theorem generatedSurfaceTimeRaw_one (a : SurfaceRaw m hm) :
    generatedSurfaceTimeRaw m hm J B A0 A1 h0 h1 (1, a) =
      generatedGraphI m hm J B A0 A1 h0 h1 (surfaceRhoRaw m hm a) := by
  rcases a with x | ⟨p, z⟩
  · change J (bowlContraction m hm (1, x)) =
      generatedGraphI m hm J B A0 A1 h0 h1 graphBase
    rw [ContinuousMap.Homotopy.apply_one]
    exact (generatedGraphI_vertex m hm J B A0 A1 h0 h1).symm
  · change bandBoundaryHomotopy m hm J (B p) (A0 p) (A1 p) (h0 p) (h1 p) (1, z) =
      generatedGraphI m hm J B A0 A1 h0 h1 (edgeMap source target p z.1)
    rw [generatedGraphI_edge]
    exact bandBoundaryHomotopy_one_width_independent
      m hm J (B p) (A0 p) (A1 p) (h0 p) (h1 p) z.1 z.2 zeroWidth

private theorem generatedSurfaceTimeRaw_firstEnd (t : unitInterval) (p : Fin 2) (u : Width) :
    generatedSurfaceTimeRaw m hm J B A0 A1 h0 h1 (t, Sum.inl (A0 p u)) =
      generatedSurfaceTimeRaw m hm J B A0 A1 h0 h1 (t, Sum.inr (p, (0, u))) :=
  (bandBoundaryHomotopy_first_end
    m hm J (B p) (A0 p) (A1 p) (h0 p) (h1 p) t u).symm

private theorem generatedSurfaceTimeRaw_lastEnd (t : unitInterval) (p : Fin 2) (u : Width) :
    generatedSurfaceTimeRaw m hm J B A0 A1 h0 h1 (t, Sum.inl (A1 p u)) =
      generatedSurfaceTimeRaw m hm J B A0 A1 h0 h1 (t, Sum.inr (p, (1, u))) :=
  (bandBoundaryHomotopy_last_end
    m hm J (B p) (A0 p) (A1 p) (h0 p) (h1 p) t u).symm

end GeneratedSurfaceTimeRaw


private theorem loopClass_cast {S : Type*} [TopologicalSpace S]
    {a b : S} (γ : Path a a) (h : b = a) :
    KnotHolonomy.Topology.SingularLoopClass.loopClass (γ.cast h h) =
      KnotHolonomy.Topology.SingularLoopClass.loopClass γ := by
  cases h
  rfl

section GeneratedPhysicalLoopClass
variable (m : ℕ) (hm : 0 < m) {S : Type} [TopologicalSpace S]
  (J : C(Family.DoubleTwistSeifertNegativeBowl.Bowl m hm, S))
  (B : Fin 2 → C(Rect, S))
  (A0 A1 : Fin 2 → C(Width, Family.DoubleTwistSeifertNegativeBowl.Bowl m hm))
  (h0 : ∀ (p : Fin 2) (u : Width), B p (0, u) = J (A0 p u))
  (h1 : ∀ (p : Fin 2) (u : Width), B p (1, u) = J (A1 p u))

/-- Genuine singular H1 naturality identifies the generated physical loop class. -/
private theorem generatedGraphI_loopClass (p : Fin 2) :
    (SurfaceHomology.H1Functor.map
      (TopCat.ofHom (generatedGraphI m hm J B A0 A1 h0 h1))).hom
        (KnotHolonomy.Topology.SingularLoopClass.loopClass (graphGeneratorLoop p)) =
      KnotHolonomy.Topology.SingularLoopClass.loopClass
        (generatedPhysicalCoreLoop m hm J (B p) (A0 p) (A1 p) (h0 p) (h1 p)) := by
  rw [KnotHolonomy.Topology.SingularLoopNaturality.loopClass_map]
  have hc := loopClass_cast
    ((graphGeneratorLoop p).map (generatedGraphI m hm J B A0 A1 h0 h1).continuous)
    (generatedGraphI_vertex m hm J B A0 A1 h0 h1).symm
  exact hc.symm.trans
    (KnotHolonomy.Topology.SingularLoopClass.loopClass_homotopic
      (generatedGraphGeneratorLoop_physicalCoreLoop m hm J B A0 A1 h0 h1 p))

private theorem generatedGraphI_smul_loopClass (p : Fin 2) (q : ℚ) :
    (SurfaceHomology.H1Functor.map
      (TopCat.ofHom (generatedGraphI m hm J B A0 A1 h0 h1))).hom
        (q • KnotHolonomy.Topology.SingularLoopClass.loopClass (graphGeneratorLoop p)) =
      q • KnotHolonomy.Topology.SingularLoopClass.loopClass
        (generatedPhysicalCoreLoop m hm J (B p) (A0 p) (A1 p) (h0 p) (h1 p)) := by
  rw [map_smul, generatedGraphI_loopClass]

end GeneratedPhysicalLoopClass


private theorem graphH1Physical_symm_single (p : Fin 2) (q : ℚ) :
    graphH1Physical.symm (Pi.single p q) =
      q • KnotHolonomy.Topology.SingularLoopClass.loopClass (graphGeneratorLoop p) := by
  rw [← graphH1Physical_generator p q, LinearEquiv.symm_apply_apply]

private def graphPhysicalBasis : Module.Basis (Fin 2) ℚ (SurfaceHomology.H1Q Graph) :=
  (Pi.basisFun ℚ (Fin 2)).map graphH1Physical.symm

private theorem graphPhysicalBasis_apply (p : Fin 2) :
    graphPhysicalBasis p =
      KnotHolonomy.Topology.SingularLoopClass.loopClass (graphGeneratorLoop p) := by
  rw [graphPhysicalBasis, Module.Basis.map_apply, Pi.basisFun_apply,
    graphH1Physical_symm_single, one_smul]

private theorem graphPhysicalBasis_repr (x : SurfaceHomology.H1Q Graph) (p : Fin 2) :
    graphPhysicalBasis.repr x p = graphH1Physical x p := by
  rw [graphPhysicalBasis, Module.Basis.map_repr, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply, Pi.basisFun_repr]

private theorem graphH1_finiteDimensional :
    FiniteDimensional ℚ (SurfaceHomology.H1Q Graph) :=
  graphH1Physical.symm.finiteDimensional

private theorem graphH1_finrank : Module.finrank ℚ (SurfaceHomology.H1Q Graph) = 2 := by
  rw [graphH1Physical.finrank_eq]
  simp

/-- The unchanged genuine singular-H1 genus predicate, only for this actual two-edge graph. -/
private theorem graph_hasHomologicalGenus_one : SurfaceHomology.HasHomologicalGenus Graph 1 := by
  change Nonempty (SurfaceHomology.H1Q Graph ≃ₗ[ℚ] (Fin 2 → ℚ))
  exact ⟨graphH1Physical⟩


open Family.DoubleTwistSeifertPositiveBandSurface
  (PositiveCarrier finalBand bandImage positiveCarrierSet attachingAxis)

private theorem physicalEnd_box (m : ℕ) (hm : 0 < m) (p ε : Fin 2) :
    endBox m hm (physicalEnd p ε) = p := by
  fin_cases ε
  · simpa [physicalEnd] using
      Family.DoubleTwistSeifertPositiveBandSurface.firstCapIndex_endBox m hm p
  · simpa [physicalEnd] using
      Family.DoubleTwistSeifertPositiveBandSurface.lastCapIndex_endBox m hm p

/-- Actual attachment into the SAME frozen Bowl, with every closed cap endpoint included. -/
def bowlAttachment (m : ℕ) (hm : 0 < m) (p ε : Fin 2) :
    C(Width, Family.DoubleTwistSeifertNegativeBowl.Bowl m hm) where
  toFun u := ⟨Family.DoubleTwistSeifertGlobalPortSources.portGraph m hm (physicalEnd p ε)
      (endY m hm p ε u),
    Family.DoubleTwistSeifertPositiveBandSurface.portGraph_mem_bowl
      m hm (physicalEnd p ε) (endY m hm p ε u) (endY_bound m hm p ε u)⟩
  continuous_toFun := by
    have h := (Family.DoubleTwistSeifertGlobalPortSeparation.portGraph_smooth
      m hm (physicalEnd p ε)).continuous.comp (endY_continuous m hm p ε)
    exact h.subtype_mk (fun u =>
      Family.DoubleTwistSeifertPositiveBandSurface.portGraph_mem_bowl
        m hm (physicalEnd p ε) (endY m hm p ε u) (endY_bound m hm p ε u))

private theorem bowlPoint_mem_carrier (m : ℕ) (hm : 0 < m)
    (x : Family.DoubleTwistSeifertNegativeBowl.Bowl m hm) :
    x.val ∈ positiveCarrierSet m hm := Or.inl x.property

/-- Literal Bowl inclusion into the released PositiveCarrier subtype. -/
def bowlInclusion (m : ℕ) (hm : 0 < m) :
    C(Family.DoubleTwistSeifertNegativeBowl.Bowl m hm, PositiveCarrier m hm) where
  toFun x := ⟨x.val, Or.inl x.property⟩
  continuous_toFun := by
    have h : Continuous (fun x : Family.DoubleTwistSeifertNegativeBowl.Bowl m hm => x.val) :=
      continuous_subtype_val
    exact h.subtype_mk (bowlPoint_mem_carrier m hm)

private theorem rectangleBand_mem_carrier (m : ℕ) (hm : 0 < m) (p : Fin 2) (z : Rect) :
    finalBand m hm p (bandRectangleHomeomorph m hm z) ∈ positiveCarrierSet m hm :=
  Or.inr (Set.mem_iUnion.mpr
    ⟨p, ⟨bandRectangleHomeomorph m hm z, (bandRectangleHomeomorph m hm z).property, rfl⟩⟩)

/-- The actual finalBand on the whole compiled closed rectangle; no replacement carrier. -/
def bandSquare (m : ℕ) (hm : 0 < m) (p : Fin 2) : C(Rect, PositiveCarrier m hm) where
  toFun z := ⟨finalBand m hm p (bandRectangleHomeomorph m hm z),
    Or.inr (Set.mem_iUnion.mpr
      ⟨p, ⟨bandRectangleHomeomorph m hm z, (bandRectangleHomeomorph m hm z).property, rfl⟩⟩)⟩
  continuous_toFun := by
    have h : Continuous (fun z : Rect => finalBand m hm p (bandRectangleHomeomorph m hm z)) :=
      (Family.DoubleTwistSeifertPositiveBandSurface.finalBand_contDiff m hm p).continuous.comp
        (continuous_subtype_val.comp (bandRectangleHomeomorph m hm).continuous)
    exact h.subtype_mk (rectangleBand_mem_carrier m hm p)

theorem bandSquare_end (m : ℕ) (hm : 0 < m) (p ε : Fin 2) (u : Width) :
    bandSquare m hm p (endpointClock ε, u) =
      bowlInclusion m hm (bowlAttachment m hm p ε u) := by
  apply Subtype.ext
  change finalBand m hm p (bandRectangleHomeomorph m hm (endpointClock ε, u)) =
    Family.DoubleTwistSeifertGlobalPortSources.portGraph m hm (physicalEnd p ε) (endY m hm p ε u)
  rw [bandRectangle_end]
  simpa only [physicalEnd_box] using
    Family.DoubleTwistSeifertPositiveBandSurface.finalBand_full_axis
      m hm (physicalEnd p ε) (endY m hm p ε u) (endY_bound m hm p ε u)

theorem bowlAttachment_axis (m : ℕ) (hm : 0 < m) (p ε : Fin 2) :
    Set.range (fun u : Width => (bowlAttachment m hm p ε u).val) =
      attachingAxis m hm (physicalEnd p ε) := by
  ext w
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨endY m hm p ε u, abs_le.mp (endY_bound m hm p ε u), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    have hyr : y ∈ Set.range (endY m hm p ε) := by
      rw [endY_range]
      exact hy
    rcases hyr with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    change Family.DoubleTwistSeifertGlobalPortSources.portGraph m hm (physicalEnd p ε)
      (endY m hm p ε u) =
      Family.DoubleTwistSeifertGlobalPortSources.portGraph m hm (physicalEnd p ε) y
    rw [hu]


private theorem physicalEnd_covers_box (m : ℕ) (hm : 0 < m) (p : Fin 2) (a : Fin 4)
    (ha : endBox m hm a = p) : ∃ ε : Fin 2, physicalEnd p ε = a := by
  fin_cases p <;> fin_cases a <;> simp [endBox_eq_vector] at ha
  all_goals first | exact ⟨0, by rfl⟩ | exact ⟨1, by rfl⟩

theorem bowlInclusion_injective (m : ℕ) (hm : 0 < m) :
    Function.Injective (bowlInclusion m hm) := by
  intro x y h
  apply Subtype.ext
  exact congrArg (fun w : PositiveCarrier m hm => w.val) h

theorem bandSquare_injective (m : ℕ) (hm : 0 < m) (p : Fin 2) :
    Function.Injective (bandSquare m hm p) := by
  intro z w h
  apply (bandRectangleHomeomorph m hm).injective
  apply Subtype.ext
  exact Family.DoubleTwistSeifertPositiveBandSurface.finalBand_injective m hm p
    (congrArg Subtype.val h)

private theorem bandSquare_ne_of_ne (m : ℕ) (hm : 0 < m)
    (p q : Fin 2) (hpq : p ≠ q) (z w : Rect) :
    bandSquare m hm p z ≠ bandSquare m hm q w := by
  intro h
  have hv := congrArg Subtype.val h
  have hp : (bandSquare m hm p z).val ∈ bandImage m hm p :=
    ⟨bandRectangleHomeomorph m hm z, (bandRectangleHomeomorph m hm z).property, rfl⟩
  have hq : (bandSquare m hm p z).val ∈ bandImage m hm q := by
    rw [hv]
    exact ⟨bandRectangleHomeomorph m hm w, (bandRectangleHomeomorph m hm w).property, rfl⟩
  exact Set.disjoint_left.mp
    (Family.DoubleTwistSeifertPositiveBandSurface.bandImages_pairwise_disjoint m hm hpq) hp hq

private theorem bandSquare_endpoint_mem_bowl (m : ℕ) (hm : 0 < m)
    (p ε : Fin 2) (u : Width) :
    (bandSquare m hm p (endpointClock ε, u)).val ∈
      Family.DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm := by
  rw [congrArg Subtype.val (bandSquare_end m hm p ε u)]
  exact (bowlAttachment m hm p ε u).property

/-- Complete actual Bowl preimage, proved from the frozen whole intersection and injection. -/
theorem bandSquare_mem_bowl_iff (m : ℕ) (hm : 0 < m) (p : Fin 2) (z : Rect) :
    (bandSquare m hm p z).val ∈ Family.DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm ↔
      z.1 = 0 ∨ z.1 = 1 := by
  constructor
  · intro hzB
    have hw : (bandSquare m hm p z).val ∈
        bandImage m hm p ∩ Family.DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm :=
      ⟨⟨bandRectangleHomeomorph m hm z, (bandRectangleHomeomorph m hm z).property, rfl⟩, hzB⟩
    rw [Family.DoubleTwistSeifertPositiveBandSurface.band_bowl_intersection] at hw
    rcases Set.mem_iUnion.mp hw with ⟨a, ha⟩
    rcases ha with ⟨y, hy, he⟩
    rcases physicalEnd_covers_box m hm p a.val a.property with ⟨ε, hε⟩
    rw [← hε] at hy he
    have hyr : y ∈ Set.range (endY m hm p ε) := by
      rw [endY_range]
      exact hy
    rcases hyr with ⟨u, hu⟩
    have hv : finalBand m hm p (bandRectangleHomeomorph m hm z) =
        finalBand m hm p (bandRectangleHomeomorph m hm (endpointClock ε, u)) := by
      calc
        _ = Family.DoubleTwistSeifertGlobalPortSources.portGraph m hm (physicalEnd p ε) y := he.symm
        _ = Family.DoubleTwistSeifertGlobalPortSources.portGraph m hm (physicalEnd p ε)
            (endY m hm p ε u) := by rw [hu]
        _ = _ := (congrArg Subtype.val (bandSquare_end m hm p ε u)).symm
    have hs : z = (endpointClock ε, u) :=
      (bandRectangleHomeomorph m hm).injective
        (Subtype.ext (Family.DoubleTwistSeifertPositiveBandSurface.finalBand_injective m hm p hv))
    rw [hs]
    fin_cases ε <;> simp [endpointClock]
  · rintro (hs | hs)
    · have hz : z = (endpointClock 0, z.2) := by
        apply Prod.ext
        · simpa [endpointClock] using hs
        · rfl
      rw [hz]
      exact bandSquare_endpoint_mem_bowl m hm p 0 z.2
    · have hz : z = (endpointClock 1, z.2) := by
        apply Prod.ext
        · simpa [endpointClock] using hs
        · rfl
      rw [hz]
      exact bandSquare_endpoint_mem_bowl m hm p 1 z.2


/-- Literal released actual carrier presentation; domain is the original Bowl plus whole bands. -/
def surfacePresentation (m : ℕ) (hm : 0 < m) :
    C(SurfaceRaw m hm, PositiveCarrier m hm) :=
  generatedSurfacePresentation m hm (bowlInclusion m hm) (bandSquare m hm)

theorem surfacePresentation_surjective (m : ℕ) (hm : 0 < m) :
    Function.Surjective (surfacePresentation m hm) := by
  intro x
  rcases x.property with hx | hx
  · refine ⟨Sum.inl ⟨x.val, hx⟩, ?_⟩
    apply Subtype.ext
    rfl
  · rcases Set.mem_iUnion.mp hx with ⟨p, y, hy, he⟩
    refine ⟨Sum.inr (p, (bandRectangleHomeomorph m hm).symm ⟨y, hy⟩), ?_⟩
    apply Subtype.ext
    change finalBand m hm p
      (bandRectangleHomeomorph m hm ((bandRectangleHomeomorph m hm).symm ⟨y, hy⟩)) = x.val
    rw [(bandRectangleHomeomorph m hm).apply_symm_apply]
    exact he

theorem surfacePresentation_isQuotientMap (m : ℕ) (hm : 0 < m) :
    IsQuotientMap (surfacePresentation m hm) :=
  IsQuotientMap.of_surjective_continuous (surfacePresentation_surjective m hm)
    (surfacePresentation m hm).continuous

private theorem bowl_band_fiber (m : ℕ) (hm : 0 < m)
    (x : Family.DoubleTwistSeifertNegativeBowl.Bowl m hm) (p : Fin 2) (z : Rect)
    (h : bowlInclusion m hm x = bandSquare m hm p z) :
    ∃ (ε : Fin 2) (u : Width), x = bowlAttachment m hm p ε u ∧ z = (endpointClock ε, u) := by
  have hb : (bandSquare m hm p z).val ∈
      Family.DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm := by
    rw [← congrArg (fun w : PositiveCarrier m hm => w.val) h]
    exact x.property
  rcases (bandSquare_mem_bowl_iff m hm p z).mp hb with hs | hs
  · have hz : z = (endpointClock 0, z.2) := by
      apply Prod.ext
      · simpa [endpointClock] using hs
      · rfl
    have hx : x = bowlAttachment m hm p 0 z.2 := by
      apply bowlInclusion_injective m hm
      exact h.trans (by rw [hz]; exact bandSquare_end m hm p 0 z.2)
    exact ⟨0, z.2, hx, hz⟩
  · have hz : z = (endpointClock 1, z.2) := by
      apply Prod.ext
      · simpa [endpointClock] using hs
      · rfl
    have hx : x = bowlAttachment m hm p 1 z.2 := by
      apply bowlInclusion_injective m hm
      exact h.trans (by rw [hz]; exact bandSquare_end m hm p 1 z.2)
    exact ⟨1, z.2, hx, hz⟩

/-- COMPLETE actual presentation kernel, from actual injections/disjointness/whole Bowl incidence. -/
theorem surfacePresentation_fiber (m : ℕ) (hm : 0 < m) (a b : SurfaceRaw m hm) :
    surfacePresentation m hm a = surfacePresentation m hm b ↔
      a = b ∨
      ∃ (p ε : Fin 2) (u : Width),
        (a = Sum.inl (bowlAttachment m hm p ε u) ∧
          b = Sum.inr (p, (endpointClock ε, u))) ∨
        (b = Sum.inl (bowlAttachment m hm p ε u) ∧
          a = Sum.inr (p, (endpointClock ε, u))) := by
  constructor
  · intro h
    rcases a with x | ⟨p, z⟩ <;> rcases b with y | ⟨q, w⟩
    · exact Or.inl (congrArg Sum.inl (bowlInclusion_injective m hm h))
    · rcases bowl_band_fiber m hm x q w h with ⟨ε, u, hx, hw⟩
      exact Or.inr ⟨q, ε, u, Or.inl
        ⟨congrArg Sum.inl hx, congrArg Sum.inr (congrArg (fun z : Rect => (q, z)) hw)⟩⟩
    · rcases bowl_band_fiber m hm y p z h.symm with ⟨ε, u, hy, hz⟩
      exact Or.inr ⟨p, ε, u, Or.inr
        ⟨congrArg Sum.inl hy, congrArg Sum.inr (congrArg (fun w : Rect => (p, w)) hz)⟩⟩
    · have hpq : p = q := by
        by_contra hpq
        exact bandSquare_ne_of_ne m hm p q hpq z w h
      subst q
      have hzw : z = w := bandSquare_injective m hm p h
      subst w
      exact Or.inl rfl
  · rintro (h | ⟨p, ε, u, h⟩)
    · subst b
      rfl
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (bandSquare_end m hm p ε u).symm
      · exact bandSquare_end m hm p ε u

def surfaceTimePresentation (m : ℕ) (hm : 0 < m) :
    C(unitInterval × SurfaceRaw m hm, unitInterval × PositiveCarrier m hm) :=
  (ContinuousMap.id unitInterval).prodMap (surfacePresentation m hm)

private theorem surfaceTimePresentation_surjective (m : ℕ) (hm : 0 < m) :
    Function.Surjective (surfaceTimePresentation m hm) := by
  intro x
  rcases surfacePresentation_surjective m hm x.2 with ⟨a, ha⟩
  exact ⟨(x.1, a), Prod.ext rfl ha⟩

/-- Actual product presentation is quotient by compactness, continuity and actual surjectivity. -/
theorem surfaceTimePresentation_isQuotientMap (m : ℕ) (hm : 0 < m) :
    IsQuotientMap (surfaceTimePresentation m hm) :=
  IsQuotientMap.of_surjective_continuous (surfaceTimePresentation_surjective m hm)
    (surfaceTimePresentation m hm).continuous



/-- Cone fill generated from the actual Bowl contraction and actual attachment map. -/
def axisConeFill (m : ℕ) (hm : 0 < m) (p ε : Fin 2) :
    C(WidthCone, Family.DoubleTwistSeifertNegativeBowl.Bowl m hm) :=
  bowlConeFill m hm (bowlAttachment m hm p ε)

theorem axisConeFill_present (m : ℕ) (hm : 0 < m) (p ε : Fin 2)
    (r : unitInterval) (u : Width) :
    axisConeFill m hm p ε (widthConePresentation (r, u)) =
      bowlContraction m hm (r, bowlAttachment m hm p ε u) :=
  bowlConeFill_present m hm (bowlAttachment m hm p ε) r u

private theorem actualFirstEnd (m : ℕ) (hm : 0 < m) (p : Fin 2) (u : Width) :
    bandSquare m hm p (0, u) = bowlInclusion m hm (bowlAttachment m hm p 0 u) := by
  simpa only [endpointClock, Matrix.cons_val_zero] using bandSquare_end m hm p 0 u

private theorem actualLastEnd (m : ℕ) (hm : 0 < m) (p : Fin 2) (u : Width) :
    bandSquare m hm p (1, u) = bowlInclusion m hm (bowlAttachment m hm p 1 u) := by
  simpa only [endpointClock, Matrix.cons_val_one, Matrix.cons_val_zero] using
    bandSquare_end m hm p 1 u

/-- Whole band homotopy, constructed by the proved three closed-piece quotient. -/
def bandHomotopy (m : ℕ) (hm : 0 < m) (p : Fin 2) :
    C(unitInterval × Rect, PositiveCarrier m hm) :=
  bandBoundaryHomotopy m hm (bowlInclusion m hm) (bandSquare m hm p)
    (bowlAttachment m hm p 0) (bowlAttachment m hm p 1)
    (actualFirstEnd m hm p) (actualLastEnd m hm p)

theorem bandHomotopy_zero (m : ℕ) (hm : 0 < m) (p : Fin 2) (z : Rect) :
    bandHomotopy m hm p (0, z) = bandSquare m hm p z :=
  bandBoundaryHomotopy_zero m hm (bowlInclusion m hm) (bandSquare m hm p)
    (bowlAttachment m hm p 0) (bowlAttachment m hm p 1)
    (actualFirstEnd m hm p) (actualLastEnd m hm p) z

theorem bandHomotopy_end (m : ℕ) (hm : 0 < m) (p ε : Fin 2)
    (t : unitInterval) (u : Width) :
    bandHomotopy m hm p (t, (endpointClock ε, u)) =
      bowlInclusion m hm (bowlContraction m hm (t, bowlAttachment m hm p ε u)) := by
  fin_cases ε
  · exact bandBoundaryHomotopy_first_end m hm (bowlInclusion m hm) (bandSquare m hm p)
      (bowlAttachment m hm p 0) (bowlAttachment m hm p 1)
      (actualFirstEnd m hm p) (actualLastEnd m hm p) t u
  · exact bandBoundaryHomotopy_last_end m hm (bowlInclusion m hm) (bandSquare m hm p)
      (bowlAttachment m hm p 0) (bowlAttachment m hm p 1)
      (actualFirstEnd m hm p) (actualLastEnd m hm p) t u

theorem bandHomotopy_one_width (m : ℕ) (hm : 0 < m)
    (p : Fin 2) (s : unitInterval) (u : Width) :
    bandHomotopy m hm p (1, (s, u)) =
      bandHomotopy m hm p (1, (s, zeroWidth)) :=
  bandBoundaryHomotopy_one_width_independent m hm
    (bowlInclusion m hm) (bandSquare m hm p)
    (bowlAttachment m hm p 0) (bowlAttachment m hm p 1)
    (actualFirstEnd m hm p) (actualLastEnd m hm p) s u zeroWidth

private theorem actualSurfaceRhoRaw_fiber (m : ℕ) (hm : 0 < m)
    (a b : SurfaceRaw m hm)
    (h : surfacePresentation m hm a = surfacePresentation m hm b) :
    surfaceRhoRaw m hm a = surfaceRhoRaw m hm b := by
  rcases (surfacePresentation_fiber m hm a b).mp h with rfl | ⟨p, ε, u, h⟩
  · rfl
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · fin_cases ε
      · exact (surfaceRhoRaw_firstEnd m hm p u).symm
      · exact (surfaceRhoRaw_lastEnd m hm p u).symm
    · fin_cases ε
      · exact surfaceRhoRaw_firstEnd m hm p u
      · exact surfaceRhoRaw_lastEnd m hm p u

/-- The actual surface-to-bouquet map, descended using its complete proved kernel. -/
def surfaceRho (m : ℕ) (hm : 0 < m) : C(PositiveCarrier m hm, Graph) :=
  compactDescent (surfacePresentation m hm) (surfacePresentation_surjective m hm)
    (surfaceRhoRaw m hm) (actualSurfaceRhoRaw_fiber m hm)

theorem surfaceRho_bowl (m : ℕ) (hm : 0 < m)
    (x : Family.DoubleTwistSeifertNegativeBowl.Bowl m hm) :
    surfaceRho m hm (bowlInclusion m hm x) = graphBase :=
  compactDescent_comp (surfacePresentation m hm) (surfacePresentation_surjective m hm)
    (surfaceRhoRaw m hm) (actualSurfaceRhoRaw_fiber m hm) (Sum.inl x)

theorem surfaceRho_band (m : ℕ) (hm : 0 < m) (p : Fin 2) (z : Rect) :
    surfaceRho m hm (bandSquare m hm p z) = edgeMap source target p z.1 :=
  compactDescent_comp (surfacePresentation m hm) (surfacePresentation_surjective m hm)
    (surfaceRhoRaw m hm) (actualSurfaceRhoRaw_fiber m hm) (Sum.inr (p, z))

def spineEdge (m : ℕ) (hm : 0 < m) (p : Fin 2) :
    C(unitInterval, PositiveCarrier m hm) :=
  (bandHomotopy m hm p).comp
    ⟨fun s => (1, (s, zeroWidth)), continuous_const.prodMk (continuous_id.prodMk continuous_const)⟩

/-- The actual bouquet-to-surface map generated from actual Bowl/core/return paths. -/
def surfaceI (m : ℕ) (hm : 0 < m) : C(Graph, PositiveCarrier m hm) :=
  generatedGraphI m hm (bowlInclusion m hm) (bandSquare m hm)
    (fun p => bowlAttachment m hm p 0) (fun p => bowlAttachment m hm p 1)
    (actualFirstEnd m hm) (actualLastEnd m hm)

theorem surfaceI_vertex (m : ℕ) (hm : 0 < m) :
    surfaceI m hm graphBase = bowlInclusion m hm (bowlBase m hm) :=
  generatedGraphI_vertex m hm (bowlInclusion m hm) (bandSquare m hm)
    (fun p => bowlAttachment m hm p 0) (fun p => bowlAttachment m hm p 1)
    (actualFirstEnd m hm) (actualLastEnd m hm)

theorem surfaceI_edge (m : ℕ) (hm : 0 < m) (p : Fin 2) (s : unitInterval) :
    surfaceI m hm (edgeMap source target p s) = spineEdge m hm p s :=
  generatedGraphI_edge m hm (bowlInclusion m hm) (bandSquare m hm)
    (fun p => bowlAttachment m hm p 0) (fun p => bowlAttachment m hm p 1)
    (actualFirstEnd m hm) (actualLastEnd m hm) p s

private def actualSurfaceTimeRaw (m : ℕ) (hm : 0 < m) :
    C(unitInterval × SurfaceRaw m hm, PositiveCarrier m hm) :=
  generatedSurfaceTimeRaw m hm (bowlInclusion m hm) (bandSquare m hm)
    (fun p => bowlAttachment m hm p 0) (fun p => bowlAttachment m hm p 1)
    (actualFirstEnd m hm) (actualLastEnd m hm)

/-- Time compatibility follows from actual full fibers, rather than an added assumption. -/
private theorem actualSurfaceTimeRaw_fiber (m : ℕ) (hm : 0 < m)
    (a b : unitInterval × SurfaceRaw m hm)
    (h : surfaceTimePresentation m hm a = surfaceTimePresentation m hm b) :
    actualSurfaceTimeRaw m hm a = actualSurfaceTimeRaw m hm b := by
  rcases a with ⟨t, a⟩
  rcases b with ⟨t', b⟩
  have ht : t = t' := congrArg Prod.fst h
  subst t'
  have hab : surfacePresentation m hm a = surfacePresentation m hm b := congrArg Prod.snd h
  rcases (surfacePresentation_fiber m hm a b).mp hab with rfl | ⟨p, ε, u, h⟩
  · rfl
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · fin_cases ε
      · exact generatedSurfaceTimeRaw_firstEnd m hm (bowlInclusion m hm) (bandSquare m hm)
          (fun p => bowlAttachment m hm p 0) (fun p => bowlAttachment m hm p 1)
          (actualFirstEnd m hm) (actualLastEnd m hm) t p u
      · exact generatedSurfaceTimeRaw_lastEnd m hm (bowlInclusion m hm) (bandSquare m hm)
          (fun p => bowlAttachment m hm p 0) (fun p => bowlAttachment m hm p 1)
          (actualFirstEnd m hm) (actualLastEnd m hm) t p u
    · fin_cases ε
      · exact (generatedSurfaceTimeRaw_firstEnd m hm (bowlInclusion m hm) (bandSquare m hm)
          (fun p => bowlAttachment m hm p 0) (fun p => bowlAttachment m hm p 1)
          (actualFirstEnd m hm) (actualLastEnd m hm) t p u).symm
      · exact (generatedSurfaceTimeRaw_lastEnd m hm (bowlInclusion m hm) (bandSquare m hm)
          (fun p => bowlAttachment m hm p 0) (fun p => bowlAttachment m hm p 1)
          (actualFirstEnd m hm) (actualLastEnd m hm) t p u).symm

private def actualSurfaceTime (m : ℕ) (hm : 0 < m) :
    C(unitInterval × PositiveCarrier m hm, PositiveCarrier m hm) :=
  compactDescent (surfaceTimePresentation m hm) (surfaceTimePresentation_surjective m hm)
    (actualSurfaceTimeRaw m hm) (actualSurfaceTimeRaw_fiber m hm)



private theorem actualSurfaceTime_present (m : ℕ) (hm : 0 < m)
    (t : unitInterval) (a : SurfaceRaw m hm) :
    actualSurfaceTime m hm (t, surfacePresentation m hm a) =
      actualSurfaceTimeRaw m hm (t, a) :=
  compactDescent_comp (surfaceTimePresentation m hm) (surfaceTimePresentation_surjective m hm)
    (actualSurfaceTimeRaw m hm) (actualSurfaceTimeRaw_fiber m hm) (t, a)

private def actualSurfaceHomotopy (m : ℕ) (hm : 0 < m) :
    ContinuousMap.Homotopy (ContinuousMap.id (PositiveCarrier m hm))
      ((surfaceI m hm).comp (surfaceRho m hm)) where
  toContinuousMap := actualSurfaceTime m hm
  map_zero_left x := by
    rcases surfacePresentation_surjective m hm x with ⟨a, rfl⟩
    change actualSurfaceTime m hm (0, surfacePresentation m hm a) = surfacePresentation m hm a
    rw [actualSurfaceTime_present]
    exact generatedSurfaceTimeRaw_zero m hm (bowlInclusion m hm) (bandSquare m hm)
      (fun p => bowlAttachment m hm p 0) (fun p => bowlAttachment m hm p 1)
      (actualFirstEnd m hm) (actualLastEnd m hm) a
  map_one_left x := by
    rcases surfacePresentation_surjective m hm x with ⟨a, rfl⟩
    change actualSurfaceTime m hm (1, surfacePresentation m hm a) =
      surfaceI m hm (surfaceRho m hm (surfacePresentation m hm a))
    rw [actualSurfaceTime_present]

    rw [show surfaceRho m hm (surfacePresentation m hm a) = surfaceRhoRaw m hm a from
      compactDescent_comp (surfacePresentation m hm) (surfacePresentation_surjective m hm)
        (surfaceRhoRaw m hm) (actualSurfaceRhoRaw_fiber m hm) a]
    exact generatedSurfaceTimeRaw_one m hm (bowlInclusion m hm) (bandSquare m hm)
      (fun p => bowlAttachment m hm p 0) (fun p => bowlAttachment m hm p 1)
      (actualFirstEnd m hm) (actualLastEnd m hm) a

/-- The actual surface homotopy comes from joint quotient descent on all actual fibers. -/
def surfaceLeftHomotopy (m : ℕ) (hm : 0 < m) :
    ContinuousMap.Homotopy ((surfaceI m hm).comp (surfaceRho m hm))
      (ContinuousMap.id (PositiveCarrier m hm)) :=
  (actualSurfaceHomotopy m hm).symm

private theorem surfaceRho_spineEdge (m : ℕ) (hm : 0 < m) (p : Fin 2) (s : unitInterval) :
    surfaceRho m hm (spineEdge m hm p s) =
      edgeMap source target p (graphKappa s) := by
  change surfaceRho m hm (bandBoundaryHomotopy m hm
    (bowlInclusion m hm) (bandSquare m hm p)
    (bowlAttachment m hm p 0) (bowlAttachment m hm p 1)
    (actualFirstEnd m hm p) (actualLastEnd m hm p) (1, (s, zeroWidth))) = _
  rcases bandPieces_cover (1, (s, zeroWidth)) with hL | hM | hR
  · rw [bandBoundaryHomotopy_left m hm (bowlInclusion m hm) (bandSquare m hm p)
      (bowlAttachment m hm p 0) (bowlAttachment m hm p 1)
      (actualFirstEnd m hm p) (actualLastEnd m hm p) ⟨(1, (s, zeroWidth)), hL⟩]
    rw [surfaceRho_bowl, graphKappa_left s hL]
    exact (edgeMap_zero source target p).symm
  · rw [bandBoundaryHomotopy_middle m hm (bowlInclusion m hm) (bandSquare m hm p)
      (bowlAttachment m hm p 0) (bowlAttachment m hm p 1)
      (actualFirstEnd m hm p) (actualLastEnd m hm p) ⟨(1, (s, zeroWidth)), hM⟩]
    rw [surfaceRho_band]
    apply congrArg (edgeMap source target p)
    apply Subtype.ext
    change ((s : ℝ) - (1 : ℝ) / 3) / (1 - 2 * (1 : ℝ) / 3) = (graphKappa s : ℝ)
    rw [graphKappa_middle s hM.1 hM.2]
    ring
  · rw [bandBoundaryHomotopy_right m hm (bowlInclusion m hm) (bandSquare m hm p)
      (bowlAttachment m hm p 0) (bowlAttachment m hm p 1)
      (actualFirstEnd m hm p) (actualLastEnd m hm p) ⟨(1, (s, zeroWidth)), hR⟩]
    rw [surfaceRho_bowl, graphKappa_right s hR]
    exact (edgeMap_one source target p).symm

private theorem surfaceRho_surfaceI (m : ℕ) (hm : 0 < m) :
    (surfaceRho m hm).comp (surfaceI m hm) = graphKappaMap := by
  apply ContinuousMap.ext
  intro x
  rcases quotientMap_surjective source target x with ⟨a, rfl⟩
  rcases a with v | ⟨p, s⟩
  · cases v
    change surfaceRho m hm (surfaceI m hm graphBase) = graphClockJoint (0, graphBase)
    rw [surfaceI_vertex, surfaceRho_bowl, graphClockJoint_vertex]
  · change surfaceRho m hm (surfaceI m hm (edgeMap source target p s)) =
      graphClockJoint (0, edgeMap source target p s)
    rw [surfaceI_edge, surfaceRho_spineEdge, graphClockJoint_edge]
    exact congrArg (edgeMap source target p) ((graphClockHomotopy).apply_zero s).symm

/-- Actual inverse composition on the same bouquet, via the proved endpoint-compatible clock. -/
def graphRightHomotopy (m : ℕ) (hm : 0 < m) :
    ContinuousMap.Homotopy ((surfaceRho m hm).comp (surfaceI m hm)) (ContinuousMap.id Graph) :=
  graphKappaHomotopy.cast (surfaceRho_surfaceI m hm).symm rfl

/-- The actual homotopy equivalence; both maps and both homotopies were constructed above. -/
def surfaceGraphEquiv (m : ℕ) (hm : 0 < m) :
    ContinuousMap.HomotopyEquiv (PositiveCarrier m hm) Graph where
  toFun := surfaceRho m hm
  invFun := surfaceI m hm
  left_inv := ⟨surfaceLeftHomotopy m hm⟩
  right_inv := ⟨graphRightHomotopy m hm⟩



def surfaceBase (m : ℕ) (hm : 0 < m) : PositiveCarrier m hm :=
  surfaceI m hm graphBase

def surfaceGeneratorLoop (m : ℕ) (hm : 0 < m) (p : Fin 2) :
    Path (surfaceBase m hm) (surfaceBase m hm) :=
  (graphGeneratorLoop p).map (surfaceI m hm).continuous

/-- Genuine rational singular-H1 coordinates, in the original physical band order. -/
def surfaceH1Coordinates (m : ℕ) (hm : 0 < m) :
    SurfaceHomology.H1Q (PositiveCarrier m hm) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
  (SurfaceHomology.homotopyEquivH1LinearEquiv (surfaceGraphEquiv m hm)).trans graphH1Physical

theorem surfaceH1Coordinates_symm_single (m : ℕ) (hm : 0 < m) (p : Fin 2) (q : ℚ) :
    (surfaceH1Coordinates m hm).symm (Pi.single p q) =
      q • KnotHolonomy.Topology.SingularLoopClass.loopClass (surfaceGeneratorLoop m hm p) := by
  change (SurfaceHomology.H1Functor.map (TopCat.ofHom (surfaceI m hm))).hom
    (graphH1Physical.symm (Pi.single p q)) = _
  rw [graphH1Physical_symm_single, map_smul,
    KnotHolonomy.Topology.SingularLoopNaturality.loopClass_map]
  rfl

theorem surfaceH1Coordinates_generator (m : ℕ) (hm : 0 < m) (p : Fin 2) (q : ℚ) :
    surfaceH1Coordinates m hm
      (q • KnotHolonomy.Topology.SingularLoopClass.loopClass (surfaceGeneratorLoop m hm p)) =
      Pi.single p q := by
  rw [← surfaceH1Coordinates_symm_single, LinearEquiv.apply_symm_apply]

def surfaceHomologyBasis (m : ℕ) (hm : 0 < m) :
    Module.Basis (Fin 2) ℚ (SurfaceHomology.H1Q (PositiveCarrier m hm)) :=
  (Pi.basisFun ℚ (Fin 2)).map (surfaceH1Coordinates m hm).symm

theorem surfaceHomologyBasis_apply (m : ℕ) (hm : 0 < m) (p : Fin 2) :
    surfaceHomologyBasis m hm p =
      KnotHolonomy.Topology.SingularLoopClass.loopClass (surfaceGeneratorLoop m hm p) := by
  rw [surfaceHomologyBasis, Module.Basis.map_apply, Pi.basisFun_apply,
    surfaceH1Coordinates_symm_single, one_smul]

theorem surfaceHomologyBasis_repr (m : ℕ) (hm : 0 < m)
    (x : SurfaceHomology.H1Q (PositiveCarrier m hm)) (p : Fin 2) :
    (surfaceHomologyBasis m hm).repr x p = surfaceH1Coordinates m hm x p := by
  rw [surfaceHomologyBasis, Module.Basis.map_repr, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply, Pi.basisFun_repr]

theorem surfaceH1_finiteDimensional (m : ℕ) (hm : 0 < m) :
    FiniteDimensional ℚ (SurfaceHomology.H1Q (PositiveCarrier m hm)) :=
  (surfaceH1Coordinates m hm).symm.finiteDimensional

theorem surfaceH1_finrank (m : ℕ) (hm : 0 < m) :
    Module.finrank ℚ (SurfaceHomology.H1Q (PositiveCarrier m hm)) = 2 := by
  rw [(surfaceH1Coordinates m hm).finrank_eq]
  simp

/-- The original genus predicate is witnessed by the constructed actual H1 equivalence. -/
theorem surface_hasHomologicalGenus_one (m : ℕ) (hm : 0 < m) :
    SurfaceHomology.HasHomologicalGenus (PositiveCarrier m hm) 1 := by
  change Nonempty (SurfaceHomology.H1Q (PositiveCarrier m hm) ≃ₗ[ℚ] (Fin 2 → ℚ))
  exact ⟨surfaceH1Coordinates m hm⟩

def startConnector (m : ℕ) (hm : 0 < m) (p : Fin 2) :
    Path (surfaceBase m hm) (bowlInclusion m hm (bowlAttachment m hm p 0 zeroWidth)) :=
  (generatedStartConnector m hm (bowlInclusion m hm) (bowlAttachment m hm p 0)).cast
    (surfaceI_vertex m hm) rfl

def physicalCorePath (m : ℕ) (hm : 0 < m) (p : Fin 2) :
    Path (bowlInclusion m hm (bowlAttachment m hm p 0 zeroWidth))
      (bowlInclusion m hm (bowlAttachment m hm p 1 zeroWidth)) :=
  generatedCorePath m hm (bowlInclusion m hm) (bandSquare m hm p)
    (bowlAttachment m hm p 0) (bowlAttachment m hm p 1)
    (actualFirstEnd m hm p) (actualLastEnd m hm p)

def endConnector (m : ℕ) (hm : 0 < m) (p : Fin 2) :
    Path (bowlInclusion m hm (bowlAttachment m hm p 1 zeroWidth)) (surfaceBase m hm) :=
  (generatedEndConnector m hm (bowlInclusion m hm) (bowlAttachment m hm p 1)).cast
    rfl (surfaceI_vertex m hm)

def physicalCoreLoop (m : ℕ) (hm : 0 < m) (p : Fin 2) :
    Path (surfaceBase m hm) (surfaceBase m hm) :=
  (startConnector m hm p).trans ((physicalCorePath m hm p).trans (endConnector m hm p))

/-- Actual generator and actual first-to-last core with its fixed Bowl connectors. -/
theorem surfaceGeneratorLoop_physicalCoreLoop (m : ℕ) (hm : 0 < m) (p : Fin 2) :
    Path.Homotopic (surfaceGeneratorLoop m hm p) (physicalCoreLoop m hm p) := by
  let h := (generatedGraphGeneratorLoop_physicalCoreLoop m hm
    (bowlInclusion m hm) (bandSquare m hm)
    (fun p => bowlAttachment m hm p 0) (fun p => bowlAttachment m hm p 1)
    (actualFirstEnd m hm) (actualLastEnd m hm) p).some.pathCast
      (surfaceI_vertex m hm) (surfaceI_vertex m hm)
  refine ⟨h.cast ?_ ?_⟩
  · ext s
    rfl
  · ext s
    rfl

theorem surfaceHomologyBasis_physicalCoreLoop (m : ℕ) (hm : 0 < m) (p : Fin 2) :
    surfaceHomologyBasis m hm p =
      KnotHolonomy.Topology.SingularLoopClass.loopClass (physicalCoreLoop m hm p) := by
  rw [surfaceHomologyBasis_apply]
  exact KnotHolonomy.Topology.SingularLoopClass.loopClass_homotopic
    (surfaceGeneratorLoop_physicalCoreLoop m hm p)

/-- SAME subtype topology, bound to the frozen actual named native charted structure. -/
theorem native_surface_hasHomologicalGenus_one (m : ℕ) (hm : 0 < m) :
    letI := Family.DoubleTwistSeifertPositiveBandSurface.positiveChartedSpace m hm
    SurfaceHomology.HasHomologicalGenus (PositiveCarrier m hm) 1 :=
  surface_hasHomologicalGenus_one m hm

def native_surfaceHomologyBasis (m : ℕ) (hm : 0 < m) :
    letI := Family.DoubleTwistSeifertPositiveBandSurface.positiveChartedSpace m hm
    Module.Basis (Fin 2) ℚ (SurfaceHomology.H1Q (PositiveCarrier m hm)) :=
  surfaceHomologyBasis m hm

end KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine
