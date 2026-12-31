import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.Order.IntermediateValue

/-! Actual arclength clocks using Euclidean speed, with actual global smooth
positive extension and actual smooth inverse. No seam normal form is assumed. -/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Manifold ContDiff EuclideanSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace KnotHolonomy.Geometry.RegularArcClock

/-- Literal integral clock, based at the specified source parameter. -/
def speedClock (w : ℝ → ℝ) (a t : ℝ) : ℝ := ∫ u in a..t, w u

@[simp] theorem speedClock_base (w : ℝ → ℝ) (a : ℝ) : speedClock w a a = 0 := by
  simp [speedClock]

theorem speedClock_hasDerivAt (w : ℝ → ℝ) (hw : Continuous w) (a t : ℝ) :
    HasDerivAt (speedClock w a) (w t) t :=
  intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable a t)
    hw.stronglyMeasurable.stronglyMeasurableAtFilter hw.continuousAt

theorem speedClock_deriv (w : ℝ → ℝ) (hw : Continuous w) (a t : ℝ) :
    deriv (speedClock w a) t = w t := (speedClock_hasDerivAt w hw a t).deriv

theorem speedClock_smooth (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w) (a : ℝ) :
    ContDiff ℝ ∞ (speedClock w a) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun t => (speedClock_hasDerivAt w hw.continuous a t).differentiableAt, ?_⟩
  simpa only [funext (speedClock_deriv w hw.continuous a)] using hw

theorem speedClock_strictMono (w : ℝ → ℝ) (hw : Continuous w)
    (hpos : ∀ t, 0 < w t) (a : ℝ) : StrictMono (speedClock w a) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [speedClock_deriv w hw]
  exact hpos t

/-- Exact increments, including reversed source endpoints. -/
theorem speedClock_sub (w : ℝ → ℝ) (hw : Continuous w) (a s t : ℝ) :
    speedClock w a t - speedClock w a s = ∫ u in s..t, w u :=
  intervalIntegral.integral_interval_sub_left (hw.intervalIntegrable a t)
    (hw.intervalIntegrable a s)

/-- A compact perturbation of unit speed is literally unit speed on both tails. -/
theorem exists_unit_speed_tails (w : ℝ → ℝ)
    (hcompact : HasCompactSupport (fun t => w t - 1)) :
    ∃ R : ℝ, 0 < R ∧ ∀ t, R ≤ |t| → w t = 1 := by
  obtain ⟨R, hR, hSupport⟩ := hcompact.isBounded.subset_ball_lt 0 (0 : ℝ)
  refine ⟨R, hR, fun t ht => ?_⟩
  have hnot : t ∉ tsupport (fun t => w t - 1) := by
    intro hmem
    have hball := hSupport hmem
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hball
    exact (not_lt_of_ge ht) hball
  have hz : w t - 1 = 0 := not_not.mp (fun hne => hnot (subset_tsupport _ hne))
  exact sub_eq_zero.mp hz

theorem speedClock_right_tail (w : ℝ → ℝ) (hw : Continuous w) (a R t : ℝ)
    (ht : R ≤ t) (hTail : ∀ u, R ≤ u → w u = 1) :
    speedClock w a t = speedClock w a R + (t - R) := by
  have hIntegral : (∫ u in R..t, w u) = t - R := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) ?_]
    · simp
    · intro u hu
      exact hTail u ((uIcc_of_le ht ▸ hu).1)
  have h := speedClock_sub w hw a R t
  rw [hIntegral] at h
  linarith

theorem speedClock_left_tail (w : ℝ → ℝ) (hw : Continuous w) (a R t : ℝ)
    (ht : t ≤ R) (hTail : ∀ u, u ≤ R → w u = 1) :
    speedClock w a t = speedClock w a R + (t - R) := by
  have hIntegral : (∫ u in R..t, w u) = t - R := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) ?_]
    · simp
    · intro u hu
      exact hTail u ((uIcc_of_ge ht ▸ hu).2)
  have h := speedClock_sub w hw a R t
  rw [hIntegral] at h
  linarith

/-- Actual onto-ness follows from the actual affine tails and the IVT. -/
theorem speedClock_surjective (w : ℝ → ℝ) (hw : Continuous w)
    (hcompact : HasCompactSupport (fun t => w t - 1)) (a : ℝ) :
    Surjective (speedClock w a) := by
  obtain ⟨R, _, hR⟩ := exists_unit_speed_tails w hcompact
  have hRight : ∀ t, R ≤ t →
      speedClock w a t = speedClock w a R + (t - R) := by
    intro t ht
    exact speedClock_right_tail w hw a R t ht (fun u hu =>
      hR u (hu.trans (le_abs_self u)))
  have hLeft : ∀ t, t ≤ -R →
      speedClock w a t = speedClock w a (-R) + (t + R) := by
    intro t ht
    simpa only [sub_neg_eq_add] using speedClock_left_tail w hw a (-R) t ht
      (fun u hu => hR u (by linarith [neg_le_abs u]))
  intro y
  have hc : Continuous (speedClock w a) :=
    continuous_iff_continuousAt.mpr (fun t => (speedClock_hasDerivAt w hw a t).continuousAt)
  apply mem_range_of_exists_le_of_exists_ge hc
  · refine ⟨-R - max 0 (speedClock w a (-R) - y), ?_⟩
    rw [hLeft _ (by linarith [le_max_left 0 (speedClock w a (-R) - y)])]
    linarith [le_max_right 0 (speedClock w a (-R) - y)]
  · refine ⟨R + max 0 (y - speedClock w a R), ?_⟩
    rw [hRight _ (by linarith [le_max_left 0 (y - speedClock w a R)])]
    linarith [le_max_right 0 (y - speedClock w a R)]

/-- The computed positive scalar derivative is an actual linear equivalence. -/
def speedClockDerivativeEquiv (w : ℝ → ℝ) (hpos : ∀ t, 0 < w t) (t : ℝ) : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (w t) (hpos t).ne')

theorem speedClock_hasFDerivAt_equiv (w : ℝ → ℝ) (hw : Continuous w)
    (hpos : ∀ t, 0 < w t) (a t : ℝ) :
    HasFDerivAt (speedClock w a) (speedClockDerivativeEquiv w hpos t : ℝ →L[ℝ] ℝ) t :=
  (speedClock_hasDerivAt w hw a t).hasFDerivAt_equiv (hpos t).ne'

theorem speedClock_isOpenMap (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w)
    (hpos : ∀ t, 0 < w t) (a : ℝ) : IsOpenMap (speedClock w a) := by
  apply isOpenMap_iff_nhds_le.mpr
  intro t
  have hs := (speedClock_smooth w hw a).contDiffAt.hasStrictDerivAt'
    (speedClock_hasDerivAt w hw.continuous a t) (by simp)
  exact (hs.hasStrictFDerivAt_equiv (hpos t).ne').map_nhds_eq_of_equiv.ge

/-- Actual global homeomorphism, with both inverse laws derived from strict
monotonicity and actual affine-tail onto-ness. -/
def speedClockHomeomorph (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w)
    (hpos : ∀ t, 0 < w t) (hcompact : HasCompactSupport (fun t => w t - 1))
    (a : ℝ) : ℝ ≃ₜ ℝ :=
  (Equiv.ofBijective (speedClock w a)
    ⟨(speedClock_strictMono w hw.continuous hpos a).injective,
      speedClock_surjective w hw.continuous hcompact a⟩).toHomeomorphOfContinuousOpen
    (speedClock_smooth w hw a).continuous (speedClock_isOpenMap w hw hpos a)

@[simp] theorem speedClockHomeomorph_apply (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w)
    (hpos : ∀ t, 0 < w t) (hcompact : HasCompactSupport (fun t => w t - 1))
    (a t : ℝ) : speedClockHomeomorph w hw hpos hcompact a t = speedClock w a t := rfl

/-- Actual inverse smoothness from the computed nonzero derivative and IFT. -/
theorem speedClockHomeomorph_symm_smooth (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w)
    (hpos : ∀ t, 0 < w t) (hcompact : HasCompactSupport (fun t => w t - 1)) (a : ℝ) :
    ContDiff ℝ ∞ ((speedClockHomeomorph w hw hpos hcompact a).symm : ℝ → ℝ) := by
  apply Homeomorph.contDiff_symm (f₀' := speedClockDerivativeEquiv w hpos)
  · intro t
    exact speedClock_hasFDerivAt_equiv w hw.continuous hpos a t
  · exact speedClock_smooth w hw a

/-- The genuine global positive-speed diffeomorphism. -/
def speedClockDiffeomorph (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w)
    (hpos : ∀ t, 0 < w t) (hcompact : HasCompactSupport (fun t => w t - 1))
    (a : ℝ) : ℝ ≃ₘ[ℝ] ℝ where
  toEquiv := (speedClockHomeomorph w hw hpos hcompact a).toEquiv
  contMDiff_toFun := (speedClock_smooth w hw a).contMDiff
  contMDiff_invFun := (speedClockHomeomorph_symm_smooth w hw hpos hcompact a).contMDiff

@[simp] theorem speedClockDiffeomorph_apply (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w)
    (hpos : ∀ t, 0 < w t) (hcompact : HasCompactSupport (fun t => w t - 1))
    (a t : ℝ) : speedClockDiffeomorph w hw hpos hcompact a t = speedClock w a t := rfl

/-- The literal inverse has the actual reciprocal derivative. -/
theorem speedClockDiffeomorph_symm_hasDerivAt (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w)
    (hpos : ∀ t, 0 < w t) (hcompact : HasCompactSupport (fun t => w t - 1))
    (a s : ℝ) : HasDerivAt ((speedClockDiffeomorph w hw hpos hcompact a).symm : ℝ → ℝ)
      (w ((speedClockDiffeomorph w hw hpos hcompact a).symm s))⁻¹ s := by
  let C := speedClockDiffeomorph w hw hpos hcompact a
  exact (speedClock_hasDerivAt w hw.continuous a (C.symm s)).of_local_left_inverse
    C.symm.continuous.continuousAt (hpos (C.symm s)).ne'
    (Eventually.of_forall fun y => C.apply_symm_apply y)

/-- Euclidean speed; this uses the L2 norm of actual Euclidean coordinates. -/
def arcSpeed {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ := ‖deriv γ t‖

theorem arcSpeed_coordinate_formula {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    arcSpeed γ t = Real.sqrt (∑ i, (deriv γ t i) ^ 2) := by
  simp only [arcSpeed, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]

/-- Genuine regularity is an actual open condition, derived from smoothness. -/
theorem regularSet_isOpen {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (hγ : ContDiff ℝ ∞ γ) : IsOpen {t | deriv γ t ≠ 0} :=
  (contDiff_infty_iff_deriv.mp hγ).2.continuous.isOpen_preimage _ isOpen_compl_singleton

theorem arcSpeed_contDiffOn_regularSet {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (hγ : ContDiff ℝ ∞ γ) : ContDiffOn ℝ ∞ (arcSpeed γ) {t | deriv γ t ≠ 0} :=
  (contDiff_infty_iff_deriv.mp hγ).2.contDiffOn.norm ℝ (fun _ ht => ht)

/-- Construct an actual globally smooth positive speed equal to true speed on
an actual open neighborhood of the whole compact source interval. Outside a
compact set it is exactly one. Only actual regularity on the interval is used. -/
theorem exists_positive_speed_near_regular_arc {n : ℕ}
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (hγ : ContDiff ℝ ∞ γ) (a b : ℝ)
    (hregular : ∀ t ∈ Icc a b, deriv γ t ≠ 0) :
    ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ (∀ t, 0 < w t) ∧
      HasCompactSupport (fun t => w t - 1) ∧
      ∃ V : Set ℝ, IsOpen V ∧ Icc a b ⊆ V ∧
        (∀ t ∈ V, deriv γ t ≠ 0) ∧ EqOn w (arcSpeed γ) V := by
  let U : Set ℝ := {t | deriv γ t ≠ 0}
  have hU : IsOpen U := regularSet_isOpen γ hγ
  let W : Set ℝ := U ∩ Ioo (a - 1) (b + 1)
  have hW : IsOpen W := hU.inter isOpen_Ioo
  have hIW : Icc a b ⊆ W := by
    intro t ht
    exact ⟨hregular t ht, by constructor <;> linarith [ht.1, ht.2]⟩
  obtain ⟨φ, hZero, hOne, hRange⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓘(ℝ, ℝ)) hW.isClosed_compl
      isClosed_Icc (disjoint_left.mpr (fun t htW htI => htW (hIW htI))) (n := (⊤ : ℕ∞))
  have hφ : ContDiff ℝ ∞ (φ : ℝ → ℝ) := φ.contMDiff.contDiff
  obtain ⟨Z, hZopen, hWZ, hZzero⟩ := eventually_nhdsSet_iff_exists.mp hZero
  have hTSupportZ : tsupport (φ : ℝ → ℝ) ⊆ Zᶜ := by
    apply closure_minimal _ hZopen.isClosed_compl
    intro t ht htZ
    exact ht (hZzero t htZ)
  have hTSupportW : tsupport (φ : ℝ → ℝ) ⊆ W := by
    intro t ht
    by_contra htW
    exact hTSupportZ ht (hWZ htW)
  have hCompact : HasCompactSupport (φ : ℝ → ℝ) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (fun t ht =>
      ⟨(hTSupportW ht).2.1.le, (hTSupportW ht).2.2.le⟩)
  let w : ℝ → ℝ := fun t => φ t * arcSpeed γ t + (1 - φ t)
  have hw : ContDiff ℝ ∞ w := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    by_cases ht : t ∈ U
    · exact (hφ.contDiffAt.mul
        ((arcSpeed_contDiffOn_regularSet γ hγ).contDiffAt (hU.mem_nhds ht))).add
          (contDiffAt_const.sub hφ.contDiffAt)
    · have htS : t ∉ tsupport (φ : ℝ → ℝ) := fun h => ht (hTSupportW h).1
      have heq : w =ᶠ[𝓝 t] (fun _ => (1 : ℝ)) := by
        filter_upwards [(isClosed_tsupport (φ : ℝ → ℝ)).isOpen_compl.mem_nhds htS] with u hu
        have hφu : φ u = 0 := image_eq_zero_of_notMem_tsupport hu
        simp only [w, hφu, zero_mul, sub_zero, zero_add]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  have hpos : ∀ t, 0 < w t := by
    intro t
    by_cases ht : φ t = 0
    · simp [w, ht]
    · have hφpos : 0 < φ t := lt_of_le_of_ne (hRange t).1 (Ne.symm ht)
      have hreg : deriv γ t ≠ 0 := (hTSupportW (subset_tsupport _ ht)).1
      have hSpeed : 0 < arcSpeed γ t := norm_pos_iff.mpr hreg
      dsimp [w]
      linarith [mul_pos hφpos hSpeed, (hRange t).2]
  have hwCompact : HasCompactSupport (fun t => w t - 1) := by
    have heq : (fun t => w t - 1) = (φ : ℝ → ℝ) * (fun t => arcSpeed γ t - 1) := by
      funext t
      dsimp [w]
      ring
    rw [heq]
    exact hCompact.mul_right
  obtain ⟨V, hVopen, hIV, hVone⟩ := eventually_nhdsSet_iff_exists.mp hOne
  refine ⟨w, hw, hpos, hwCompact, V ∩ U, hVopen.inter hU,
    fun t ht => ⟨hIV ht, hregular t ht⟩, fun _ ht => ht.2, ?_⟩
  intro t ht
  dsimp [w]
  rw [hVone t ht.1]
  ring

/-- The selected speed is selected from a proved geometric construction,
not from an assumed normal-form or inverse certificate. -/
def extendedArcSpeed {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (hγ : ContDiff ℝ ∞ γ) (a b : ℝ) (hregular : ∀ t ∈ Icc a b, deriv γ t ≠ 0) : ℝ → ℝ :=
  Classical.choose (exists_positive_speed_near_regular_arc γ hγ a b hregular)

theorem extendedArcSpeed_spec {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (hγ : ContDiff ℝ ∞ γ) (a b : ℝ) (hregular : ∀ t ∈ Icc a b, deriv γ t ≠ 0) :
    ContDiff ℝ ∞ (extendedArcSpeed γ hγ a b hregular) ∧
      (∀ t, 0 < extendedArcSpeed γ hγ a b hregular t) ∧
      HasCompactSupport (fun t => extendedArcSpeed γ hγ a b hregular t - 1) ∧
      ∃ V : Set ℝ, IsOpen V ∧ Icc a b ⊆ V ∧
        (∀ t ∈ V, deriv γ t ≠ 0) ∧
        EqOn (extendedArcSpeed γ hγ a b hregular) (arcSpeed γ) V :=
  Classical.choose_spec (exists_positive_speed_near_regular_arc γ hγ a b hregular)

/-- Actual C∞ arclength clock with a genuine C∞ inverse. -/
def arcClock {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (hγ : ContDiff ℝ ∞ γ)
    (a b : ℝ) (hregular : ∀ t ∈ Icc a b, deriv γ t ≠ 0) : ℝ ≃ₘ[ℝ] ℝ :=
  speedClockDiffeomorph (extendedArcSpeed γ hγ a b hregular)
    (extendedArcSpeed_spec γ hγ a b hregular).1
    (extendedArcSpeed_spec γ hγ a b hregular).2.1
    (extendedArcSpeed_spec γ hγ a b hregular).2.2.1 a

@[simp] theorem arcClock_apply {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (hγ : ContDiff ℝ ∞ γ) (a b : ℝ) (hregular : ∀ t ∈ Icc a b, deriv γ t ≠ 0) (t : ℝ) :
    arcClock γ hγ a b hregular t = speedClock (extendedArcSpeed γ hγ a b hregular) a t := rfl

@[simp] theorem arcClock_base {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (hγ : ContDiff ℝ ∞ γ) (a b : ℝ) (hregular : ∀ t ∈ Icc a b, deriv γ t ≠ 0) :
    arcClock γ hγ a b hregular a = 0 := speedClock_base _ a

theorem arcClock_hasDerivAt {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (hγ : ContDiff ℝ ∞ γ) (a b : ℝ) (hregular : ∀ t ∈ Icc a b, deriv γ t ≠ 0) (t : ℝ) :
    HasDerivAt (arcClock γ hγ a b hregular : ℝ → ℝ)
      (extendedArcSpeed γ hγ a b hregular t) t :=
  speedClock_hasDerivAt _ (extendedArcSpeed_spec γ hγ a b hregular).1.continuous a t

theorem arcClock_deriv_pos {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (hγ : ContDiff ℝ ∞ γ) (a b : ℝ) (hregular : ∀ t ∈ Icc a b, deriv γ t ≠ 0) (t : ℝ) :
    0 < deriv (arcClock γ hγ a b hregular : ℝ → ℝ) t := by
  rw [(arcClock_hasDerivAt γ hγ a b hregular t).deriv]
  exact (extendedArcSpeed_spec γ hγ a b hregular).2.1 t

/-- Explicit Euclidean coordinate lift from the raw Pi-coordinate space. Its
norm is genuinely L2 rather than the Pi-space maximum norm. -/
def rawArcLift {n : ℕ} (γ : ℝ → Fin n → ℝ) : ℝ → EuclideanSpace ℝ (Fin n) :=
  fun t => (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n)).symm (γ t)

theorem rawArcLift_smooth {n : ℕ} (γ : ℝ → Fin n → ℝ) (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ (rawArcLift γ) :=
  (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n)).symm.contDiff.comp hγ

theorem rawArcLift_deriv {n : ℕ} (γ : ℝ → Fin n → ℝ) (hγ : ContDiff ℝ ∞ γ) (t : ℝ) :
    deriv (rawArcLift γ) t = (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n)).symm (deriv γ t) :=
  ((EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n)).symm.hasFDerivAt.comp_hasDerivAt t
    ((hγ.differentiable (by simp) t).hasDerivAt)).deriv

theorem rawArcLift_deriv_ne_zero {n : ℕ} (γ : ℝ → Fin n → ℝ) (hγ : ContDiff ℝ ∞ γ)
    (t : ℝ) (ht : deriv γ t ≠ 0) : deriv (rawArcLift γ) t ≠ 0 := by
  rw [rawArcLift_deriv γ hγ t]
  exact fun h => ht ((EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n)).symm.map_eq_zero_iff.mp h)

/-- The clock preserves source order globally. -/
theorem arcClock_strictMono {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (hγ : ContDiff ℝ ∞ γ) (a b : ℝ) (hregular : ∀ t ∈ Icc a b, deriv γ t ≠ 0) :
    StrictMono (arcClock γ hγ a b hregular : ℝ → ℝ) :=
  strictMono_of_deriv_pos (arcClock_deriv_pos γ hγ a b hregular)

/-- Exact true arclength increments throughout the compact source interval. -/
theorem arcClock_increment {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (hγ : ContDiff ℝ ∞ γ) (a b : ℝ) (hregular : ∀ t ∈ Icc a b, deriv γ t ≠ 0)
    (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    arcClock γ hγ a b hregular t - arcClock γ hγ a b hregular s =
      ∫ u in s..t, arcSpeed γ u := by
  rw [arcClock_apply, arcClock_apply, speedClock_sub _
    (extendedArcSpeed_spec γ hγ a b hregular).1.continuous]
  obtain ⟨V, _, hIV, _, hEq⟩ := (extendedArcSpeed_spec γ hγ a b hregular).2.2.2
  apply intervalIntegral.integral_congr
  intro u hu
  by_cases hst : s ≤ t
  · exact hEq (hIV (ordConnected_Icc.out hs ht (uIcc_of_le hst ▸ hu)))
  · exact hEq (hIV (ordConnected_Icc.out ht hs (uIcc_of_ge (le_of_not_ge hst) ▸ hu)))

/-- The actual upper endpoint is the true Euclidean arclength, not a rescaled
unit parameter interval. -/
theorem arcClock_endpoint {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (hγ : ContDiff ℝ ∞ γ) (a b : ℝ) (hab : a ≤ b)
    (hregular : ∀ t ∈ Icc a b, deriv γ t ≠ 0) :
    arcClock γ hγ a b hregular b = ∫ u in a..b, arcSpeed γ u := by
  simpa only [arcClock_base, sub_zero] using
    arcClock_increment γ hγ a b hregular a b ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩

theorem arcClock_length_pos {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (hγ : ContDiff ℝ ∞ γ) (a b : ℝ) (hab : a < b)
    (hregular : ∀ t ∈ Icc a b, deriv γ t ≠ 0) :
    0 < ∫ u in a..b, arcSpeed γ u := by
  rw [← arcClock_endpoint γ hγ a b hab.le hregular, ← arcClock_base γ hγ a b hregular]
  exact arcClock_strictMono γ hγ a b hregular hab

/-- The actual source interval maps onto its actual arclength interval. -/
theorem arcClock_image_interval {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (hγ : ContDiff ℝ ∞ γ) (a b : ℝ) (hab : a ≤ b)
    (hregular : ∀ t ∈ Icc a b, deriv γ t ≠ 0) :
    arcClock γ hγ a b hregular '' Icc a b = Icc 0 (∫ u in a..b, arcSpeed γ u) := by
  let C := arcClock γ hγ a b hregular
  have hC : StrictMono (C : ℝ → ℝ) := arcClock_strictMono γ hγ a b hregular
  have hCa : C a = 0 := arcClock_base γ hγ a b hregular
  have hCb : C b = ∫ u in a..b, arcSpeed γ u := arcClock_endpoint γ hγ a b hab hregular
  ext s
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨hCa ▸ hC.monotone ht.1, hCb ▸ hC.monotone ht.2⟩
  · intro hs
    refine ⟨C.symm s, ⟨?_, ?_⟩, C.apply_symm_apply s⟩
    · apply hC.le_iff_le.mp
      simpa only [hCa, C.apply_symm_apply] using hs.1
    · apply hC.le_iff_le.mp
      simpa only [hCb, C.apply_symm_apply] using hs.2

/-- The literal arclength-parametrized arc. -/
def normalizedArc {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (hγ : ContDiff ℝ ∞ γ) (a b : ℝ) (hregular : ∀ t ∈ Icc a b, deriv γ t ≠ 0) :
    ℝ → EuclideanSpace ℝ (Fin n) :=
  fun s => γ ((arcClock γ hγ a b hregular).symm s)

theorem normalizedArc_smooth {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (hγ : ContDiff ℝ ∞ γ) (a b : ℝ) (hregular : ∀ t ∈ Icc a b, deriv γ t ≠ 0) :
    ContDiff ℝ ∞ (normalizedArc γ hγ a b hregular) :=
  hγ.comp (arcClock γ hγ a b hregular).symm.contMDiff.contDiff

@[simp] theorem normalizedArc_clock {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (hγ : ContDiff ℝ ∞ γ) (a b : ℝ) (hregular : ∀ t ∈ Icc a b, deriv γ t ≠ 0) (t : ℝ) :
    normalizedArc γ hγ a b hregular (arcClock γ hγ a b hregular t) = γ t := by
  simp only [normalizedArc, Diffeomorph.symm_apply_apply]

theorem normalizedArc_hasDerivAt {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (hγ : ContDiff ℝ ∞ γ) (a b : ℝ) (hregular : ∀ t ∈ Icc a b, deriv γ t ≠ 0) (s : ℝ) :
    HasDerivAt (normalizedArc γ hγ a b hregular)
      ((extendedArcSpeed γ hγ a b hregular ((arcClock γ hγ a b hregular).symm s))⁻¹ •
        deriv γ ((arcClock γ hγ a b hregular).symm s)) s := by
  exact ((hγ.differentiable (by simp) _).hasDerivAt).scomp s
    (speedClockDiffeomorph_symm_hasDerivAt _
      (extendedArcSpeed_spec γ hγ a b hregular).1
      (extendedArcSpeed_spec γ hγ a b hregular).2.1
      (extendedArcSpeed_spec γ hγ a b hregular).2.2.1 a s)

/-- Actual unit Euclidean speed holds throughout the actual image of an open
source neighborhood of the entire compact source interval. -/
theorem normalizedArc_unit_speed_near_interval {n : ℕ}
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (hγ : ContDiff ℝ ∞ γ) (a b : ℝ)
    (hregular : ∀ t ∈ Icc a b, deriv γ t ≠ 0) :
    ∃ V : Set ℝ, IsOpen V ∧ Icc a b ⊆ V ∧
      EqOn (extendedArcSpeed γ hγ a b hregular) (arcSpeed γ) V ∧
      IsOpen (arcClock γ hγ a b hregular '' V) ∧
      ∀ s ∈ arcClock γ hγ a b hregular '' V,
        ‖deriv (normalizedArc γ hγ a b hregular) s‖ = 1 := by
  obtain ⟨V, hV, hIV, hReg, hEq⟩ := (extendedArcSpeed_spec γ hγ a b hregular).2.2.2
  refine ⟨V, hV, hIV, hEq, (arcClock γ hγ a b hregular).toHomeomorph.isOpenMap V hV, ?_⟩
  rintro s ⟨t, ht, rfl⟩
  rw [(normalizedArc_hasDerivAt γ hγ a b hregular _).deriv]
  simp only [Diffeomorph.symm_apply_apply, norm_smul]
  rw [hEq ht, arcSpeed, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hReg t ht))

/-- Unit Euclidean speed on the full actual arclength interval. -/
theorem normalizedArc_unit_speed_on_interval {n : ℕ}
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (hγ : ContDiff ℝ ∞ γ) (a b : ℝ) (hab : a ≤ b)
    (hregular : ∀ t ∈ Icc a b, deriv γ t ≠ 0) (s : ℝ)
    (hs : s ∈ Icc 0 (∫ u in a..b, arcSpeed γ u)) :
    ‖deriv (normalizedArc γ hγ a b hregular) s‖ = 1 := by
  obtain ⟨V, _, hIV, _, _, hUnit⟩ := normalizedArc_unit_speed_near_interval γ hγ a b hregular
  apply hUnit s
  rw [← arcClock_image_interval γ hγ a b hab hregular] at hs
  exact image_mono hIV hs

/-- Source change of variables gives the actual Euclidean speed multiplier
on any actual open set where the two actual arcs agree. -/
theorem arcSpeed_changeOfParameter {n : ℕ}
    (γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin n)) (hγ₁ : ContDiff ℝ ∞ γ₁)
    (hγ₂ : ContDiff ℝ ∞ γ₂) (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (U : Set ℝ) (hU : IsOpen U) (hEq : EqOn γ₂ (fun t => γ₁ (ρ t)) U)
    (t : ℝ) (ht : t ∈ U) (hpos : 0 < deriv ρ t) :
    arcSpeed γ₂ t = deriv ρ t * arcSpeed γ₁ (ρ t) := by
  have hEvent : γ₂ =ᶠ[𝓝 t] (fun u => γ₁ (ρ u)) := eventually_of_mem (hU.mem_nhds ht) hEq
  have hDeriv : HasDerivAt (fun u => γ₁ (ρ u)) (deriv ρ t • deriv γ₁ (ρ t)) t :=
    ((hγ₁.differentiable (by simp) _).hasDerivAt).scomp t
      ((hρ.differentiable (by simp) t).hasDerivAt)
  have hActual := hDeriv.congr_of_eventuallyEq hEvent
  have hVelocity := ((hγ₂.differentiable (by simp) t).hasDerivAt).unique hActual
  rw [arcSpeed, hVelocity, norm_smul,
    Real.norm_of_nonneg hpos.le]
  rfl

/-- True-speed clocks for orientation-preserving reparametrizations have
identical actual increments. This is derived from the actual chain rule and
zero derivative on the actual open connected seam domain. -/
theorem speedClock_changeOfParameter_increment {n : ℕ}
    (γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin n)) (hγ₁ : ContDiff ℝ ∞ γ₁)
    (hγ₂ : ContDiff ℝ ∞ γ₂) (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (w₁ w₂ : ℝ → ℝ) (hw₁ : Continuous w₁) (hw₂ : Continuous w₂) (a₁ a₂ : ℝ)
    (U : Set ℝ) (hU : IsOpen U) (hConnected : IsPreconnected U)
    (hEq : EqOn γ₂ (fun t => γ₁ (ρ t)) U)
    (hpos : ∀ t ∈ U, 0 < deriv ρ t)
    (hSpeed₁ : ∀ t ∈ U, w₁ (ρ t) = arcSpeed γ₁ (ρ t))
    (hSpeed₂ : EqOn w₂ (arcSpeed γ₂) U)
    (t₀ : ℝ) (ht₀ : t₀ ∈ U) (t : ℝ) (ht : t ∈ U) :
    speedClock w₂ a₂ t - speedClock w₂ a₂ t₀ =
      speedClock w₁ a₁ (ρ t) - speedClock w₁ a₁ (ρ t₀) := by
  let F : ℝ → ℝ := fun u => speedClock w₂ a₂ u - speedClock w₂ a₂ t₀
  let G : ℝ → ℝ := fun u => speedClock w₁ a₁ (ρ u) - speedClock w₁ a₁ (ρ t₀)
  have hF : ∀ u, HasDerivAt F (w₂ u) u := fun u =>
    (speedClock_hasDerivAt w₂ hw₂ a₂ u).sub_const _
  have hG : ∀ u, HasDerivAt G (w₁ (ρ u) * deriv ρ u) u := fun u =>
    ((speedClock_hasDerivAt w₁ hw₁ a₁ (ρ u)).comp u
      ((hρ.differentiable (by simp) u).hasDerivAt)).sub_const _
  have hDeriv : EqOn (deriv F) (deriv G) U := by
    intro u hu
    rw [(hF u).deriv, (hG u).deriv, hSpeed₂ hu, hSpeed₁ u hu,
      arcSpeed_changeOfParameter γ₁ γ₂ hγ₁ hγ₂ ρ hρ U hU hEq u hu (hpos u hu)]
    ring
  exact hU.eqOn_of_deriv_eq hConnected
    (fun u _ => (hF u).differentiableAt.differentiableWithinAt)
    (fun u _ => (hG u).differentiableAt.differentiableWithinAt)
    hDeriv ht₀ (by dsimp [F, G]; simp) ht

/-- The actual constructed arc clocks inherit the proved seam increment law. -/
theorem arcClock_changeOfParameter_increment {n : ℕ}
    (γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin n)) (hγ₁ : ContDiff ℝ ∞ γ₁)
    (hγ₂ : ContDiff ℝ ∞ γ₂) (a₁ b₁ a₂ b₂ : ℝ)
    (hreg₁ : ∀ t ∈ Icc a₁ b₁, deriv γ₁ t ≠ 0)
    (hreg₂ : ∀ t ∈ Icc a₂ b₂, deriv γ₂ t ≠ 0)
    (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (U : Set ℝ) (hU : IsOpen U) (hConnected : IsPreconnected U)
    (hEq : EqOn γ₂ (fun t => γ₁ (ρ t)) U)
    (hpos : ∀ t ∈ U, 0 < deriv ρ t)
    (hSpeed₁ : ∀ t ∈ U, extendedArcSpeed γ₁ hγ₁ a₁ b₁ hreg₁ (ρ t) = arcSpeed γ₁ (ρ t))
    (hSpeed₂ : EqOn (extendedArcSpeed γ₂ hγ₂ a₂ b₂ hreg₂) (arcSpeed γ₂) U)
    (t₀ : ℝ) (ht₀ : t₀ ∈ U) (t : ℝ) (ht : t ∈ U) :
    arcClock γ₂ hγ₂ a₂ b₂ hreg₂ t - arcClock γ₂ hγ₂ a₂ b₂ hreg₂ t₀ =
      arcClock γ₁ hγ₁ a₁ b₁ hreg₁ (ρ t) - arcClock γ₁ hγ₁ a₁ b₁ hreg₁ (ρ t₀) :=
  speedClock_changeOfParameter_increment γ₁ γ₂ hγ₁ hγ₂ ρ hρ _ _
    (extendedArcSpeed_spec γ₁ hγ₁ a₁ b₁ hreg₁).1.continuous
    (extendedArcSpeed_spec γ₂ hγ₂ a₂ b₂ hreg₂).1.continuous
    a₁ a₂ U hU hConnected hEq hpos hSpeed₁ hSpeed₂ t₀ ht₀ t ht

/-- Normalized arcs agree after the actual clock translation determined by
one source point. No target seam equality is assumed. -/
theorem normalizedArc_changeOfParameter {n : ℕ}
    (γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin n)) (hγ₁ : ContDiff ℝ ∞ γ₁)
    (hγ₂ : ContDiff ℝ ∞ γ₂) (a₁ b₁ a₂ b₂ : ℝ)
    (hreg₁ : ∀ t ∈ Icc a₁ b₁, deriv γ₁ t ≠ 0)
    (hreg₂ : ∀ t ∈ Icc a₂ b₂, deriv γ₂ t ≠ 0)
    (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (U : Set ℝ) (hU : IsOpen U) (hConnected : IsPreconnected U)
    (hEq : EqOn γ₂ (fun t => γ₁ (ρ t)) U)
    (hpos : ∀ t ∈ U, 0 < deriv ρ t)
    (hSpeed₁ : ∀ t ∈ U, extendedArcSpeed γ₁ hγ₁ a₁ b₁ hreg₁ (ρ t) = arcSpeed γ₁ (ρ t))
    (hSpeed₂ : EqOn (extendedArcSpeed γ₂ hγ₂ a₂ b₂ hreg₂) (arcSpeed γ₂) U)
    (t₀ : ℝ) (ht₀ : t₀ ∈ U) (t : ℝ) (ht : t ∈ U) :
    normalizedArc γ₂ hγ₂ a₂ b₂ hreg₂ (arcClock γ₂ hγ₂ a₂ b₂ hreg₂ t) =
      normalizedArc γ₁ hγ₁ a₁ b₁ hreg₁
        (arcClock γ₂ hγ₂ a₂ b₂ hreg₂ t - arcClock γ₂ hγ₂ a₂ b₂ hreg₂ t₀ +
          arcClock γ₁ hγ₁ a₁ b₁ hreg₁ (ρ t₀)) := by
  have hClock := arcClock_changeOfParameter_increment γ₁ γ₂ hγ₁ hγ₂ a₁ b₁ a₂ b₂
    hreg₁ hreg₂ ρ hρ U hU hConnected hEq hpos hSpeed₁ hSpeed₂ t₀ ht₀ t ht
  have hTranslate : arcClock γ₂ hγ₂ a₂ b₂ hreg₂ t - arcClock γ₂ hγ₂ a₂ b₂ hreg₂ t₀ +
      arcClock γ₁ hγ₁ a₁ b₁ hreg₁ (ρ t₀) = arcClock γ₁ hγ₁ a₁ b₁ hreg₁ (ρ t) := by
    linarith
  rw [hTranslate, normalizedArc_clock, normalizedArc_clock]
  exact hEq ht

/-- Literal local source agreement and positive source derivative suffice to
produce a genuine open normalized-arc seam neighborhood. True-speed equality
is obtained from the proved extension neighborhoods, not assumed here. -/
theorem exists_normalizedArc_seam_neighborhood {n : ℕ}
    (γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin n)) (hγ₁ : ContDiff ℝ ∞ γ₁)
    (hγ₂ : ContDiff ℝ ∞ γ₂) (a₁ b₁ a₂ b₂ : ℝ)
    (hreg₁ : ∀ t ∈ Icc a₁ b₁, deriv γ₁ t ≠ 0)
    (hreg₂ : ∀ t ∈ Icc a₂ b₂, deriv γ₂ t ≠ 0)
    (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) (t₀ : ℝ)
    (ht₀ : t₀ ∈ Icc a₂ b₂) (hρt₀ : ρ t₀ ∈ Icc a₁ b₁)
    (hpos : 0 < deriv ρ t₀)
    (hEq : γ₂ =ᶠ[𝓝 t₀] (fun t => γ₁ (ρ t))) :
    ∃ U : Set ℝ, IsOpen U ∧ t₀ ∈ U ∧ ∀ t ∈ U,
      normalizedArc γ₂ hγ₂ a₂ b₂ hreg₂ (arcClock γ₂ hγ₂ a₂ b₂ hreg₂ t) =
        normalizedArc γ₁ hγ₁ a₁ b₁ hreg₁
          (arcClock γ₂ hγ₂ a₂ b₂ hreg₂ t - arcClock γ₂ hγ₂ a₂ b₂ hreg₂ t₀ +
            arcClock γ₁ hγ₁ a₁ b₁ hreg₁ (ρ t₀)) := by
  obtain ⟨V₁, hV₁, hIV₁, _, hSpeed₁⟩ := (extendedArcSpeed_spec γ₁ hγ₁ a₁ b₁ hreg₁).2.2.2
  obtain ⟨V₂, hV₂, hIV₂, _, hSpeed₂⟩ := (extendedArcSpeed_spec γ₂ hγ₂ a₂ b₂ hreg₂).2.2.2
  have hρV₁ : ∀ᶠ t in 𝓝 t₀, ρ t ∈ V₁ :=
    hρ.continuous.continuousAt.preimage_mem_nhds (hV₁.mem_nhds (hIV₁ hρt₀))
  have hV₂Event : ∀ᶠ t in 𝓝 t₀, t ∈ V₂ := hV₂.mem_nhds (hIV₂ ht₀)
  have hposEvent : ∀ᶠ t in 𝓝 t₀, 0 < deriv ρ t :=
    (contDiff_infty_iff_deriv.mp hρ).2.continuous.continuousAt.preimage_mem_nhds
      (isOpen_Ioi.mem_nhds hpos)
  have hAll : ∀ᶠ t in 𝓝 t₀, γ₂ t = γ₁ (ρ t) ∧ 0 < deriv ρ t ∧ ρ t ∈ V₁ ∧ t ∈ V₂ := by
    filter_upwards [hEq, hposEvent, hρV₁, hV₂Event] with t hEq hpos hV₁ hV₂
    exact ⟨hEq, hpos, hV₁, hV₂⟩
  obtain ⟨ε, hε, hBall⟩ := Metric.eventually_nhds_iff.mp hAll
  let U := Metric.ball t₀ ε
  have hU₀ : t₀ ∈ U := Metric.mem_ball_self hε
  have hUAll : ∀ t ∈ U, γ₂ t = γ₁ (ρ t) ∧ 0 < deriv ρ t ∧ ρ t ∈ V₁ ∧ t ∈ V₂ := by
    intro t ht
    exact hBall (by simpa only [U, Metric.mem_ball, dist_comm] using ht)
  refine ⟨U, Metric.isOpen_ball, hU₀, fun t ht => ?_⟩
  exact normalizedArc_changeOfParameter γ₁ γ₂ hγ₁ hγ₂ a₁ b₁ a₂ b₂ hreg₁ hreg₂ ρ hρ
    U Metric.isOpen_ball (convex_ball t₀ ε).isPreconnected
    (fun _ hu => (hUAll _ hu).1) (fun _ hu => (hUAll _ hu).2.1)
    (fun _ hu => hSpeed₁ (hUAll _ hu).2.2.1) (fun _ hu => hSpeed₂ (hUAll _ hu).2.2.2)
    t₀ hU₀ t ht

/-- The actual selected clock is smooth in ordinary real calculus. -/
theorem arcClock_smooth {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (hγ : ContDiff ℝ ∞ γ) (a b : ℝ) (hregular : ∀ t ∈ Icc a b, deriv γ t ≠ 0) :
    ContDiff ℝ ∞ (arcClock γ hγ a b hregular : ℝ → ℝ) :=
  (arcClock γ hγ a b hregular).contMDiff.contDiff

/-- Ordinary-calculus smoothness of the genuine selected inverse. -/
theorem arcClock_symm_smooth {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (hγ : ContDiff ℝ ∞ γ) (a b : ℝ) (hregular : ∀ t ∈ Icc a b, deriv γ t ≠ 0) :
    ContDiff ℝ ∞ ((arcClock γ hγ a b hregular).symm : ℝ → ℝ) :=
  (arcClock γ hγ a b hregular).symm.contMDiff.contDiff

/-- Explicit reciprocal derivative for the actual selected inverse. -/
theorem arcClock_symm_hasDerivAt {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (hγ : ContDiff ℝ ∞ γ) (a b : ℝ) (hregular : ∀ t ∈ Icc a b, deriv γ t ≠ 0) (s : ℝ) :
    HasDerivAt ((arcClock γ hγ a b hregular).symm : ℝ → ℝ)
      (extendedArcSpeed γ hγ a b hregular ((arcClock γ hγ a b hregular).symm s))⁻¹ s :=
  speedClockDiffeomorph_symm_hasDerivAt _ (extendedArcSpeed_spec γ hγ a b hregular).1
    (extendedArcSpeed_spec γ hγ a b hregular).2.1
    (extendedArcSpeed_spec γ hγ a b hregular).2.2.1 a s

theorem arcClock_symm_deriv_pos {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (hγ : ContDiff ℝ ∞ γ) (a b : ℝ) (hregular : ∀ t ∈ Icc a b, deriv γ t ≠ 0) (s : ℝ) :
    0 < deriv ((arcClock γ hγ a b hregular).symm : ℝ → ℝ) s := by
  rw [(arcClock_symm_hasDerivAt γ hγ a b hregular s).deriv]
  exact inv_pos.mpr ((extendedArcSpeed_spec γ hγ a b hregular).2.1 _)

@[simp] theorem normalizedArc_base {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (hγ : ContDiff ℝ ∞ γ) (a b : ℝ) (hregular : ∀ t ∈ Icc a b, deriv γ t ≠ 0) :
    normalizedArc γ hγ a b hregular 0 = γ a := by
  rw [← arcClock_base γ hγ a b hregular, normalizedArc_clock]

theorem normalizedArc_endpoint {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (hγ : ContDiff ℝ ∞ γ) (a b : ℝ) (hab : a ≤ b)
    (hregular : ∀ t ∈ Icc a b, deriv γ t ≠ 0) :
    normalizedArc γ hγ a b hregular (∫ u in a..b, arcSpeed γ u) = γ b := by
  rw [← arcClock_endpoint γ hγ a b hab hregular, normalizedArc_clock]

end KnotHolonomy.Geometry.RegularArcClock