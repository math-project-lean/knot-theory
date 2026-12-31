import KnotHolonomy.ProofExecution20261018.Task0302CollaredPhaseHomotopy
import KnotHolonomy.ProofExecution20261018.Task0302SmallWidthParallelGauss

/-!
# Uniform actual small-width phase families avoid the whole inverse Bowl

The family uses the original expanded width, original expanded clock and
original beta/phase coefficients. At zero width it is the actual graph core;
at the normalized raw phase and graph height one it is exactly the original
inverse band. A compact tube argument gives a single positive width bound
for every circle phase, graph height and port time on each genuine compact
middle interval. The avoided set is the whole original Bowl after the actual
supported inverse, not a height approximation or a selected collar.

Endpoint collars and the winding-to-Gauss calculation are separate suppliers.
This file does not assert the original diagonal value or a finite fibre.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.UniformPhaseBowlAvoidance

open KnotHolonomy.Geometry KnotHolonomy.Family
open SmoothTwistBox DoubleTwistCrossingIndex DoubleTwistLayout
open DoubleTwistSeifertBandLocalGeometry DoubleTwistSeifertPositiveBandPreparation
open DoubleTwistSeifertNegativeBowl DoubleTwistSeifertPositivePortMotion
open SeifertPositiveSurfaceSpine
open BowlSlitBinding ActualFoldStraightening ReferenceGraphRibbon
open ActualPhaseWinding ActualBandTransverseFrame CollaredPhaseHomotopy
open ActualBandParallelStrip ActualParallelLoops SmallWidthParallelGauss

local notation "R3" => Fin 3 → ℝ

variable (m : ℕ) (hm : 0 < m)

/-- The exact vertical transverse coefficients of the original inverse band. -/
def rawCoefficients (s : ℝ) : ℂ :=
  ⟨Real.cos (fullPhase m s), splitBeta m hm s * Real.sin (fullPhase m s)⟩

theorem rawCoefficients_ne_zero (s : ℝ) : rawCoefficients m hm s ≠ 0 := by
  intro he
  have hc := congrArg Complex.re he
  have hs := congrArg Complex.im he
  change Real.cos (fullPhase m s) = 0 at hc
  change splitBeta m hm s * Real.sin (fullPhase m s) = 0 at hs
  rw [splitBeta_eq_one_of_cos_zero m hm s hc, one_mul] at hs
  have h := Real.sin_sq_add_cos_sq (fullPhase m s)
  rw [hs, hc] at h
  norm_num at h

theorem rawCoefficients_continuous : Continuous (rawCoefficients m hm) := by
  have hc := (actualPhase_smooth m).cos.continuous
  have hs := (actualPhase_smooth m).sin.continuous
  have hb := (splitBeta_smooth m hm).continuous
  have h : Continuous (fun s : ℝ => ((Real.cos (fullPhase m s) : ℝ) : ℂ) +
      ((splitBeta m hm s * Real.sin (fullPhase m s) : ℝ) : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp hc).add
    ((Complex.continuous_ofReal.comp (hb.mul hs)).mul continuous_const)
  convert h using 1
  funext s
  apply Complex.ext <;> simp only [rawCoefficients, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im,
    Complex.mul_im, mul_zero, sub_zero, add_zero, zero_add, mul_one]

/-- The original finite-clock raw coefficients normalized into the circle. -/
def rawPhase : C(ℝ, Circle) where
  toFun s := ⟨‖rawCoefficients m hm s‖⁻¹ • rawCoefficients m hm s, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (rawCoefficients_ne_zero m hm s))]⟩
  continuous_toFun :=
    (((rawCoefficients_continuous m hm).norm.inv₀ (fun s =>
      norm_ne_zero_iff.mpr (rawCoefficients_ne_zero m hm s))).smul
        (rawCoefficients_continuous m hm)).subtype_mk _

theorem rawPhase_coe (s : ℝ) :
    (rawPhase m hm s : ℂ) = ‖rawCoefficients m hm s‖⁻¹ • rawCoefficients m hm s := rfl

theorem norm_mul_rawPhase_re (s : ℝ) :
    ‖rawCoefficients m hm s‖ * (rawPhase m hm s : ℂ).re = Real.cos (fullPhase m s) := by
  rw [rawPhase_coe, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  change ‖rawCoefficients m hm s‖ *
    (‖rawCoefficients m hm s‖⁻¹ * Real.cos (fullPhase m s)) = _
  rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (rawCoefficients_ne_zero m hm s)), one_mul]

theorem norm_mul_rawPhase_im (s : ℝ) :
    ‖rawCoefficients m hm s‖ * (rawPhase m hm s : ℂ).im =
      splitBeta m hm s * Real.sin (fullPhase m s) := by
  rw [rawPhase_coe, Complex.real_smul, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  change ‖rawCoefficients m hm s‖ *
    (‖rawCoefficients m hm s‖⁻¹ * (splitBeta m hm s * Real.sin (fullPhase m s))) = _
  rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (rawCoefficients_ne_zero m hm s)), one_mul]

def phaseAmplitude (t : unitInterval) (y : ℝ) : ℝ :=
  (expandedWidth m hm t y : ℝ) * ‖rawCoefficients m hm (expandedClock m hm t y)‖

theorem phaseAmplitude_joint_continuous :
    Continuous (fun q : unitInterval × ℝ => phaseAmplitude m hm q.1 q.2) :=
  (continuous_subtype_val.comp (expandedWidth_joint_continuous m hm)).mul
    (((rawCoefficients_continuous m hm).comp (expandedClock_joint_continuous m hm)).norm)

theorem phaseAmplitude_zero (t : unitInterval) : phaseAmplitude m hm t 0 = 0 := by
  simp [phaseAmplitude, expandedWidth_zero, zeroWidth]

/-- All possible circle phases at the exact original finite width/clock.
Graph height is varied independently; the first physical band remains Fin.rev 0. -/
def phaseBand (κ : ℝ) (z : Circle) (t : unitInterval) (y : ℝ) : R3 :=
  ![physicalTranslation m (Fin.rev (0 : Fin 2)) 0 + expandedClock m hm t y,
    physicalTranslation m (Fin.rev (0 : Fin 2)) 1 + phaseAmplitude m hm t y * (z : ℂ).re,
    κ * positiveHeight m hm (expandedClock m hm t y) + phaseAmplitude m hm t y * (z : ℂ).im]

theorem phaseBand_joint_continuous :
    Continuous (fun q : ℝ × Circle × unitInterval × ℝ =>
      phaseBand m hm q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  have hty : Continuous (fun q : ℝ × Circle × unitInterval × ℝ =>
      (q.2.2.1, q.2.2.2)) := by fun_prop
  have hr := (expandedClock_joint_continuous m hm).comp hty
  have hA := (phaseAmplitude_joint_continuous m hm).comp hty
  have hz : Continuous (fun q : ℝ × Circle × unitInterval × ℝ => (q.2.1 : ℂ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const.add hr
  · exact continuous_const.add (hA.mul (Complex.continuous_re.comp hz))
  · exact (continuous_fst.mul ((positiveHeight_smooth m hm).continuous.comp hr)).add
      (hA.mul (Complex.continuous_im.comp hz))

theorem phaseBand_zero (κ : ℝ) (z : Circle) (t : unitInterval) :
    phaseBand m hm κ z t 0 = graphRibbon m hm κ ((t : ℝ), 0) := by
  have hx := graphClock_center_actual m hm (t : ℝ)
  change graphClock m hm ((t : ℝ), 0) = trimmedClock m hm t at hx
  have hy := originalZeroSlitStrip_formula m hm (t : ℝ) 0
    (by simpa using (collarHalfWidth_pos m hm).le.trans (collarHalfWidth_le_slit m hm))
  ext i
  fin_cases i
  · change physicalTranslation m (Fin.rev (0 : Fin 2)) 0 + expandedClock m hm t 0 =
      originalZeroSlitStrip m hm ((t : ℝ), 0) 0
    rw [expandedClock_zero, ← hx]
    simp only [graphClock]
    ring
  · change physicalTranslation m (Fin.rev (0 : Fin 2)) 1 +
      phaseAmplitude m hm t 0 * (z : ℂ).re = originalZeroSlitStrip m hm ((t : ℝ), 0) 1
    rw [phaseAmplitude_zero, zero_mul, add_zero, hy]
    norm_num [physicalTranslation]
  · change κ * positiveHeight m hm (expandedClock m hm t 0) +
      phaseAmplitude m hm t 0 * (z : ℂ).im =
        κ * positiveHeight m hm (graphClock m hm ((t : ℝ), 0))
    rw [phaseAmplitude_zero, zero_mul, add_zero, expandedClock_zero, hx]

/-- At its own normalized raw phase this family is exactly the actual
inverse original band, not just its derivative or an asymptotic model. -/
theorem phaseBand_rawPhase_eq_inverseBandCurve (t : unitInterval) (y : ℝ) :
    phaseBand m hm 1 (rawPhase m hm (expandedClock m hm t y)) t y =
      inverseBandCurve m hm t y := by
  rw [inverseBandCurve_formula]
  ext i
  fin_cases i
  · rfl
  · change _ + ((expandedWidth m hm t y : ℝ) * ‖rawCoefficients m hm (expandedClock m hm t y)‖) *
      (rawPhase m hm (expandedClock m hm t y) : ℂ).re = _
    rw [mul_assoc, norm_mul_rawPhase_re]
    rfl
  · change 1 * _ + ((expandedWidth m hm t y : ℝ) * ‖rawCoefficients m hm (expandedClock m hm t y)‖) *
      (rawPhase m hm (expandedClock m hm t y) : ℂ).im = _
    rw [one_mul, mul_assoc, norm_mul_rawPhase_im]
    rfl

/-- A compact parameter set and a closed avoided set yield a uniform real
width. Actual geometry is supplied in the specialization below. -/
theorem exists_uniform_width_of_compact {K Y : Type*}
    [TopologicalSpace K] [TopologicalSpace Y]
    (S : Set K) (hS : IsCompact S) (B : Set Y) (hB : IsClosed B)
    (F : K × ℝ → Y) (hF : Continuous F) (hzero : ∀ k ∈ S, F (k, 0) ∉ B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (k : K) (y : ℝ), k ∈ S → |y| < ε → F (k, y) ∉ B := by
  let V : Set (K × ℝ) := F ⁻¹' Bᶜ
  have hV : IsOpen V := hB.isOpen_compl.preimage hF
  have hSV : S ×ˢ ({0} : Set ℝ) ⊆ V := by
    rintro ⟨k, y⟩ ⟨hk, hy⟩
    have hy0 : y = 0 := mem_singleton_iff.mp hy
    subst y
    exact hzero k hk
  rcases generalized_tube_lemma hS isCompact_singleton hV hSV with
    ⟨u, v, _, hv, hSu, h0v, huv⟩
  have hv0 : (0 : ℝ) ∈ v := h0v (by simp)
  rcases Metric.mem_nhds_iff.mp (hv.mem_nhds hv0) with ⟨ε, hε, hball⟩
  refine ⟨ε, hε, ?_⟩
  intro k y hk hy
  apply huv
  refine ⟨hSu hk, hball ?_⟩
  simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hy

private abbrev Parameters := unitInterval × unitInterval × Circle × unitInterval

private def middleParameters (a : ℝ) : Set Parameters :=
  {q | a ≤ (q.2.2.2 : ℝ) ∧ (q.2.2.2 : ℝ) ≤ 1 - a}

private theorem middleParameters_isCompact (a : ℝ) : IsCompact (middleParameters a) := by
  have ht : Continuous (fun q : Parameters => (q.2.2.2 : ℝ)) := by fun_prop
  exact ((isClosed_le continuous_const ht).inter
    (isClosed_le ht continuous_const)).isCompact

private def forwardPhaseBand (q : Parameters × ℝ) : R3 :=
  positivePortMap m hm ((q.1.2.1 : ℝ),
    phaseBand m hm (q.1.1 : ℝ) q.1.2.2.1 q.1.2.2.2 q.2)

private theorem forwardPhaseBand_continuous : Continuous (forwardPhaseBand m hm) := by
  have hf : Continuous (fun q : Parameters × ℝ =>
      ((q.1.1 : ℝ), q.1.2.2.1, q.1.2.2.2, q.2)) := by fun_prop
  have ht : Continuous (fun q : Parameters × ℝ => (q.1.2.1 : ℝ)) := by fun_prop
  have hp := (phaseBand_joint_continuous m hm).comp hf
  have hpair := ht.prodMk hp
  apply continuous_pi
  intro i
  have hcoordinate := (contDiff_pi.mp (positivePort_joint_smooth m hm) i).continuous
  simpa only [forwardPhaseBand, Function.comp_def] using hcoordinate.comp hpair

theorem forward_not_mem_bowl_iff (τ : ℝ) (p : R3) :
    positivePortMap m hm (τ, p) ∉ negativeBowlSet m hm ↔
      p ∉ (fun x => positivePortInverse m hm (τ, x)) '' negativeBowlSet m hm := by
  constructor
  · rintro h ⟨x, hx, he⟩
    apply h
    rw [← he, positivePort_inverse_right]
    exact hx
  · intro h hp
    exact h ⟨positivePortMap m hm (τ, p), hp, positivePort_inverse_left m hm τ p⟩

/-- One actual positive width bound works on the compact middle for EVERY
circle phase, graph height κ∈[0,1], and supported port time τ∈[0,1]. -/
theorem exists_uniform_phaseBand_avoids_inverseBowl (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (κ τ : unitInterval) (z : Circle) (t : unitInterval) (y : ℝ),
      a ≤ (t : ℝ) → (t : ℝ) ≤ 1 - a → |y| < ε →
        phaseBand m hm (κ : ℝ) z t y ∉
          (fun p => positivePortInverse m hm ((τ : ℝ), p)) '' negativeBowlSet m hm := by
  have hzero : ∀ q ∈ middleParameters a, forwardPhaseBand m hm (q, 0) ∉ negativeBowlSet m hm := by
    intro q hq
    apply (forward_not_mem_bowl_iff m hm (q.2.1 : ℝ) _).mpr
    rw [phaseBand_zero]
    intro hb
    have he := (graphRibbon_mem_inverseBowl_iff m hm (q.1 : ℝ) (q.2.1 : ℝ)
      (q.2.2.2 : ℝ) 0 q.1.property.1 q.2.2.2.property
      (by simpa using (collarHalfWidth_pos m hm).le)).mp hb
    rcases he with he | he
    · exact (ne_of_gt (ha.1.trans_le hq.1)) he
    · have hlt : (q.2.2.2 : ℝ) < 1 := lt_of_le_of_lt hq.2 (by linarith [ha.1])
      exact (ne_of_lt hlt) he
  rcases exists_uniform_width_of_compact (middleParameters a) (middleParameters_isCompact a)
    (negativeBowlSet m hm) (negativeBowlSet_isClosed m hm)
    (forwardPhaseBand m hm) (forwardPhaseBand_continuous m hm) hzero with ⟨ε, hε, hεall⟩
  refine ⟨ε, hε, ?_⟩
  intro κ τ z t y hta htb hy
  apply (forward_not_mem_bowl_iff m hm (τ : ℝ) _).mp
  exact hεall (κ, τ, z, t) y ⟨hta, htb⟩ hy

/-- The uniform bound produces an actual positive PhysicalWidth; hence the
existing original-class small-width consumer applies to this same choice. -/
theorem exists_actual_positive_width_avoiding_inverseBowl
    (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ y : PhysicalWidth m hm, 0 < (y : ℝ) ∧ y ≠ zeroPhysicalWidth m hm ∧
      ∀ (κ τ : unitInterval) (z : Circle) (t : unitInterval),
        a ≤ (t : ℝ) → (t : ℝ) ≤ 1 - a →
        phaseBand m hm (κ : ℝ) z t (y : ℝ) ∉
          (fun p => positivePortInverse m hm ((τ : ℝ), p)) '' negativeBowlSet m hm := by
  rcases exists_uniform_phaseBand_avoids_inverseBowl m hm a ha with ⟨ε, hε, havoid⟩
  let y := smallPositiveWidth m hm ε hε
  have hy := smallPositiveWidth_pos_lt m hm ε hε
  refine ⟨y, hy.1, smallPositiveWidth_ne_zero m hm ε hε, ?_⟩
  intro κ τ z t hta htb
  apply havoid κ τ z t (y : ℝ) hta htb
  change |(smallPositiveWidth m hm ε hε : ℝ)| < ε
  rw [abs_of_pos hy.1]
  exact hy.2

/-- The actual width may also be chosen below any prescribed positive
bound, allowing the independently supplied common cap collar to be retained. -/
theorem exists_actual_positive_width_lt_avoiding_inverseBowl
    (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) (η : ℝ) (hη : 0 < η) :
    ∃ y : PhysicalWidth m hm, 0 < (y : ℝ) ∧ (y : ℝ) < η ∧
      y ≠ zeroPhysicalWidth m hm ∧
      ∀ (κ τ : unitInterval) (z : Circle) (t : unitInterval),
        a ≤ (t : ℝ) → (t : ℝ) ≤ 1 - a →
        phaseBand m hm (κ : ℝ) z t (y : ℝ) ∉
          (fun p => positivePortInverse m hm ((τ : ℝ), p)) '' negativeBowlSet m hm := by
  rcases exists_uniform_phaseBand_avoids_inverseBowl m hm a ha with ⟨ε, hε, havoid⟩
  have hmin : 0 < min ε η := lt_min hε hη
  let y := smallPositiveWidth m hm (min ε η) hmin
  have hy := smallPositiveWidth_pos_lt m hm (min ε η) hmin
  refine ⟨y, hy.1, hy.2.trans_le (min_le_right _ _),
    smallPositiveWidth_ne_zero m hm (min ε η) hmin, ?_⟩
  intro κ τ z t hta htb
  apply havoid κ τ z t (y : ℝ) hta htb
  change |(smallPositiveWidth m hm (min ε η) hmin : ℝ)| < ε
  rw [abs_of_pos hy.1]
  exact hy.2.trans_le (min_le_left _ _)

end KnotHolonomy.ProofExecution20261018.Task0302.UniformPhaseBowlAvoidance
