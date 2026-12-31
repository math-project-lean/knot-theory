import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import KnotHolonomy.Family.M1TriangleReplacement
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import KnotHolonomy.Unknotting.DiagramEquivalence.RealArcGraphIsotopy

/-!
# 실제 m1 Reidemeister I 교체

전체 production 승인에 따른 진행 중 모듈이다. 현재 작성된 증명과 실제
컴파일 결과는 독점 temp의 HANDOFF에서 구분한다. 전체 전역 chart,
threeDiagram 및 11-field 교체는 증명됐다. 실제 여섯 edge의 방향과 최종 감사·검토·통합을 진행한다.
-/
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Unknotting.DiagramEquivalence.Reidemeister
open scoped Manifold ContDiff BigOperators NNReal

namespace KnotHolonomy.Family.M1ReidemeisterOne
attribute [local instance] Classical.propDecidable finrank_real_complex_fact'

abbrev afterRIII : Diagram := M1TriangleReplacement.afterDiagram
abbrev clockPoint : ℝ → Circle := M1TriangleReplacement.clockPoint

private theorem clockPoint_eq_period (r t : ℝ) :
    clockPoint r = clockPoint t ↔ ∃ k : ℤ, r = t + 28 * (k : ℝ) := by
  change Circle.exp (2 * Real.pi / 28 * r) =
    Circle.exp (2 * Real.pi / 28 * t) ↔ _
  rw [Circle.exp_eq_exp]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hzero : (2 * Real.pi / 28) * (r - (t + 28 * (k : ℝ))) = 0 := by
      calc
        _ = 2 * Real.pi / 28 * r -
            (2 * Real.pi / 28 * t + (k : ℝ) * (2 * Real.pi)) := by ring
        _ = 0 := sub_eq_zero.mpr hk
    have hcoef : 2 * Real.pi / 28 ≠ 0 := by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hcoef)
  · rintro ⟨k, rfl⟩
    exact ⟨k, by ring⟩

private theorem clockPoint_injOn : InjOn clockPoint (Ioo (0 : ℝ) 28) := by
  intro r hr t ht he
  obtain ⟨k, hk⟩ := (clockPoint_eq_period r t).mp he
  have hlo : (-1 : ℝ) < (k : ℝ) := by linarith [hr.1, ht.2]
  have hhi : (k : ℝ) < (1 : ℝ) := by linarith [hr.2, ht.1]
  have hlo' : (-1 : ℤ) < k := by exact_mod_cast hlo
  have hhi' : k < (1 : ℤ) := by exact_mod_cast hhi
  have hk0 : k = 0 := by omega
  simpa [hk0] using hk

private theorem afterClock_inside (q : Fin 4) (i : Fin 2) :
    M1TriangleReplacement.afterClock q i ∈ Ioo (0 : ℝ) 28 := by
  fin_cases q <;> fin_cases i <;> norm_num [M1TriangleReplacement.afterClock]

/-- 한쪽 source clock만 B 구간에 있어도 whole Circle 상대 source를 분류한다. -/
theorem one_clock_interval_double (r : ℝ)
    (hr : r ∈ Icc (799 / 1280 : ℝ) (8161 / 1280))
    (z : Circle) (hne : clockPoint r ≠ z)
    (he : afterRIII.curve (clockPoint r) = afterRIII.curve z) :
    (r = 5 / 8 ∧ z = clockPoint (51 / 8)) ∨
    (r = 51 / 8 ∧ z = clockPoint (5 / 8)) := by
  have hr0 : r ∈ Ioo (0 : ℝ) 28 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  change M1TriangleReplacement.afterCurve (clockPoint r) =
    M1TriangleReplacement.afterCurve z at he
  obtain ⟨q, hq | hq⟩ :=
    (M1TriangleReplacement.afterCurve_double_iff (clockPoint r) z hne).mp he
  · have hx := clockPoint_injOn hr0 (afterClock_inside q 0) hq.1
    fin_cases q
    · norm_num [M1TriangleReplacement.afterClock] at hx
      linarith [hr.1]
    · exact Or.inl ⟨by simpa [M1TriangleReplacement.afterClock] using hx,
        by simpa [M1TriangleReplacement.afterSource,
          M1TriangleReplacement.afterClock] using hq.2⟩
    · norm_num [M1TriangleReplacement.afterClock] at hx
      linarith [hr.1]
    · norm_num [M1TriangleReplacement.afterClock] at hx
      linarith [hr.2]
  · have hx := clockPoint_injOn hr0 (afterClock_inside q 1) hq.1
    fin_cases q
    · norm_num [M1TriangleReplacement.afterClock] at hx
      linarith [hr.2]
    · exact Or.inr ⟨by simpa [M1TriangleReplacement.afterClock] using hx,
        by simpa [M1TriangleReplacement.afterSource,
          M1TriangleReplacement.afterClock] using hq.2⟩
    · norm_num [M1TriangleReplacement.afterClock] at hx
      linarith [hr.2]
    · norm_num [M1TriangleReplacement.afterClock] at hx
      linarith [hr.2]

/-- Q 압축장이 사용할 실제 RI 모델의 implicit scalar. -/
def modelQ (x : ℝ) : ℝ :=
  if x < 0 then x * (x - 1 / 4) ^ 2
  else x * (x - (1 / 4) * cutoff (Real.sqrt x)) ^ 2

def modelLevel (p : Plane) : ℝ := p 1 ^ 2 - modelQ (p 0)

def closedModelMonogon : Set Plane :=
  {p | 0 ≤ p 0 ∧ p 0 ≤ 1 / 4 ∧ p 1 ^ 2 ≤ p 0 * (p 0 - 1 / 4) ^ 2}

def modelCarrier : Set Plane := closedModelMonogon ∪
  (riTemplate afterTime 0) '' Icc (-2 : ℝ) 2

private theorem cutoff_abs (s : ℝ) : cutoff |s| = cutoff s := by
  by_cases hs : 0 ≤ s
  · rw [abs_of_nonneg hs]
  · rw [abs_of_neg (lt_of_not_ge hs), cutoff_neg]

private theorem modelQ_template (s : ℝ) :
    modelQ (s ^ 2) = (s ^ 3 - (1 / 4) * cutoff s * s) ^ 2 := by
  rw [modelQ, ite_eq_right (not_lt.mpr (sq_nonneg s)),
    Real.sqrt_sq_eq_abs, cutoff_abs]
  ring

private theorem modelQ_neg (x : ℝ) (hx : x < 0) : modelQ x < 0 := by
  rw [modelQ, ite_eq_left hx]
  exact mul_neg_of_neg_of_pos hx (sq_pos_of_ne_zero (by linarith))

private theorem modelQ_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ modelQ x := by
  rw [modelQ, ite_eq_right (not_lt.mpr hx)]
  positivity


private theorem modelQ_eq_polynomial {x : ℝ} (hx : x ≤ 1) :
    modelQ x = x * (x - 1 / 4) ^ 2 := by
  by_cases hneg : x < 0
  · simp only [modelQ, hneg, ite_eq_left]
  · have habs : |Real.sqrt x| ≤ 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg x)]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa using hx⟩
    simp [modelQ, hneg, cutoff_one habs]

/-- sqrt의 0 singularity를 실제 polynomial germ으로 없앤다. -/
theorem modelQ_smooth : ContDiff ℝ ∞ modelQ := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x < 1
  · have hpoly : ContDiff ℝ ∞ (fun y : ℝ => y * (y - 1 / 4) ^ 2) := by fun_prop
    apply hpoly.contDiffAt.congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hx] with y hy
    exact modelQ_eq_polynomial hy.le
  · have hxpos : 0 < x := by linarith
    have hroot : ContDiffAt ℝ ∞ (fun y : ℝ => Real.sqrt y) x :=
      contDiffAt_id.sqrt hxpos.ne'
    have hcut : ContDiffAt ℝ ∞ (fun y : ℝ => cutoff (Real.sqrt y)) x :=
      cutoff_smooth.contDiffAt.comp x hroot
    have hright : ContDiffAt ℝ ∞
        (fun y : ℝ => y * (y - (1 / 4) * cutoff (Real.sqrt y)) ^ 2) x :=
      contDiffAt_id.mul ((contDiffAt_id.sub (contDiffAt_const.mul hcut)).pow 2)
    apply hright.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hxpos] with y hy
    exact ite_eq_right (not_lt.mpr hy.le)

/-- Q의 zero level은 실제 whole after-RI 그래프다. -/
theorem modelLevel_zero :
    {p : Plane | modelLevel p = 0} = Set.range (riTemplate afterTime 0) := by
  ext p
  constructor
  · intro hp
    have hx : 0 ≤ p 0 := by
      by_contra h
      have hneg := modelQ_neg (p 0) (lt_of_not_ge h)
      have hy := sq_nonneg (p 1)
      change p 1 ^ 2 - modelQ (p 0) = 0 at hp
      linarith
    let s : ℝ := Real.sqrt (p 0)
    have hs : s ^ 2 = p 0 := Real.sq_sqrt hx
    have hq : modelQ (p 0) = (s ^ 3 - (1 / 4) * cutoff s * s) ^ 2 := by
      simpa only [hs] using modelQ_template s
    have he : p 1 ^ 2 = (s ^ 3 - (1 / 4) * cutoff s * s) ^ 2 := by
      change p 1 ^ 2 - modelQ (p 0) = 0 at hp
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hy | hy
    · refine ⟨s, ?_⟩
      ext i
      fin_cases i
      · simpa [riTemplate] using hs
      · simpa [riTemplate, afterTime] using hy.symm
    · refine ⟨-s, ?_⟩
      ext i
      fin_cases i
      · simpa [riTemplate] using hs
      · change (-s) ^ 3 - (1 / 4) * cutoff (-s) * (-s) = p 1
        rw [cutoff_neg, hy]
        ring
  · rintro ⟨s, rfl⟩
    change (s ^ 3 - (1 / 4) * cutoff s * s) ^ 2 - modelQ (s ^ 2) = 0
    rw [modelQ_template]
    ring

private theorem closedModelMonogon_isClosed : IsClosed closedModelMonogon := by
  change IsClosed ({p : Plane | 0 ≤ p 0} ∩
    ({p : Plane | p 0 ≤ 1 / 4} ∩ {p : Plane | p 1 ^ 2 ≤ p 0 * (p 0 - 1 / 4) ^ 2}))
  exact (isClosed_le continuous_const (continuous_apply 0)).inter
    ((isClosed_le (continuous_apply 0) continuous_const).inter
      (isClosed_le ((continuous_apply 1).pow 2)
        ((continuous_apply 0).mul (((continuous_apply 0).sub continuous_const).pow 2))))

private theorem closedModelMonogon_compact : IsCompact closedModelMonogon := by
  apply (isCompact_Icc : IsCompact (Icc (-1 : Plane) 1)).of_isClosed_subset
    closedModelMonogon_isClosed
  intro p hp
  obtain ⟨hx0, hx1, hy⟩ := hp
  have hs : (p 0 - 1 / 4) ^ 2 ≤ 1 := by nlinarith
  have hm : p 0 * (p 0 - 1 / 4) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (sq_nonneg (p 0 - 1 / 4))]
  have hylo : -1 ≤ p 1 := by nlinarith
  have hyhi : p 1 ≤ 1 := by nlinarith
  constructor
  · intro i
    fin_cases i
    · exact le_trans (by norm_num) hx0
    · exact hylo
  · intro i
    fin_cases i
    · exact le_trans hx1 (by norm_num)
    · exact hyhi

/-- 실제 compact monogon와 closed graph collar의 합집합이다. -/
theorem modelCarrier_compact : IsCompact modelCarrier := by
  apply closedModelMonogon_compact.union
  apply isCompact_Icc.image
  exact ((riTemplate_smooth 0).comp (contDiff_const.prodMk contDiff_id)).continuous


private theorem modelQ_zero_iff (x : ℝ) : modelQ x = 0 ↔ x = 0 ∨ x = 1 / 4 := by
  constructor
  · intro hq
    have hx : 0 ≤ x := by
      by_contra h
      exact (ne_of_lt (modelQ_neg x (lt_of_not_ge h))) hq
    rw [modelQ, ite_eq_right (not_lt.mpr hx)] at hq
    rcases mul_eq_zero.mp hq with hx0 | hs
    · exact Or.inl hx0
    · have hs0 : x - (1 / 4) * cutoff (Real.sqrt x) = 0 :=
        sq_eq_zero_iff.mp hs
      have hx1 : x ≤ 1 := by linarith [cutoff_le_one (Real.sqrt x)]
      have habs : |Real.sqrt x| ≤ 1 := by
        rw [abs_of_nonneg (Real.sqrt_nonneg x)]
        exact Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa using hx1⟩
      rw [cutoff_one habs] at hs0
      exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num [modelQ_eq_polynomial (by norm_num : (0 : ℝ) ≤ 1),
      modelQ_eq_polynomial (by norm_num : (1 / 4 : ℝ) ≤ 1)]

private theorem modelQ_hasDerivAt_polynomial (x : ℝ) (hx : x < 1) :
    HasDerivAt modelQ ((x - 1 / 4) * (3 * x - 1 / 4)) x := by
  have hd : HasDerivAt (fun y : ℝ => y * (y - 1 / 4) ^ 2)
      ((x - 1 / 4) * (3 * x - 1 / 4)) x := by
    convert (hasDerivAt_id x).mul (((hasDerivAt_id x).sub_const (1 / 4)).pow 2) using 1
    · rfl
    · dsimp
      ring
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds hx] with y hy
  exact modelQ_eq_polynomial hy.le

private theorem modelQ_deriv_neg (x : ℝ) (hx : x < 0) :
    deriv modelQ x = (x - 1 / 4) * (3 * x - 1 / 4) :=
  (modelQ_hasDerivAt_polynomial x (by linarith)).deriv

private theorem modelLevel_smooth : ContDiff ℝ ∞ modelLevel := by
  exact (contDiff_apply ℝ ℝ 1).pow 2 |>.sub
    (modelQ_smooth.comp (contDiff_apply ℝ ℝ 0))

private theorem modelGradientSquare_pos (p : Plane) (hp : 0 < modelLevel p) :
    0 < (deriv modelQ (p 0)) ^ 2 + 4 * p 1 ^ 2 := by
  by_cases hy : p 1 = 0
  · have hx : p 0 < 0 := by
      by_contra h
      have hq := modelQ_nonneg (p 0) (le_of_not_gt h)
      simp [modelLevel, hy] at hp
      linarith
    rw [modelQ_deriv_neg (p 0) hx]
    have hd : 0 < (p 0 - 1 / 4) * (3 * p 0 - 1 / 4) :=
      mul_pos_of_neg_of_neg (by linarith) (by linarith)
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hd) (by positivity)
  · have hys : 0 < p 1 ^ 2 := sq_pos_of_ne_zero hy
    nlinarith [sq_nonneg (deriv modelQ (p 0))]

/-- Q의 실제 left-side gradient field. 그래프와 F≤0 전체에서 0이다. -/
private def leftCompressionField (p : Plane) : Plane :=
  (-expNegInvGlue (modelLevel p)) • ![-deriv modelQ (p 0), 2 * p 1]

private theorem leftCompressionField_smooth : ContDiff ℝ ∞ leftCompressionField := by
  have hderiv : ContDiff ℝ ∞ (deriv modelQ) :=
    (contDiff_infty_iff_deriv.mp modelQ_smooth).2
  have hvec : ContDiff ℝ ∞ (fun p : Plane => ![-deriv modelQ (p 0), 2 * p 1]) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact (hderiv.comp (contDiff_apply ℝ ℝ 0)).neg
    · exact contDiff_const.mul (contDiff_apply ℝ ℝ 1)
  exact ((expNegInvGlue.contDiff.comp modelLevel_smooth).neg).smul hvec

private theorem leftCompressionField_zero (p : Plane) (hp : modelLevel p ≤ 0) :
    leftCompressionField p = 0 := by
  simp [leftCompressionField, expNegInvGlue.zero_of_nonpos hp]

/-- 실제 left ODE의 level derivative를 좌표 chain rule로 공급한다. -/
private theorem leftLevel_hasDerivAt (γ : ℝ → Plane) (t : ℝ)
    (h0 : HasDerivAt (fun u => γ u 0) (leftCompressionField (γ t) 0) t)
    (h1 : HasDerivAt (fun u => γ u 1) (leftCompressionField (γ t) 1) t) :
    HasDerivAt (fun u => modelLevel (γ u))
      (-expNegInvGlue (modelLevel (γ t)) *
        ((deriv modelQ (γ t 0)) ^ 2 + 4 * γ t 1 ^ 2)) t := by
  have hq := ((modelQ_smooth.differentiable (by simp) (γ t 0)).hasDerivAt).comp t h0
  convert (h1.pow 2).sub hq using 1
  · rfl
  · simp [leftCompressionField]
    ring

private theorem leftLevel_derivative_neg (p : Plane) (hp : 0 < modelLevel p) :
    -expNegInvGlue (modelLevel p) *
      ((deriv modelQ (p 0)) ^ 2 + 4 * p 1 ^ 2) < 0 :=
  mul_neg_of_neg_of_pos (neg_neg_of_pos (expNegInvGlue.pos_of_pos hp))
    (modelGradientSquare_pos p hp)


private def affineMap (p : Plane) : Plane :=
  ![-11 / 4 - 22 * (p 0 - 1 / 4), -176 * Real.pi * p 1]

private def affineInverse (p : Plane) : Plane :=
  ![1 / 4 - (p 0 + 11 / 4) / 22, -p 1 / (176 * Real.pi)]

private theorem affineInverse_map (p : Plane) : affineInverse (affineMap p) = p := by
  ext i
  fin_cases i
  · simp [affineMap, affineInverse]
    ring
  · simp [affineMap, affineInverse, Real.pi_ne_zero]

private theorem affineMap_inverse (p : Plane) : affineMap (affineInverse p) = p := by
  ext i
  fin_cases i
  · simp [affineMap, affineInverse]
    ring
  · simp [affineMap, affineInverse]
    field_simp

private theorem affineMap_smooth : ContDiff ℝ ∞ affineMap := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun p : Plane => -11 / 4 - 22 * (p 0 - 1 / 4))
    fun_prop
  · change ContDiff ℝ ∞ (fun p : Plane => -176 * Real.pi * p 1)
    fun_prop

private theorem affineInverse_smooth : ContDiff ℝ ∞ affineInverse := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun p : Plane => 1 / 4 - (p 0 + 11 / 4) / 22)
    fun_prop
  · change ContDiff ℝ ∞ (fun p : Plane => -p 1 / (176 * Real.pi))
    fun_prop

/-- 계획의 실제 affine factor와 그 명시적 native inverse. -/
private def affinePlane : Plane ≃ₘ⟮𝓘(ℝ, Plane), 𝓘(ℝ, Plane)⟯ Plane where
  toFun := affineMap
  invFun := affineInverse
  left_inv := affineInverse_map
  right_inv := affineMap_inverse
  contMDiff_toFun := affineMap_smooth.contMDiff
  contMDiff_invFun := affineInverse_smooth.contMDiff

/-- 실제 threshold12 polynomial tail의 전체 real track properness. -/
private theorem isProperMap_track_threshold12 {F : ℝ × ℝ → Plane}
    (hF : Continuous F)
    (htail : ∀ t s, 12 ≤ |s| → F (t, s) = RealArcGraphIsotopy.polynomialTail s) :
    IsProperMap (RealArcGraphIsotopy.track F) := by
  have hG : Continuous (RealArcGraphIsotopy.track F) := continuous_fst.prodMk hF
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨hG, ?_⟩
  intro K hK
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  let R : ℝ := |B| + 14
  have hsub : RealArcGraphIsotopy.track F ⁻¹' K ⊆ Icc (-R) R ×ˢ Icc (-R) R := by
    rintro ⟨t, s⟩ hp
    have hb : ‖RealArcGraphIsotopy.track F (t, s)‖ ≤ B := hB _ hp
    have ht : |t| ≤ B := (norm_fst_le (RealArcGraphIsotopy.track F (t, s))).trans hb
    have hs : |s| ≤ R := by
      by_cases hsmall : |s| < 12
      · dsimp [R]
        linarith [abs_nonneg B]
      · have heval : ‖F (t, s) 0‖ ≤ B :=
          (norm_le_pi_norm (F (t, s)) 0).trans
            ((norm_snd_le (RealArcGraphIsotopy.track F (t, s))).trans hb)
        rw [htail t s (le_of_not_gt hsmall)] at heval
        simp only [RealArcGraphIsotopy.polynomialTail, Matrix.cons_val_zero,
          Real.norm_eq_abs, abs_sq] at heval
        dsimp [R]
        nlinarith [sq_abs s, abs_nonneg s, le_abs_self B]
    exact ⟨abs_le.mp (ht.trans (by dsimp [R]; linarith [le_abs_self B])), abs_le.mp hs⟩
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (hK.isClosed.preimage hG) hsub

/-- affine threshold12를 frozen threshold2 정리에 억지로 맞추지 않는다. -/
private theorem isProperMap_affine_track_threshold12 {F : ℝ × ℝ → Plane}
    (hF : Continuous F)
    (htail : ∀ t s, 12 ≤ |s| →
      F (t, s) = affinePlane (RealArcGraphIsotopy.polynomialTail s)) :
    IsProperMap (RealArcGraphIsotopy.track F) := by
  let H : ℝ × ℝ → Plane := fun p => affinePlane.symm (F p)
  have hH : Continuous H := affinePlane.symm.continuous.comp hF
  have htH : ∀ t s, 12 ≤ |s| → H (t, s) = RealArcGraphIsotopy.polynomialTail s := by
    intro t s hs
    simp [H, htail t s hs]
  let e : (ℝ × Plane) ≃ₜ (ℝ × Plane) :=
    (Homeomorph.refl ℝ).prodCongr affinePlane.toHomeomorph
  have hproper := e.isProperMap.comp (isProperMap_track_threshold12 hH htH)
  have he : ⇑e ∘ RealArcGraphIsotopy.track H = RealArcGraphIsotopy.track F := by
    funext p
    change (p.1, affinePlane (affinePlane.symm (F p))) = (p.1, F p)
    rw [affinePlane.apply_symm_apply]
  rw [he] at hproper
  exact hproper

private theorem isClosedMap_affine_track_threshold12 {F : ℝ × ℝ → Plane}
    (hF : Continuous F)
    (htail : ∀ t s, 12 ≤ |s| →
      F (t, s) = affinePlane (RealArcGraphIsotopy.polynomialTail s)) :
    IsClosedMap (RealArcGraphIsotopy.track F) :=
  (isProperMap_affine_track_threshold12 hF htail).isClosedMap


/-- affine12의 실제 closed track과 stationary active track에서 supported velocity를 만든다. -/
private theorem exists_supported_affine12_velocity {F : ℝ × ℝ → Plane}
    (hF : ContDiff ℝ ∞ F)
    (htail : ∀ t s, 12 ≤ |s| →
      F (t, s) = affinePlane (RealArcGraphIsotopy.polynomialTail s))
    (hreg : RealArcGraphIsotopy.RegularFamily F)
    (hfibre : ∀ t s x y, F (t, x) = F (t, y) ↔ F (s, x) = F (s, y))
    (hleft : ∀ t, t ≤ 0 → ∀ s, F (t, s) = F (0, s))
    (hright : ∀ t, 1 ≤ t → ∀ s, F (t, s) = F (1, s))
    (r : ℝ) (U : Set Plane) (hU : IsOpen U)
    (hfixed : ∀ t s, r ≤ |s| → F (t, s) = F (0, s))
    (hactive : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-r) r, F (t, s) ∈ U) :
    ∃ Z : ℝ × Plane → Plane, ContDiff ℝ ∞ Z ∧ HasCompactSupport Z ∧
      tsupport Z ⊆ (univ : Set ℝ) ×ˢ U ∧
      ∀ t s, HasDerivAt (fun u => F (u, s)) (Z (t, F (t, s))) t := by
  obtain ⟨Y, hY, hmatch⟩ := RealArcGraphIsotopy.exists_velocity_extension_of_closed_track hF
    (isClosedMap_affine_track_threshold12 hF.continuous htail) hreg hfibre
  let G := RealArcGraphIsotopy.track F
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-r) r
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hG : Continuous G := continuous_fst.prodMk hF.continuous
  have hC : IsCompact (G '' K) := hK.image hG
  have hCU : G '' K ⊆ (univ : Set ℝ) ×ˢ U := by
    rintro _ ⟨⟨t, s⟩, hp, rfl⟩
    exact ⟨mem_univ _, hactive t hp.1 s hp.2⟩
  obtain ⟨L, hL, hLclosed, hCL, hLU⟩ :=
    exists_compact_closed_between hC (isOpen_univ.prod hU) hCU
  obtain ⟨ψ, hψone, hψzero, _⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℝ × Plane)
      hC.isClosed hCL (n := (⊤ : ℕ∞))
  let Z : ℝ × Plane → Plane := fun y => ψ y • Y y
  have hZ : ContDiff ℝ ∞ Z := ψ.contMDiff.contDiff.smul hY
  have hsupp : support Z ⊆ L := by
    intro y hy
    by_contra hyL
    apply hy
    change ψ y • Y y = 0
    rw [hψzero y hyL, zero_smul]
  have htsupp : tsupport Z ⊆ L := closure_minimal hsupp hLclosed
  have hZu : ∀ p, Z (G p) = PlaneGraphIsotopy.branchVelocity F p := by
    intro p
    change ψ (G p) • Y (G p) = PlaneGraphIsotopy.branchVelocity F p
    rw [hmatch p]
    by_cases hp : p ∈ K
    · have hψ : ψ (G p) = 1 := hψone.self_of_nhdsSet _ (mem_image_of_mem G hp)
      rw [hψ, one_smul]
    · have hu0 : PlaneGraphIsotopy.branchVelocity F p = 0 := by
        by_cases ht : p.1 ∈ Icc (0 : ℝ) 1
        · have hs : r ≤ |p.2| := le_of_not_gt (fun hh => hp ⟨ht, abs_le.mp hh.le⟩)
          exact RealArcGraphIsotopy.branchVelocity_eq_zero_of_fixed_source hF p.2
            (fun t => hfixed t p.2 hs) p.1
        · exact RealArcGraphIsotopy.branchVelocity_eq_zero_of_stationary hF hleft hright ht p.2
      rw [hu0, smul_zero]
  refine ⟨Z, hZ, HasCompactSupport.of_support_subset_isCompact hL hsupp,
    htsupp.trans hLU, ?_⟩
  intro t s
  rw [show Z (t, F (t, s)) = PlaneGraphIsotopy.branchVelocity F (t, s) from hZu (t, s)]
  exact PlaneGraphIsotopy.branchVelocity_hasDerivAt hF t s

/-- supported velocity의 실제 native flow와 whole-source tracking/inverse 공급. -/
private theorem exists_affine12_plane_motion {F : ℝ × ℝ → Plane}
    (hF : ContDiff ℝ ∞ F)
    (htail : ∀ t s, 12 ≤ |s| →
      F (t, s) = affinePlane (RealArcGraphIsotopy.polynomialTail s))
    (hreg : RealArcGraphIsotopy.RegularFamily F)
    (hfibre : ∀ t s x y, F (t, x) = F (t, y) ↔ F (s, x) = F (s, y))
    (hleft : ∀ t, t ≤ 0 → ∀ s, F (t, s) = F (0, s))
    (hright : ∀ t, 1 ≤ t → ∀ s, F (t, s) = F (1, s))
    (r : ℝ) (U : Set Plane) (hU : IsOpen U)
    (hfixed : ∀ t s, r ≤ |s| → F (t, s) = F (0, s))
    (hactive : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-r) r, F (t, s) ∈ U) :
    ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane, ∃ K : Set Plane,
      IsCompact K ∧ K ⊆ U ∧
      (∀ (t : unitInterval) (y : Plane), y ∉ K → Φ (t, y) = y) ∧
      (∀ (t : unitInterval) (y : Plane), y ∉ U → Φ (t, y) = y) ∧
      ∀ (t : unitInterval) (s : ℝ), Φ (t, F (0, s)) = F ((t : ℝ), s) := by
  obtain ⟨Z, hZ, hc, hsupp, htraj⟩ :=
    exists_supported_affine12_velocity hF htail hreg hfibre hleft hright r U hU hfixed hactive
  have hKU : normedTimeFlowSupport Z ⊆ U := by
    rintro y ⟨p, hp, rfl⟩
    exact (hsupp hp).2
  refine ⟨normedTimeDependentFlowDiffeotopy Z hZ hc, normedTimeFlowSupport Z,
    normedTimeFlowSupport_isCompact Z hc, hKU, ?_, ?_, ?_⟩
  · intro t y hy
    exact normedTimeDependentFlow_eq_self Z hZ hc hy (t : ℝ)
  · intro t y hy
    exact normedTimeDependentFlow_eq_self Z hZ hc (fun hm => hy (hKU hm)) (t : ℝ)
  · intro t s
    exact normedTimeDependentFlow_eq_solution Z hZ hc (fun u => htraj u s) rfl (t : ℝ)


private theorem clockPoint_periodic : Function.Periodic clockPoint 28 := by
  intro r
  exact (clockPoint_eq_period (r + 28) r).mpr ⟨1, by norm_num⟩

private theorem clockPoint_injOn_Ico (a : ℝ) : InjOn clockPoint (Ico a (a + 28)) := by
  intro r hr t ht he
  obtain ⟨k, hk⟩ := (clockPoint_eq_period r t).mp he
  have hlo : (-1 : ℝ) < (k : ℝ) := by linarith [hr.1, ht.2]
  have hhi : (k : ℝ) < (1 : ℝ) := by linarith [hr.2, ht.1]
  have hlo' : (-1 : ℤ) < k := by exact_mod_cast hlo
  have hhi' : k < (1 : ℤ) := by exact_mod_cast hhi
  have hk0 : k = 0 := by omega
  simpa [hk0] using hk

/-- whole Circle의 실제 period28 principal-clock coverage. -/
theorem clockPoint_coverage (z : Circle) : ∃ r ∈ Ico (0 : ℝ) 28, clockPoint r = z := by
  obtain ⟨r, hr⟩ := PeriodicCircleCurve.scaled_exp_surjective
    (by norm_num : (0 : ℝ) < 28) z
  change clockPoint r = z at hr
  obtain ⟨t, ht, he⟩ := clockPoint_periodic.exists_mem_Ico₀ (by norm_num) r
  exact ⟨t, ht, he.symm.trans hr⟩

/-- 실제 closed B loop의 whole Circle foreign source는 그 boundary와 충돌하지 않는다. -/
theorem closed_loop_foreign_avoid (r : ℝ) (hr : r ∈ Icc (5 / 8 : ℝ) (51 / 8))
    (z : Circle) (hz : z ∉ clockPoint '' Icc (5 / 8 : ℝ) (51 / 8)) :
    afterRIII.curve (clockPoint r) ≠ afterRIII.curve z := by
  intro he
  have hne : clockPoint r ≠ z := by
    intro hz0
    exact hz ⟨r, hr, hz0⟩
  have hr' : r ∈ Icc (799 / 1280 : ℝ) (8161 / 1280) :=
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  rcases one_clock_interval_double r hr' z hne he with h | h
  · apply hz
    exact ⟨51 / 8, by norm_num, h.2.symm⟩
  · apply hz
    exact ⟨5 / 8, by norm_num, h.2.symm⟩

/-- complementary clock의 전체 open interval은 실제 loop boundary를 피한다. -/
theorem complementary_clock_boundary_avoid (r t : ℝ)
    (hr : r ∈ Icc (5 / 8 : ℝ) (51 / 8))
    (ht : t ∈ Ioo (51 / 8 : ℝ) (5 / 8 + 28)) :
    afterRIII.curve (clockPoint r) ≠ afterRIII.curve (clockPoint t) := by
  apply closed_loop_foreign_avoid r hr
  rintro ⟨u, hu, he⟩
  have hu' : u ∈ Ico (5 / 8 : ℝ) (5 / 8 + 28) :=
    ⟨hu.1, by linarith [hu.2]⟩
  have ht' : t ∈ Ico (5 / 8 : ℝ) (5 / 8 + 28) :=
    ⟨by linarith [ht.1], ht.2⟩
  have hut := clockPoint_injOn_Ico (5 / 8) hu' ht' he
  linarith [hu.2, ht.1]


/-- ε와 무관하게 먼저 고정하는 실제 양측 flat bump. -/
private def sourceBumpRaw (s : ℝ) : ℝ :=
  expNegInvGlue (s + 1 / 2) * expNegInvGlue (1 / 2 - s)

private theorem sourceBumpRaw_smooth : ContDiff ℝ ∞ sourceBumpRaw :=
  (expNegInvGlue.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

private theorem sourceBumpRaw_nonneg (s : ℝ) : 0 ≤ sourceBumpRaw s :=
  mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

private theorem sourceBumpRaw_pos (s : ℝ) (hs : s ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    0 < sourceBumpRaw s :=
  mul_pos (expNegInvGlue.pos_of_pos (by linarith [hs.1]))
    (expNegInvGlue.pos_of_pos (by linarith [hs.2]))

private theorem sourceBumpRaw_neg (s : ℝ) : sourceBumpRaw (-s) = sourceBumpRaw s := by
  unfold sourceBumpRaw
  have h1 : -s + (1 / 2 : ℝ) = 1 / 2 - s := by ring
  have h2 : (1 / 2 : ℝ) - -s = s + 1 / 2 := by ring
  rw [h1, h2, mul_comm]

private theorem sourceBumpRaw_zero (s : ℝ) (hs : 1 / 2 ≤ |s|) : sourceBumpRaw s = 0 := by
  by_cases h : 0 ≤ s
  · have h0 : 1 / 2 - s ≤ 0 := by rw [abs_of_nonneg h] at hs; linarith
    unfold sourceBumpRaw
    rw [expNegInvGlue.zero_of_nonpos h0]
    simp
  · have h0 : s + 1 / 2 ≤ 0 := by rw [abs_of_neg (lt_of_not_ge h)] at hs; linarith
    unfold sourceBumpRaw
    rw [expNegInvGlue.zero_of_nonpos h0]
    simp

private def sourceBumpMass : ℝ := ∫ s in (-1 / 2 : ℝ)..(1 / 2), sourceBumpRaw s

private theorem sourceBumpMass_pos : 0 < sourceBumpMass := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
    (sourceBumpRaw_smooth.continuous.intervalIntegrable _ _)
  · exact sourceBumpRaw_pos
  · norm_num

private def sourceBump (s : ℝ) : ℝ := sourceBumpRaw s / sourceBumpMass

private theorem sourceBump_smooth : ContDiff ℝ ∞ sourceBump :=
  sourceBumpRaw_smooth.div_const sourceBumpMass

private theorem sourceBump_nonneg (s : ℝ) : 0 ≤ sourceBump s :=
  div_nonneg (sourceBumpRaw_nonneg s) sourceBumpMass_pos.le

private theorem sourceBump_pos (s : ℝ) (hs : s ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    0 < sourceBump s := div_pos (sourceBumpRaw_pos s hs) sourceBumpMass_pos

private theorem sourceBump_neg (s : ℝ) : sourceBump (-s) = sourceBump s := by
  simp only [sourceBump, sourceBumpRaw_neg]

private theorem sourceBump_zero (s : ℝ) (hs : 1 / 2 ≤ |s|) : sourceBump s = 0 := by
  simp [sourceBump, sourceBumpRaw_zero s hs]

private theorem sourceBump_compact : HasCompactSupport sourceBump := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc : IsCompact (Icc (-1 / 2 : ℝ) (1 / 2)))
  intro s hs
  by_contra h
  have hbound : 1 / 2 ≤ |s| := by
    by_contra hbound
    apply h
    have ha := abs_lt.mp (lt_of_not_ge hbound)
    exact ⟨by linarith [ha.1], ha.2.le⟩
  exact hs (sourceBump_zero s hbound)

private theorem sourceBump_integral :
    (∫ s in (-1 / 2 : ℝ)..(1 / 2), sourceBump s) = 1 := by
  unfold sourceBump
  rw [intervalIntegral.integral_div]
  exact div_self sourceBumpMass_pos.ne'

private theorem sourceBump_half_integral :
    (∫ s in (0 : ℝ)..(1 / 2), sourceBump s) = 1 / 2 := by
  have heven : (∫ s in (-1 / 2 : ℝ)..0, sourceBump s) =
      ∫ s in (0 : ℝ)..(1 / 2), sourceBump s := by
    calc
      _ = ∫ s in (-1 / 2 : ℝ)..0, sourceBump (-s) := by
        apply intervalIntegral.integral_congr
        intro s hs
        exact (sourceBump_neg s).symm
      _ = _ := by
        rw [intervalIntegral.integral_comp_neg]
        norm_num
  have hadd : (∫ s in (-1 / 2 : ℝ)..0, sourceBump s) +
      (∫ s in (0 : ℝ)..(1 / 2), sourceBump s) = 1 := by
    calc
      _ = ∫ s in (-1 / 2 : ℝ)..(1 / 2), sourceBump s :=
        intervalIntegral.integral_add_adjacent_intervals
          (sourceBump_smooth.continuous.intervalIntegrable (-1 / 2) 0)
          (sourceBump_smooth.continuous.intervalIntegrable 0 (1 / 2))
      _ = 1 := sourceBump_integral
  rw [heven] at hadd
  linarith

private def sourceBumpTail : ℝ := ∫ s in (2 / 5 : ℝ)..(1 / 2), sourceBump s

private theorem sourceBumpTail_pos : 0 < sourceBumpTail := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
    (sourceBump_smooth.continuous.intervalIntegrable _ _)
  · intro s hs
    exact sourceBump_pos s ⟨by linarith [hs.1], hs.2⟩
  · norm_num

/-- actual β-tail이 주는 ε-independent strict source gap. -/
private def sourceBumpGap : ℝ := (23 / 4 - 1 / 12160) * sourceBumpTail / 11

private theorem sourceBumpGap_pos : 0 < sourceBumpGap := by
  unfold sourceBumpGap
  exact div_pos (mul_pos (by norm_num) sourceBumpTail_pos) (by norm_num)

private def clockDensity (ε : ℝ) (s : ℝ) : ℝ := ε + (23 / 4 - ε) * sourceBump s

private theorem clockDensity_smooth (ε : ℝ) : ContDiff ℝ ∞ (clockDensity ε) :=
  contDiff_const.add (contDiff_const.mul sourceBump_smooth)

private theorem clockDensity_pos (ε : ℝ) (hε : 0 < ε) (hεle : ε ≤ 1 / 12160) (s : ℝ) :
    0 < clockDensity ε s := by
  unfold clockDensity
  have hcoef : 0 ≤ 23 / 4 - ε := by linarith
  exact add_pos_of_pos_of_nonneg hε (mul_nonneg hcoef (sourceBump_nonneg s))

private theorem clockDensity_tail_gap (ε : ℝ) (hεle : ε ≤ 1 / 12160) :
    sourceBumpGap ≤ (23 / 4 - ε) * sourceBumpTail / 11 := by
  unfold sourceBumpGap
  have h := mul_nonneg (sub_nonneg.mpr hεle) sourceBumpTail_pos.le
  linarith


private theorem normalizedClockDensity_compact (ε : ℝ) (hε : 0 < ε) :
    HasCompactSupport (fun s => clockDensity ε s / ε - 1) := by
  apply HasCompactSupport.of_support_subset_isCompact sourceBump_compact
  intro s hs
  by_contra h
  have hzero : sourceBump s = 0 := image_eq_zero_of_notMem_tsupport h
  apply hs
  simp [clockDensity, hzero, hε.ne']

private def negativeAffineScalar (ε : ℝ) (hε : 0 < ε) : ℝ ≃ₘ[ℝ] ℝ where
  toFun s := 7 / 2 - ε * s
  invFun t := (7 / 2 - t) / ε
  left_inv s := by field_simp [hε.ne']; ring
  right_inv t := by field_simp [hε.ne']; ring
  contMDiff_toFun := (contDiff_const.sub (contDiff_const.mul contDiff_id)).contMDiff
  contMDiff_invFun := ((contDiff_const.sub contDiff_id).div_const ε).contMDiff

private def clockTime (ε : ℝ) (s : ℝ) : ℝ :=
  7 / 2 - KnotHolonomy.Geometry.RegularArcClock.speedClock (clockDensity ε) 0 s

/-- ε의 최종 선택에 앞서 구성하는 실제 parameterized global clock/inverse. -/
private def clockDiffeomorphAt (ε : ℝ) (hε : 0 < ε) (hεle : ε ≤ 1 / 12160) :
    ℝ ≃ₘ[ℝ] ℝ :=
  (KnotHolonomy.Geometry.RegularArcClock.speedClockDiffeomorph
    (fun s => clockDensity ε s / ε) ((clockDensity_smooth ε).div_const ε)
    (fun s => div_pos (clockDensity_pos ε hε hεle s) hε)
    (normalizedClockDensity_compact ε hε) 0).trans (negativeAffineScalar ε hε)

private theorem clockDiffeomorphAt_apply (ε : ℝ) (hε : 0 < ε)
    (hεle : ε ≤ 1 / 12160) (s : ℝ) : clockDiffeomorphAt ε hε hεle s = clockTime ε s := by
  change 7 / 2 - ε * (∫ u in (0 : ℝ)..s, clockDensity ε u / ε) =
    7 / 2 - (∫ u in (0 : ℝ)..s, clockDensity ε u)
  rw [intervalIntegral.integral_div]
  field_simp [hε.ne']

private theorem clockTime_hasDerivAt (ε s : ℝ) :
    HasDerivAt (clockTime ε) (-clockDensity ε s) s := by
  simpa only [clockTime, sub_eq_add_neg] using!
    (KnotHolonomy.Geometry.RegularArcClock.speedClock_hasDerivAt
      (clockDensity ε) (clockDensity_smooth ε).continuous 0 s).neg.const_add (7 / 2 : ℝ)

private theorem clockTime_strictAnti (ε : ℝ) (hε : 0 < ε) (hεle : ε ≤ 1 / 12160) :
    StrictAnti (clockTime ε) := by
  apply strictAnti_of_deriv_neg
  intro s
  rw [(clockTime_hasDerivAt ε s).deriv]
  exact neg_neg_of_pos (clockDensity_pos ε hε hεle s)


private theorem clockTime_formula (ε s : ℝ) :
    clockTime ε s = 7 / 2 - ε * s -
      (23 / 4 - ε) * (∫ u in (0 : ℝ)..s, sourceBump u) := by
  unfold clockTime KnotHolonomy.Geometry.RegularArcClock.speedClock clockDensity
  have hc : IntervalIntegrable (fun u : ℝ => ε) MeasureTheory.volume 0 s :=
    continuous_const.intervalIntegrable 0 s
  have hb : IntervalIntegrable (fun u : ℝ => (23 / 4 - ε) * sourceBump u)
      MeasureTheory.volume 0 s :=
    (continuous_const.mul sourceBump_smooth.continuous).intervalIntegrable 0 s
  rw [intervalIntegral.integral_add hc hb, intervalIntegral.integral_const_mul]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

private theorem sourceBump_right_integral (s : ℝ) (hs : 1 / 2 ≤ s) :
    (∫ u in (0 : ℝ)..s, sourceBump u) = 1 / 2 := by
  have hz : (∫ u in (1 / 2 : ℝ)..s, sourceBump u) = 0 := by
    calc
      _ = ∫ u in (1 / 2 : ℝ)..s, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le hs] at hu
        exact sourceBump_zero u (hu.1.trans (le_abs_self u))
      _ = 0 := by simp
  have hadd : (∫ u in (0 : ℝ)..(1 / 2), sourceBump u) +
      (∫ u in (1 / 2 : ℝ)..s, sourceBump u) = ∫ u in (0 : ℝ)..s, sourceBump u :=
    intervalIntegral.integral_add_adjacent_intervals
      (sourceBump_smooth.continuous.intervalIntegrable 0 (1 / 2))
      (sourceBump_smooth.continuous.intervalIntegrable (1 / 2) s)
  rw [hz, add_zero, sourceBump_half_integral] at hadd
  exact hadd.symm

private theorem sourceBump_left_integral (s : ℝ) (hs : s ≤ -1 / 2) :
    (∫ u in (0 : ℝ)..s, sourceBump u) = -1 / 2 := by
  calc
    _ = ∫ u in (0 : ℝ)..s, sourceBump (-u) := by
      apply intervalIntegral.integral_congr
      intro u hu
      exact (sourceBump_neg u).symm
    _ = ∫ u in -s..(0 : ℝ), sourceBump u := by
      rw [intervalIntegral.integral_comp_neg]
      norm_num
    _ = -(∫ u in (0 : ℝ)..(-s), sourceBump u) := intervalIntegral.integral_symm 0 (-s)
    _ = -1 / 2 := by rw [sourceBump_right_integral (-s) (by linarith)]; ring

private theorem clockTime_right_tail (ε s : ℝ) (hs : 1 / 2 ≤ s) :
    clockTime ε s = 5 / 8 - ε * (s - 1 / 2) := by
  rw [clockTime_formula, sourceBump_right_integral s hs]
  ring

private theorem clockTime_left_tail (ε s : ℝ) (hs : s ≤ -1 / 2) :
    clockTime ε s = 51 / 8 - ε * (s + 1 / 2) := by
  rw [clockTime_formula, sourceBump_left_integral s hs]
  ring

private theorem clockTime_anchors (ε : ℝ) :
    clockTime ε (-1 / 2) = 51 / 8 ∧ clockTime ε (1 / 2) = 5 / 8 := by
  constructor
  · rw [clockTime_left_tail ε (-1 / 2) (by norm_num)]
    ring
  · rw [clockTime_right_tail ε (1 / 2) (by norm_num)]
    ring

private theorem clockTime_closed_endpoints (ε : ℝ) :
    clockTime ε (-10) = 51 / 8 + 19 * ε / 2 ∧
      clockTime ε 10 = 5 / 8 - 19 * ε / 2 := by
  constructor
  · rw [clockTime_left_tail ε (-10) (by norm_num)]
    ring
  · rw [clockTime_right_tail ε 10 (by norm_num)]
    ring

private theorem clockTime_closed_bounds (ε : ℝ) (hε : 0 < ε)
    (hεle : ε ≤ 1 / 12160) (s : ℝ) (hs : s ∈ Icc (-10 : ℝ) 10) :
    clockTime ε s ∈ Icc (799 / 1280 : ℝ) (8161 / 1280) := by
  have hant := (clockTime_strictAnti ε hε hεle).antitone
  have hlo := hant hs.2
  have hhi := hant hs.1
  rw [(clockTime_closed_endpoints ε).2] at hlo
  rw [(clockTime_closed_endpoints ε).1] at hhi
  constructor <;> linarith

private theorem affine_origin_not_after_graph (s : ℝ) :
    affinePlane (riTemplate afterTime 0 s) ≠ (0 : Plane) := by
  intro he
  have hinv := congrArg (fun p => affinePlane.symm p) he
  rw [affinePlane.symm_apply_apply] at hinv
  change riTemplate afterTime 0 s = affineInverse 0 at hinv
  have hx : s ^ 2 = 1 / 8 := by
    have h := congrArg (fun p : Plane => p 0) hinv
    norm_num [affineInverse, riTemplate] at h
    exact h
  have hy : s ^ 3 - (1 / 4) * cutoff s * s = 0 := by
    have h := congrArg (fun p : Plane => p 1) hinv
    simpa [affineInverse, riTemplate, afterTime] using h
  have hq := modelQ_template s
  rw [hx, hy] at hq
  norm_num at hq
  have hz := (modelQ_zero_iff (1 / 8)).mp hq
  norm_num at hz


private abbrev periodChart : OpenPartialHomeomorph ℝ Circle :=
  TwoBoxConnectorSourceCharts.centeredClockChart 28 14 (by norm_num)

/-- public period chart의 native forward adapter를 새로 증명한다. -/
private theorem periodChart_smooth :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ periodChart periodChart.source := by
  change ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞
    (fun s : ℝ => Circle.exp (2 * Real.pi / 28 * s)) _
  exact (PeriodicCircleCurve.scaled_exp_contMDiff 28).contMDiffOn

/-- private chart adapter를 호출하지 않고 literal slit-arg inverse를 증명한다. -/
private theorem periodChart_inverse_smooth :
    ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ periodChart.symm periodChart.target := by
  intro z hz
  have hrot : ContMDiff (𝓡 1) (𝓡 1) ∞
      (fun w : Circle => (clockPoint 14)⁻¹ * w) := contMDiff_const.mul contMDiff_id
  change (((clockPoint 14)⁻¹ * z : Circle) : ℂ) ∈ Complex.slitPlane at hz
  have harg := (TripleSourceArcs.circle_arg_contMDiffAt hz).comp z hrot.contMDiffAt
  have ha : ContDiff ℝ ∞ (fun t : ℝ => 14 + 28 / (2 * Real.pi) * t) := by fun_prop
  change ContMDiffWithinAt (𝓡 1) 𝓘(ℝ, ℝ) ∞
    (fun w : Circle => 14 + 28 / (2 * Real.pi) *
      Complex.arg (((clockPoint 14)⁻¹ * w : Circle) : ℂ)) periodChart.target z
  exact (ha.contMDiff.contMDiffAt.comp z harg).contMDiffWithinAt

private theorem clockTime_in_periodChart (ε : ℝ) (hε : 0 < ε)
    (hεle : ε ≤ 1 / 12160) (s : ℝ) (hs : s ∈ Icc (-10 : ℝ) 10) :
    clockTime ε s ∈ periodChart.source := by
  have h := clockTime_closed_bounds ε hε hεle s hs
  change clockTime ε s ∈ Ioo (14 - 28 / 2 : ℝ) (14 + 28 / 2)
  constructor <;> linarith [h.1, h.2]

/-- 실제 decreasing clock을 쓰는 동일 full(-10,10) SourceArc; ε는 나중에 선택한다. -/
private def curlArcAt (ε : ℝ) (hε : 0 < ε) (hεle : ε ≤ 1 / 12160) : SourceArc := by
  let e := clockDiffeomorphAt ε hε hεle
  let d := e.toHomeomorph.toOpenPartialHomeomorph.trans periodChart
  let a := d.restrOpen (Ioo (-10 : ℝ) 10) isOpen_Ioo
  have hsource : a.source = Ioo (-10 : ℝ) 10 := by
    ext s
    change (s ∈ d.source ∧ s ∈ Ioo (-10 : ℝ) 10) ↔ s ∈ Ioo (-10 : ℝ) 10
    constructor
    · exact And.right
    · intro hs
      refine ⟨⟨mem_univ _, ?_⟩, hs⟩
      change e s ∈ periodChart.source
      rw [clockDiffeomorphAt_apply]
      exact clockTime_in_periodChart ε hε hεle s ⟨hs.1.le, hs.2.le⟩
  have hd : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ d d.source :=
    periodChart_smooth.comp (e.contMDiff.contMDiffOn.mono inter_subset_left) inter_subset_right
  have hdi : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ d.symm d.target :=
    e.symm.contMDiff.comp_contMDiffOn (periodChart_inverse_smooth.mono inter_subset_left)
  exact ⟨a, hsource, hd.mono inter_subset_left, hdi.mono inter_subset_left⟩

private theorem curlArcAt_apply (ε : ℝ) (hε : 0 < ε) (hεle : ε ≤ 1 / 12160) (s : ℝ) :
    (curlArcAt ε hε hεle).chart s = clockPoint (clockTime ε s) := by
  change clockPoint (clockDiffeomorphAt ε hε hεle s) = clockPoint (clockTime ε s)
  rw [clockDiffeomorphAt_apply]

private theorem curlArcAt_B_targets (ε : ℝ) (hε : 0 < ε) (hεle : ε ≤ 1 / 12160) :
    clockPoint (5 / 8) ∈ (curlArcAt ε hε hεle).chart.target ∧
      clockPoint (51 / 8) ∈ (curlArcAt ε hε hεle).chart.target := by
  have h1 := (curlArcAt ε hε hεle).chart.map_source
    (show (1 / 2 : ℝ) ∈ (curlArcAt ε hε hεle).chart.source from by
      rw [(curlArcAt ε hε hεle).source_eq]; norm_num)
  have h2 := (curlArcAt ε hε hεle).chart.map_source
    (show (-1 / 2 : ℝ) ∈ (curlArcAt ε hε hεle).chart.source from by
      rw [(curlArcAt ε hε hεle).source_eq]; norm_num)
  rw [curlArcAt_apply, (clockTime_anchors ε).2] at h1
  rw [curlArcAt_apply, (clockTime_anchors ε).1] at h2
  exact ⟨h1, h2⟩

private theorem curlArcAt_closed_endpoint_not_target (ε : ℝ) (hε : 0 < ε)
    (hεle : ε ≤ 1 / 12160) (s : ℝ) (hs : s = -10 ∨ s = 10) :
    (curlArcAt ε hε hεle).chart s ∉ (curlArcAt ε hε hεle).chart.target := by
  let d := (clockDiffeomorphAt ε hε hεle).toHomeomorph.toOpenPartialHomeomorph.trans periodChart
  have hsclosed : s ∈ Icc (-10 : ℝ) 10 := by rcases hs with rfl | rfl <;> norm_num
  have hds : s ∈ d.source := by
    refine ⟨mem_univ _, ?_⟩
    change clockDiffeomorphAt ε hε hεle s ∈ periodChart.source
    rw [clockDiffeomorphAt_apply]
    exact clockTime_in_periodChart ε hε hεle s hsclosed
  have hinv : (curlArcAt ε hε hεle).chart.symm ((curlArcAt ε hε hεle).chart s) = s := by
    change d.symm (d s) = s
    exact d.left_inv hds
  intro ht
  have hsource := (curlArcAt ε hε hεle).chart.map_target ht
  rw [hinv, (curlArcAt ε hε hεle).source_eq] at hsource
  rcases hs with rfl | rfl <;> norm_num at hsource

/-- 이 실제 chart의 whole foreign source는 full open source image와 충돌하지 않는다. -/
private theorem curlArcAt_foreign_avoid (ε : ℝ) (hε : 0 < ε) (hεle : ε ≤ 1 / 12160)
    (s : ℝ) (hs : s ∈ Ioo (-10 : ℝ) 10) (z : Circle)
    (hz : z ∉ (curlArcAt ε hε hεle).chart.target) :
    afterRIII.curve ((curlArcAt ε hε hεle).chart s) ≠ afterRIII.curve z := by
  intro he
  have htarget := (curlArcAt ε hε hεle).chart.map_source
    ((curlArcAt ε hε hεle).source_eq.symm ▸ hs)
  have hne : clockPoint (clockTime ε s) ≠ z := by
    intro h
    rw [curlArcAt_apply] at htarget
    exact hz (h ▸ htarget)
  rw [curlArcAt_apply] at he
  have hb := clockTime_closed_bounds ε hε hεle s ⟨hs.1.le, hs.2.le⟩
  rcases one_clock_interval_double (clockTime ε s) hb z hne he with h | h
  · exact hz (h.2.symm ▸ (curlArcAt_B_targets ε hε hεle).2)
  · exact hz (h.2.symm ▸ (curlArcAt_B_targets ε hε hεle).1)


private def bPhase (s : ℝ) : ℝ :=
  NormalizedIntegerTangle.normalizedPhase (IntegerTwistTangle.decreasingWord 1) s

private theorem bPhase_explicit (s : ℝ) :
    bPhase s = -Real.pi *
      (Real.smoothTransition (4 * s - 1) + Real.smoothTransition (4 * s - 2)) := by
  simp [bPhase, NormalizedIntegerTangle.normalizedPhase, NormalizedIntegerTangle.sourceClock,
    IntegerTwistTangle.phase, IntegerTwistTangle.decreasingWord,
    IntegerTwistTangle.constantWord, IntegerTwistTangle.HalfTurn.coefficient,
    Fin.sum_univ_two]
  ring_nf

private theorem original_clock_piece (i : Fin 8) (s : ℝ)
    (hs : s ∈ Icc (0 : ℝ) (TwoBoxClosedCurve.arcLength i)) :
    M1TriangleReplacement.beforeDiagram.curve
      (clockPoint (TwoBoxClosedCurve.arcOffset i + s)) =
      TwoBoxProjection.project (TwoBoxClosedCurve.prescribedArc
        (IntegerTwistTangle.decreasingWord 1) (IntegerTwistTangle.decreasingWord 1) i s) := by
  change TwoBoxProjection.project (TwoBoxClosedCurve.circleCurve
    (IntegerTwistTangle.decreasingWord 1) (IntegerTwistTangle.decreasingWord 1)
      (Circle.exp (2 * Real.pi / 28 * (TwoBoxClosedCurve.arcOffset i + s)))) = _
  rw [TwoBoxClosedCurve.circleCurve_scaled_exp_arc _ _ i hs]

private theorem loop_clock_original (r : ℝ) (hr : r ∈ Icc (5 / 8 : ℝ) (51 / 8)) :
    afterRIII.curve (clockPoint r) = M1TriangleReplacement.beforeDiagram.curve (clockPoint r) := by
  let s : ℝ := (4 / 23) * (r - 5 / 8)
  have hs : s ∈ Icc (0 : ℝ) 1 := by
    dsimp [s]
    constructor <;> linarith [hr.1, hr.2]
  have ht : 5 / 8 + (23 / 4) * s = r := by dsimp [s]; ring
  change M1TriangleReplacement.afterCurve (clockPoint r) =
    M1TriangleReplacement.beforeDiagram.curve (clockPoint r)
  have h := M1TriangleReplacement.loopCurve_original s hs
  simpa only [M1TriangleReplacement.loopCurve, ht] using h

private def upperLoopPiece (u : ℝ) : Plane :=
  ![-2 + 4 * u + 4 * (1 - u) * Real.smoothTransition u,
    1 + 4 * (1 - u) * Real.smoothTransition u]

private def lowerLoopPiece (u : ℝ) : Plane :=
  ![(upperLoopPiece u) 0, -(upperLoopPiece u) 1]

private theorem original_left_upper (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    M1TriangleReplacement.beforeDiagram.curve (clockPoint s) = ![-4 + 2 * s, Real.cos (bPhase s)] := by
  calc
    _ = TwoBoxProjection.project (TwoBoxClosedCurve.prescribedArc
        (IntegerTwistTangle.decreasingWord 1) (IntegerTwistTangle.decreasingWord 1) 0 s) := by
      simpa [TwoBoxClosedCurve.arcOffset] using original_clock_piece 0 s
        (by simpa [TwoBoxClosedCurve.arcLength] using hs)
    _ = _ := by
      ext j
      fin_cases j <;> simp [TwoBoxProjection.project, TwoBoxClosedCurve.prescribedArc,
        TwoBoxClosedCurve.directedBox, TwoBoxClosedCurve.pairIndex, TwoBoxTangleClosure.leftBox,
        TwoBoxTangleClosure.leftPlacement, NormalizedIntegerTangle.normalizedMap,
        SmoothTwistBox.strandSign, bPhase]; ring

private theorem original_upper_connector (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 2) :
    M1TriangleReplacement.beforeDiagram.curve (clockPoint (1 + s)) = upperLoopPiece (s / 2) := by
  calc
    _ = TwoBoxProjection.project (TwoBoxClosedCurve.prescribedArc
        (IntegerTwistTangle.decreasingWord 1) (IntegerTwistTangle.decreasingWord 1) 1 s) := by
      simpa [TwoBoxClosedCurve.arcOffset] using original_clock_piece 1 s
        (by simpa [TwoBoxClosedCurve.arcLength, TwoBoxClosedCurve.pairIndex,
          TwoBoxClosedCurve.connectionLength] using hs)
    _ = _ := by
      ext j
      fin_cases j <;> simp [TwoBoxProjection.project, TwoBoxClosedCurve.prescribedArc,
        TwoBoxClosedCurve.actualConnection, TwoBoxClosedCurve.pairIndex,
        TwoBoxTangleClosure.upperConnection, TwoBoxTangleClosure.terminalBend,
        upperLoopPiece] <;> ring

private theorem original_right (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    M1TriangleReplacement.beforeDiagram.curve (clockPoint (3 + s)) =
      ![3 - Real.cos (bPhase (1 - s)), 1 - 2 * s] := by
  calc
    _ = TwoBoxProjection.project (TwoBoxClosedCurve.prescribedArc
        (IntegerTwistTangle.decreasingWord 1) (IntegerTwistTangle.decreasingWord 1) 2 s) := by
      simpa [TwoBoxClosedCurve.arcOffset] using original_clock_piece 2 s
        (by simpa [TwoBoxClosedCurve.arcLength] using hs)
    _ = _ := by
      ext j
      fin_cases j <;> simp [TwoBoxProjection.project, TwoBoxClosedCurve.prescribedArc,
        TwoBoxClosedCurve.directedBox, TwoBoxClosedCurve.pairIndex, TwoBoxTangleClosure.rightBox,
        TwoBoxTangleClosure.rightPlacement, NormalizedIntegerTangle.normalizedMap,
        SmoothTwistBox.strandSign, bPhase]; ring

private theorem original_lower_connector (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 2) :
    M1TriangleReplacement.beforeDiagram.curve (clockPoint (4 + s)) = lowerLoopPiece ((2 - s) / 2) := by
  calc
    _ = TwoBoxProjection.project (TwoBoxClosedCurve.prescribedArc
        (IntegerTwistTangle.decreasingWord 1) (IntegerTwistTangle.decreasingWord 1) 3 s) := by
      simpa [TwoBoxClosedCurve.arcOffset] using original_clock_piece 3 s
        (by simpa [TwoBoxClosedCurve.arcLength, TwoBoxClosedCurve.pairIndex,
          TwoBoxClosedCurve.connectionLength] using hs)
    _ = _ := by
      ext j
      fin_cases j <;> simp [TwoBoxProjection.project, TwoBoxClosedCurve.prescribedArc,
        TwoBoxClosedCurve.actualConnection, TwoBoxClosedCurve.pairIndex,
        TwoBoxTangleClosure.lowerConnection, TwoBoxTangleClosure.upperConnection,
        TwoBoxTangleClosure.terminalBend, lowerLoopPiece, upperLoopPiece] <;> ring

private theorem original_left_lower (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    M1TriangleReplacement.beforeDiagram.curve (clockPoint (6 + s)) =
      ![-2 - 2 * s, -Real.cos (bPhase (1 - s))] := by
  calc
    _ = TwoBoxProjection.project (TwoBoxClosedCurve.prescribedArc
        (IntegerTwistTangle.decreasingWord 1) (IntegerTwistTangle.decreasingWord 1) 4 s) := by
      simpa [TwoBoxClosedCurve.arcOffset] using original_clock_piece 4 s
        (by simpa [TwoBoxClosedCurve.arcLength] using hs)
    _ = _ := by
      ext j
      fin_cases j <;> simp [TwoBoxProjection.project, TwoBoxClosedCurve.prescribedArc,
        TwoBoxClosedCurve.directedBox, TwoBoxClosedCurve.pairIndex, TwoBoxTangleClosure.leftBox,
        TwoBoxTangleClosure.leftPlacement, NormalizedIntegerTangle.normalizedMap,
        SmoothTwistBox.strandSign, bPhase]; ring


private theorem after_left_upper (r : ℝ) (hr : r ∈ Icc (5 / 8 : ℝ) 1) :
    afterRIII.curve (clockPoint r) = ![-4 + 2 * r, Real.cos (bPhase r)] := by
  rw [loop_clock_original r ⟨hr.1, by linarith [hr.2]⟩]
  exact original_left_upper r ⟨by linarith [hr.1], hr.2⟩

private theorem after_upper_connector (r : ℝ) (hr : r ∈ Icc (1 : ℝ) 3) :
    afterRIII.curve (clockPoint r) = upperLoopPiece ((r - 1) / 2) := by
  rw [loop_clock_original r ⟨by linarith [hr.1], by linarith [hr.2]⟩]
  have h := original_upper_connector (r - 1) ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hc : 1 + (r - 1) = r := by ring
  rw [hc] at h
  exact h

private theorem after_right (r : ℝ) (hr : r ∈ Icc (3 : ℝ) 4) :
    afterRIII.curve (clockPoint r) = ![3 - Real.cos (bPhase (4 - r)), 7 - 2 * r] := by
  rw [loop_clock_original r ⟨by linarith [hr.1], by linarith [hr.2]⟩]
  have h := original_right (r - 3) ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hc : 3 + (r - 3) = r := by ring
  have hp : 1 - (r - 3) = 4 - r := by ring
  rw [hc, hp] at h
  rw [h]
  ext j
  fin_cases j <;> simp; ring

private theorem after_lower_connector (r : ℝ) (hr : r ∈ Icc (4 : ℝ) 6) :
    afterRIII.curve (clockPoint r) = lowerLoopPiece ((6 - r) / 2) := by
  rw [loop_clock_original r ⟨by linarith [hr.1], by linarith [hr.2]⟩]
  have h := original_lower_connector (r - 4) ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hc : 4 + (r - 4) = r := by ring
  have hp : 2 - (r - 4) = 6 - r := by ring
  rw [hc, hp] at h
  exact h

private theorem after_left_lower (r : ℝ) (hr : r ∈ Icc (6 : ℝ) (51 / 8)) :
    afterRIII.curve (clockPoint r) = ![10 - 2 * r, -Real.cos (bPhase (7 - r))] := by
  rw [loop_clock_original r ⟨by linarith [hr.1], hr.2⟩]
  have h := original_left_lower (r - 6) ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hc : 6 + (r - 6) = r := by ring
  have hp : 1 - (r - 6) = 7 - r := by ring
  rw [hc, hp] at h
  rw [h]
  ext j
  fin_cases j <;> simp; ring

/-- 다섯 actual CLOSED 좌표식으로 whole B loop의 원점 제외를 공급한다. -/
private theorem actual_loop_clock_ne_zero (r : ℝ) (hr : r ∈ Icc (5 / 8 : ℝ) (51 / 8)) :
    afterRIII.curve (clockPoint r) ≠ (0 : Plane) := by
  intro he
  by_cases h1 : r ≤ 1
  · rw [after_left_upper r ⟨hr.1, h1⟩] at he
    have h := congrArg (fun p : Plane => p 0) he
    change -4 + 2 * r = 0 at h
    linarith
  · by_cases h3 : r ≤ 3
    · rw [after_upper_connector r ⟨le_of_not_ge h1, h3⟩] at he
      have h := congrArg (fun p : Plane => p 1) he
      change 1 + 4 * (1 - (r - 1) / 2) * Real.smoothTransition ((r - 1) / 2) = 0 at h
      have hb : 0 ≤ (1 - (r - 1) / 2) * Real.smoothTransition ((r - 1) / 2) :=
        mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)
      nlinarith
    · by_cases h4 : r ≤ 4
      · rw [after_right r ⟨le_of_not_ge h3, h4⟩] at he
        have h := congrArg (fun p : Plane => p 0) he
        change 3 - Real.cos (bPhase (4 - r)) = 0 at h
        linarith [Real.cos_le_one (bPhase (4 - r))]
      · by_cases h6 : r ≤ 6
        · rw [after_lower_connector r ⟨le_of_not_ge h4, h6⟩] at he
          have h := congrArg (fun p : Plane => p 1) he
          change -(1 + 4 * (1 - (6 - r) / 2) * Real.smoothTransition ((6 - r) / 2)) = 0 at h
          have hb : 0 ≤ (1 - (6 - r) / 2) * Real.smoothTransition ((6 - r) / 2) :=
            mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)
          nlinarith
        · rw [after_left_lower r ⟨le_of_not_ge h6, hr.2⟩] at he
          have h := congrArg (fun p : Plane => p 0) he
          change 10 - 2 * r = 0 at h
          linarith

/-- Taylor의 실제 유한 합으로 모든 x≥4에서 쓰는 exponential 상계를 공급한다. -/
private theorem exp_quadratic_lower (x : ℝ) (hx : 4 ≤ x) :
    (9 / 5 : ℝ) * x ^ 2 + 16 / 5 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg (show 0 ≤ x by linarith) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have hy : 0 ≤ x - 4 := by linarith
  have hp : 0 ≤ (7 / 3 : ℝ) + (139 / 15) * (x - 4) +
      (47 / 10) * (x - 4) ^ 2 + (5 / 6) * (x - 4) ^ 3 + (1 / 24) * (x - 4) ^ 4 := by
    positivity
  nlinarith

private theorem glue_hasDerivAt (u : ℝ) :
    HasDerivAt expNegInvGlue (u⁻¹ ^ 2 * expNegInvGlue u) u := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) u

private theorem transition_hasDerivAt (u : ℝ) :
    HasDerivAt Real.smoothTransition
      (expNegInvGlue u * expNegInvGlue (1 - u) *
        (u⁻¹ ^ 2 + (1 - u)⁻¹ ^ 2) /
        (expNegInvGlue u + expNegInvGlue (1 - u)) ^ 2) u := by
  have ha := glue_hasDerivAt u
  have hb : HasDerivAt (fun x : ℝ => expNegInvGlue (1 - x))
      (-(1 - u)⁻¹ ^ 2 * expNegInvGlue (1 - u)) u := by
    convert (glue_hasDerivAt (1 - u)).comp u
      ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)) using 1
    · rfl
    · ring
  convert ha.div (ha.add hb) (Real.smoothTransition.pos_denom u).ne' using 1
  · rfl
  · simp only [Pi.add_apply]
    ring

private theorem transition_deriv_formula (u : ℝ) :
    deriv Real.smoothTransition u =
      expNegInvGlue u * expNegInvGlue (1 - u) *
        (u⁻¹ ^ 2 + (1 - u)⁻¹ ^ 2) /
        (expNegInvGlue u + expNegInvGlue (1 - u)) ^ 2 :=
  (transition_hasDerivAt u).deriv

private theorem transition_deriv_nonneg (u : ℝ) :
    0 ≤ deriv Real.smoothTransition u := Real.smoothTransition.monotone.deriv_nonneg

private theorem transition_deriv_one : deriv Real.smoothTransition 1 = 0 := by
  rw [transition_deriv_formula]
  simp

/-- Explicit τ의 우측 구간 derivative bound; cutoff의 가상 미분 상계를 쓰지 않는다. -/
private theorem transition_deriv_right_le (u : ℝ) (hu : (3 / 4 : ℝ) ≤ u) (hu1 : u < 1) :
    deriv Real.smoothTransition u ≤ 5 := by
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < 1 - u := by linarith
  let a := expNegInvGlue u
  let b := expNegInvGlue (1 - u)
  let x := (1 - u)⁻¹
  have ha : 0 < a := expNegInvGlue.pos_of_pos hu0
  have hb : 0 < b := expNegInvGlue.pos_of_pos hv0
  have hx : 4 ≤ x := by
    dsimp [x]
    rw [← one_div (1 - u), le_div_iff₀ hv0]
    linarith
  have hui : u⁻¹ ≤ 4 / 3 := by
    rw [← one_div u, div_le_iff₀ hu0]
    linarith
  have huisq : u⁻¹ ^ 2 ≤ 16 / 9 := by
    have hi : 0 ≤ u⁻¹ := inv_nonneg.mpr hu0.le
    nlinarith
  have hquot : a * b / (a + b) ^ 2 ≤ b / a := by
    rw [div_le_div_iff₀ (sq_pos_of_pos (add_pos ha hb)) ha]
    nlinarith [sq_nonneg b, mul_pos ha hb]
  have heq : b / a = Real.exp (u⁻¹ - x) := by
    dsimp [a, b, x]
    rw [expNegInvGlue, expNegInvGlue]
    simp only [not_le.mpr hu0, not_le.mpr hv0, ite_false]
    rw [← Real.exp_sub]
    congr 1
    ring
  have hexp2 : Real.exp 2 < 9 := by
    have hp := Real.exp_pos 1
    have he : Real.exp 2 = Real.exp 1 ^ 2 := by simp [show (2 : ℝ) = (1 + 1) by norm_num, Real.exp_add, pow_two]
    rw [he]
    nlinarith [Real.exp_one_lt_three]
  have hexpu : Real.exp u⁻¹ ≤ 9 := by
    exact (Real.exp_le_exp.mpr (show u⁻¹ ≤ 2 by linarith)).trans hexp2.le
  have htail : 9 * Real.exp (-x) * (16 / 9 + x ^ 2) ≤ 5 := by
    rw [Real.exp_neg]
    have hepos := Real.exp_pos x
    have he := exp_quadratic_lower x hx
    rw [show 9 * (Real.exp x)⁻¹ * (16 / 9 + x ^ 2) =
      (16 + 9 * x ^ 2) / Real.exp x by ring]
    rw [div_le_iff₀ hepos]
    linarith
  calc
    deriv Real.smoothTransition u =
        (a * b / (a + b) ^ 2) * (u⁻¹ ^ 2 + x ^ 2) := by
      rw [transition_deriv_formula]
      dsimp [a, b, x]
      ring
    _ ≤ (b / a) * (u⁻¹ ^ 2 + x ^ 2) :=
      mul_le_mul_of_nonneg_right hquot (by positivity)
    _ = Real.exp u⁻¹ * Real.exp (-x) * (u⁻¹ ^ 2 + x ^ 2) := by
      rw [heq, sub_eq_add_neg, Real.exp_add]
    _ ≤ 9 * Real.exp (-x) * (16 / 9 + x ^ 2) := by
      gcongr
    _ ≤ 5 := htail

private def det2 (p v : Plane) : ℝ := p 0 * v 1 - p 1 * v 0

private def upperLoopVelocity (u : ℝ) : Plane :=
  ![4 + 4 * (-(Real.smoothTransition u) + (1 - u) * deriv Real.smoothTransition u),
    4 * (-(Real.smoothTransition u) + (1 - u) * deriv Real.smoothTransition u)]

private theorem upperLoopPiece_hasDerivAt (u : ℝ) :
    HasDerivAt upperLoopPiece (upperLoopVelocity u) u := by
  rw [hasDerivAt_pi]
  intro j
  have ht := transition_hasDerivAt u
  rw [← transition_deriv_formula u] at ht
  have hg := ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).mul ht
  fin_cases j
  · convert (((hasDerivAt_const u (-2 : ℝ)).add ((hasDerivAt_id u).const_mul 4)).add
      (hg.const_mul 4)) using 1
    · funext x
      simp [upperLoopPiece]
      ring
    · simp [upperLoopVelocity]
  · convert (hasDerivAt_const u (1 : ℝ)).add (hg.const_mul 4) using 1
    · funext x
      simp [upperLoopPiece]
      ring
    · simp [upperLoopVelocity]

private theorem upperLoop_det_formula (u : ℝ) :
    det2 (upperLoopPiece u) (upperLoopVelocity u) =
      4 * ((4 * u - 3) * (1 - u) * deriv Real.smoothTransition u - Real.smoothTransition u - 1) := by
  simp [det2, upperLoopPiece, upperLoopVelocity]
  ring

private theorem upperLoop_det_neg (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    det2 (upperLoopPiece u) (upperLoopVelocity u) < 0 := by
  rw [upperLoop_det_formula]
  by_cases h : u ≤ 3 / 4
  · have hn : (4 * u - 3) * (1 - u) * deriv Real.smoothTransition u ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hu.2]))
        (transition_deriv_nonneg u)
    linarith [Real.smoothTransition.nonneg u]
  · by_cases he : u = 1
    · subst u
      norm_num
    · have hd := transition_deriv_right_le u (le_of_not_ge h) (lt_of_le_of_ne hu.2 he)
      have hc : (4 * u - 3) * (1 - u) ≤ 1 / 16 := by nlinarith [sq_nonneg (u - 7 / 8)]
      have hp : 0 ≤ (4 * u - 3) * (1 - u) := mul_nonneg (by linarith) (by linarith [hu.2])
      have hm := mul_le_mul hc hd (transition_deriv_nonneg u) (by norm_num : (0 : ℝ) ≤ 1 / 16)
      linarith [Real.smoothTransition.nonneg u]
private theorem transition_deriv_pos (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 < deriv Real.smoothTransition u := by
  rw [transition_deriv_formula]
  have ha := expNegInvGlue.pos_of_pos hu.1
  have hb := expNegInvGlue.pos_of_pos (show 0 < 1 - u by linarith [hu.2])
  have hi : 0 < u⁻¹ := inv_pos.mpr hu.1
  have hs : 0 < u⁻¹ ^ 2 + (1 - u)⁻¹ ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hi) (sq_nonneg _)
  exact div_pos (mul_pos (mul_pos ha hb) hs) (sq_pos_of_pos (add_pos ha hb))

private theorem transition_half : Real.smoothTransition (1 / 2 : ℝ) = 1 / 2 := by
  simp only [Real.smoothTransition]
  norm_num
  have hn := Real.exp_ne_zero (-2)
  simp [expNegInvGlue]
  field_simp
  ring

private theorem transition_deriv_half : deriv Real.smoothTransition (1 / 2 : ℝ) = 2 := by
  rw [transition_deriv_formula]
  norm_num [expNegInvGlue]
  have hn := Real.exp_ne_zero (-2)
  field_simp
  ring

private theorem bPhase_hasDerivAt (s : ℝ) :
    HasDerivAt bPhase
      (-4 * Real.pi * (deriv Real.smoothTransition (4 * s - 1) +
        deriv Real.smoothTransition (4 * s - 2))) s := by
  have h1 := transition_hasDerivAt (4 * s - 1)
  have h2 := transition_hasDerivAt (4 * s - 2)
  rw [← transition_deriv_formula (4 * s - 1)] at h1
  rw [← transition_deriv_formula (4 * s - 2)] at h2
  have ha : HasDerivAt (fun x : ℝ => Real.smoothTransition (4 * x - 1))
      (4 * deriv Real.smoothTransition (4 * s - 1)) s := by
    convert h1.comp s (((hasDerivAt_id s).const_mul 4).sub_const 1) using 1
    · funext x
      simp
    · ring
  have hb : HasDerivAt (fun x : ℝ => Real.smoothTransition (4 * x - 2))
      (4 * deriv Real.smoothTransition (4 * s - 2)) s := by
    convert h2.comp s (((hasDerivAt_id s).const_mul 4).sub_const 2) using 1
    · funext x
      simp
    · ring
  convert (ha.add hb).const_mul (-Real.pi) using 1
  · funext x
    rw [bPhase_explicit]
    simp
  · ring

private theorem bPhase_deriv_nonpos (s : ℝ) : deriv bPhase s ≤ 0 := by
  rw [(bPhase_hasDerivAt s).deriv]
  have hn := add_nonneg (transition_deriv_nonneg (4 * s - 1))
    (transition_deriv_nonneg (4 * s - 2))
  exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos]) hn

private theorem bPhase_sin_left_nonpos (s : ℝ) (hs : s ≤ 1 / 2) :
    Real.sin (bPhase s) ≤ 0 := by
  have hz := Real.smoothTransition.zero_of_nonpos (show 4 * s - 2 ≤ 0 by linarith)
  rw [bPhase_explicit, hz, add_zero]
  apply Real.sin_nonpos_of_nonpos_of_neg_pi_le
  · nlinarith [Real.pi_pos, Real.smoothTransition.nonneg (4 * s - 1)]
  · nlinarith [Real.pi_pos, Real.smoothTransition.le_one (4 * s - 1)]

private theorem bPhase_sin_right_nonneg (s : ℝ) (hs : (1 / 2 : ℝ) ≤ s) :
    0 ≤ Real.sin (bPhase s) := by
  have ho := Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * s - 1 by linarith)
  rw [bPhase_explicit, ho]
  rw [show -Real.pi * (1 + Real.smoothTransition (4 * s - 2)) =
    -(Real.pi * Real.smoothTransition (4 * s - 2) + Real.pi) by ring,
    Real.sin_neg, Real.sin_add_pi, neg_neg]
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · exact mul_nonneg Real.pi_pos.le (Real.smoothTransition.nonneg _)
  · nlinarith [Real.pi_pos, Real.smoothTransition.le_one (4 * s - 2)]

private def rightLoopPiece (s : ℝ) : Plane :=
  ![3 - Real.cos (bPhase (1 - s)), 1 - 2 * s]

private def rightLoopVelocity (s : ℝ) : Plane :=
  ![-Real.sin (bPhase (1 - s)) * deriv bPhase (1 - s), -2]

private theorem rightLoopPiece_hasDerivAt (s : ℝ) :
    HasDerivAt rightLoopPiece (rightLoopVelocity s) s := by
  have hp := (bPhase_hasDerivAt (1 - s)).comp s
    ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s))
  rw [← (bPhase_hasDerivAt (1 - s)).deriv] at hp
  rw [hasDerivAt_pi]
  intro j
  fin_cases j
  · convert (hasDerivAt_const s (3 : ℝ)).sub hp.cos using 1
    · rfl
    · simp [rightLoopVelocity]
  · convert (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).const_mul 2) using 1
    · funext x
      simp [rightLoopPiece]
    · simp [rightLoopVelocity]

private theorem rightLoop_det_neg (s : ℝ) :
    det2 (rightLoopPiece s) (rightLoopVelocity s) < 0 := by
  have hd := bPhase_deriv_nonpos (1 - s)
  have hprod : 0 ≤ (1 - 2 * s) * (-Real.sin (bPhase (1 - s)) * deriv bPhase (1 - s)) := by
    by_cases h : 1 - s ≤ 1 / 2
    · have hs := bPhase_sin_left_nonpos (1 - s) h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
        (mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr hs) hd)
    · have hs := bPhase_sin_right_nonneg (1 - s) (le_of_not_ge h)
      exact mul_nonneg (by linarith)
        (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hs) hd)
  simp [det2, rightLoopPiece, rightLoopVelocity]
  nlinarith [Real.cos_le_one (bPhase (1 - s))]

private def lowerLoopVelocity (u : ℝ) : Plane :=
  ![(upperLoopVelocity u) 0, -(upperLoopVelocity u) 1]

private theorem lowerLoopPiece_hasDerivAt (u : ℝ) :
    HasDerivAt lowerLoopPiece (lowerLoopVelocity u) u := by
  rw [hasDerivAt_pi]
  intro j
  have h := hasDerivAt_pi.mp (upperLoopPiece_hasDerivAt u)
  fin_cases j
  · exact h 0
  · exact (h 1).neg

private theorem lowerLoop_det_pos (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < det2 (lowerLoopPiece u) (lowerLoopVelocity u) := by
  have he : det2 (lowerLoopPiece u) (lowerLoopVelocity u) =
      -det2 (upperLoopPiece u) (upperLoopVelocity u) := by
    simp [det2, lowerLoopPiece, lowerLoopVelocity]
    ring
  rw [he]
  exact neg_pos.mpr (upperLoop_det_neg u hu)
private theorem transition_deriv_zero_of_one_le (u : ℝ) (hu : 1 ≤ u) :
    deriv Real.smoothTransition u = 0 := by
  rw [transition_deriv_formula, expNegInvGlue.zero_of_nonpos (show 1 - u ≤ 0 by linarith)]
  simp

private def leftUpperPiece (s : ℝ) : Plane := ![-4 + 2 * s, Real.cos (bPhase s)]

private def leftUpperVelocity (s : ℝ) : Plane := ![2, -Real.sin (bPhase s) * deriv bPhase s]

private theorem leftUpperPiece_hasDerivAt (s : ℝ) :
    HasDerivAt leftUpperPiece (leftUpperVelocity s) s := by
  rw [hasDerivAt_pi]
  intro j
  have hp := bPhase_hasDerivAt s
  rw [← hp.deriv] at hp
  fin_cases j
  · convert (hasDerivAt_const s (-4 : ℝ)).add ((hasDerivAt_id s).const_mul 2) using 1
    · funext x
      simp [leftUpperPiece]
    · simp [leftUpperVelocity]
  · exact hp.cos

private theorem leftUpper_cos_nonneg (s : ℝ) (hs : (5 / 8 : ℝ) ≤ s) :
    0 ≤ Real.cos (bPhase s) := by
  have ho := Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * s - 1 by linarith)
  have ht : (1 / 2 : ℝ) ≤ Real.smoothTransition (4 * s - 2) := by
    rw [← transition_half]
    exact Real.smoothTransition.monotone (by linarith)
  rw [bPhase_explicit, ho,
    show -Real.pi * (1 + Real.smoothTransition (4 * s - 2)) =
      -(Real.pi * Real.smoothTransition (4 * s - 2) + Real.pi) by ring,
    Real.cos_neg, Real.cos_add_pi]
  exact neg_nonneg.mpr (Real.cos_nonpos_of_pi_div_two_le_of_le
    (by nlinarith [Real.pi_pos])
    (by nlinarith [Real.pi_pos, Real.smoothTransition.le_one (4 * s - 2)]))

private theorem leftUpper_det_neg (s : ℝ) (hs : s ∈ Icc (5 / 8 : ℝ) 1) :
    det2 (leftUpperPiece s) (leftUpperVelocity s) < 0 := by
  have hy := leftUpper_cos_nonneg s hs.1
  have hx : -4 + 2 * s < 0 := by linarith [hs.2]
  have hd := bPhase_deriv_nonpos s
  have hsin := bPhase_sin_right_nonneg s (by linarith [hs.1])
  have hdy : 0 ≤ -Real.sin (bPhase s) * deriv bPhase s :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hsin) hd
  by_cases h : s < 3 / 4
  · have harg : 4 * s - 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith⟩
    have hp : deriv bPhase s < 0 := by
      rw [(bPhase_hasDerivAt s).deriv,
        transition_deriv_zero_of_one_le (4 * s - 1) (by linarith [hs.1]), zero_add]
      exact mul_neg_of_neg_of_pos (by nlinarith [Real.pi_pos])
        (transition_deriv_pos _ harg)
    have hspos : 0 < Real.sin (bPhase s) := by
      have ho := Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * s - 1 by linarith [hs.1])
      rw [bPhase_explicit, ho,
        show -Real.pi * (1 + Real.smoothTransition (4 * s - 2)) =
          -(Real.pi * Real.smoothTransition (4 * s - 2) + Real.pi) by ring,
        Real.sin_neg, Real.sin_add_pi, neg_neg]
      apply Real.sin_pos_of_pos_of_lt_pi
      · exact mul_pos Real.pi_pos (Real.smoothTransition.pos_of_pos harg.1)
      · nlinarith [Real.pi_pos, Real.smoothTransition.lt_one_of_lt_one harg.2]
    have hdypos : 0 < -Real.sin (bPhase s) * deriv bPhase s :=
      mul_pos_of_neg_of_neg (neg_neg_of_pos hspos) hp
    have hm := mul_neg_of_neg_of_pos hx hdypos
    simp [det2, leftUpperPiece, leftUpperVelocity]
    nlinarith
  · have ho1 := Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * s - 1 by linarith [hs.1])
    have ho2 := Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * s - 2 by linarith)
    have hc : Real.cos (bPhase s) = 1 := by
      rw [bPhase_explicit, ho1, ho2]
      rw [show -Real.pi * (1 + 1) = -(Real.pi + Real.pi) by ring, Real.cos_neg, Real.cos_add]
      simp
    have hm := mul_nonpos_of_nonpos_of_nonneg hx.le hdy
    simp [det2, leftUpperPiece, leftUpperVelocity, hc]
    nlinarith
private def euclideanSquare (p : Plane) : ℝ := p 0 ^ 2 + p 1 ^ 2

private theorem euclideanSquare_pos_x (p : Plane) (hx : p 0 ≠ 0) : 0 < euclideanSquare p :=
  add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)

private theorem euclideanSquare_pos_y (p : Plane) (hy : p 1 ≠ 0) : 0 < euclideanSquare p :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)

/-- 실제 좌표 도함수에서 극각 도함수를 공급한다. -/
private theorem atan_yx_hasDerivAt {γ : ℝ → Plane} {v : Plane} {s : ℝ}
    (hγ : HasDerivAt γ v s) (hx : γ s 0 ≠ 0) :
    HasDerivAt (fun r => Real.arctan (γ r 1 / γ r 0))
      (det2 (γ s) v / euclideanSquare (γ s)) s := by
  have h0 := hasDerivAt_pi.mp hγ 0
  have h1 := hasDerivAt_pi.mp hγ 1
  have hd : 1 + (γ s 1 / γ s 0) ^ 2 ≠ 0 := by positivity
  have hn := (euclideanSquare_pos_x (γ s) hx).ne'
  convert (h1.div h0 hx).arctan using 1
  dsimp [det2, euclideanSquare]
  field_simp [hx, hd, hn]

private theorem atan_xy_hasDerivAt {γ : ℝ → Plane} {v : Plane} {s : ℝ}
    (hγ : HasDerivAt γ v s) (hy : γ s 1 ≠ 0) :
    HasDerivAt (fun r => Real.arctan (γ r 0 / γ r 1))
      (-det2 (γ s) v / euclideanSquare (γ s)) s := by
  have h0 := hasDerivAt_pi.mp hγ 0
  have h1 := hasDerivAt_pi.mp hγ 1
  have hd : 1 + (γ s 0 / γ s 1) ^ 2 ≠ 0 := by positivity
  have hn := (euclideanSquare_pos_y (γ s) hy).ne'
  convert (h0.div h1 hy).arctan using 1
  dsimp [det2, euclideanSquare]
  field_simp [hy, hd, hn]; ring

private def leftUpperAngle (s : ℝ) : ℝ :=
  Real.pi + Real.arctan (leftUpperPiece s 1 / leftUpperPiece s 0)

private def upperLoopAngle (u : ℝ) : ℝ :=
  Real.pi / 2 - Real.arctan (upperLoopPiece u 0 / upperLoopPiece u 1)

private def rightLoopAngle (s : ℝ) : ℝ :=
  Real.arctan (rightLoopPiece s 1 / rightLoopPiece s 0)

private theorem leftUpperAngle_hasDerivAt (s : ℝ) (hs : s ∈ Icc (5 / 8 : ℝ) 1) :
    HasDerivAt leftUpperAngle
      (det2 (leftUpperPiece s) (leftUpperVelocity s) / euclideanSquare (leftUpperPiece s)) s := by
  have hx : leftUpperPiece s 0 ≠ 0 := by
    change -4 + 2 * s ≠ 0
    linarith [hs.2]
  exact (atan_yx_hasDerivAt (leftUpperPiece_hasDerivAt s) hx).const_add Real.pi

private theorem upperLoopAngle_hasDerivAt (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    HasDerivAt upperLoopAngle
      (det2 (upperLoopPiece u) (upperLoopVelocity u) / euclideanSquare (upperLoopPiece u)) u := by
  have hy : upperLoopPiece u 1 ≠ 0 := by
    have h := mul_nonneg (show 0 ≤ 1 - u by linarith [hu.2]) (Real.smoothTransition.nonneg u)
    change 1 + 4 * (1 - u) * Real.smoothTransition u ≠ 0
    nlinarith
  convert (hasDerivAt_const u (Real.pi / 2)).sub
    (atan_xy_hasDerivAt (upperLoopPiece_hasDerivAt u) hy) using 1
  · rfl
  · ring

private theorem rightLoopAngle_hasDerivAt (s : ℝ) :
    HasDerivAt rightLoopAngle
      (det2 (rightLoopPiece s) (rightLoopVelocity s) / euclideanSquare (rightLoopPiece s)) s := by
  have hx : rightLoopPiece s 0 ≠ 0 := by
    change 3 - Real.cos (bPhase (1 - s)) ≠ 0
    linarith [Real.cos_le_one (bPhase (1 - s))]
  exact atan_yx_hasDerivAt (rightLoopPiece_hasDerivAt s) hx

private theorem leftUpperAngle_strictAntiOn :
    StrictAntiOn leftUpperAngle (Icc (5 / 8 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact fun s hs => (leftUpperAngle_hasDerivAt s hs).continuousAt.continuousWithinAt
  · intro s hs
    have hc := interior_subset hs
    rw [(leftUpperAngle_hasDerivAt s hc).deriv]
    apply div_neg_of_neg_of_pos (leftUpper_det_neg s hc)
    apply euclideanSquare_pos_x
    change -4 + 2 * s ≠ 0
    linarith [hc.2]

private theorem upperLoopAngle_strictAntiOn :
    StrictAntiOn upperLoopAngle (Icc (0 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact fun u hu => (upperLoopAngle_hasDerivAt u hu).continuousAt.continuousWithinAt
  · intro u hu
    have hc := interior_subset hu
    rw [(upperLoopAngle_hasDerivAt u hc).deriv]
    apply div_neg_of_neg_of_pos (upperLoop_det_neg u hc)
    apply euclideanSquare_pos_y
    have h := mul_nonneg (show 0 ≤ 1 - u by linarith [hc.2]) (Real.smoothTransition.nonneg u)
    change 1 + 4 * (1 - u) * Real.smoothTransition u ≠ 0
    nlinarith

private theorem rightLoopAngle_strictAnti : StrictAnti rightLoopAngle := by
  apply strictAnti_of_deriv_neg
  intro s
  rw [(rightLoopAngle_hasDerivAt s).deriv]
  apply div_neg_of_neg_of_pos (rightLoop_det_neg s)
  apply euclideanSquare_pos_x
  change 3 - Real.cos (bPhase (1 - s)) ≠ 0
  linarith [Real.cos_le_one (bPhase (1 - s))]
private theorem bPhase_zero : bPhase 0 = 0 := by
  norm_num [bPhase_explicit, Real.smoothTransition, expNegInvGlue]

private theorem bPhase_one : bPhase 1 = -(2 * Real.pi) := by
  have h3 := Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 3)
  have h2 := Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2)
  rw [bPhase_explicit]
  norm_num [h3, h2]
  ring

private theorem bPhase_B : bPhase (5 / 8 : ℝ) = -(3 * Real.pi / 2) := by
  have h1 : Real.smoothTransition (4 * (5 / 8 : ℝ) - 1) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    norm_num
  have h2 : Real.smoothTransition (4 * (5 / 8 : ℝ) - 2) = 1 / 2 := by
    convert transition_half using 1; norm_num
  rw [bPhase_explicit, h1, h2]
  ring

private theorem bPhase_cos_one : Real.cos (bPhase 1) = 1 := by
  rw [bPhase_one, Real.cos_neg, Real.cos_two_pi]

private theorem bPhase_cos_B : Real.cos (bPhase (5 / 8 : ℝ)) = 0 := by
  rw [bPhase_B, show -(3 * Real.pi / 2) = -(Real.pi + Real.pi / 2) by ring,
    Real.cos_neg, Real.cos_add]
  simp

private theorem leftUpperAngle_one : leftUpperAngle 1 = Real.pi - Real.arctan (1 / 2 : ℝ) := by
  norm_num [leftUpperAngle, leftUpperPiece, bPhase_cos_one, Real.arctan_neg]
  ring

private theorem leftUpperAngle_B : leftUpperAngle (5 / 8 : ℝ) = Real.pi := by
  simp [leftUpperAngle, leftUpperPiece, bPhase_cos_B]

private theorem upperLoopAngle_zero : upperLoopAngle 0 = Real.pi - Real.arctan (1 / 2 : ℝ) := by
  have hi := Real.arctan_inv_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at hi
  norm_num [upperLoopAngle, upperLoopPiece, Real.arctan_neg]
  linarith

private theorem upperLoopAngle_one : upperLoopAngle 1 = Real.arctan (1 / 2 : ℝ) := by
  have hi := Real.arctan_inv_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at hi
  norm_num [upperLoopAngle, upperLoopPiece]
  linarith

private theorem rightLoopAngle_zero : rightLoopAngle 0 = Real.arctan (1 / 2 : ℝ) := by
  norm_num [rightLoopAngle, rightLoopPiece, bPhase_cos_one]

private theorem rightLoopAngle_one : rightLoopAngle 1 = -Real.arctan (1 / 2 : ℝ) := by
  norm_num [rightLoopAngle, rightLoopPiece, bPhase_zero, Real.arctan_neg]

/-- B1의 +π에서 B2의 -π까지 실제 닫힌 다섯 구간의 각도를 잇는다. -/
private def loopAngleClock (r : ℝ) : ℝ :=
  if r ≤ 1 then leftUpperAngle r else
  if r ≤ 3 then upperLoopAngle ((r - 1) / 2) else
  if r ≤ 4 then rightLoopAngle (r - 3) else
  if r ≤ 6 then -upperLoopAngle ((6 - r) / 2) else
  -leftUpperAngle (7 - r)

private theorem loopAngleClock_left (r : ℝ) (hr : r ∈ Icc (5 / 8 : ℝ) 1) :
    loopAngleClock r = leftUpperAngle r := by
  simp [loopAngleClock, hr.2]

private theorem loopAngleClock_upper (r : ℝ) (hr : r ∈ Icc (1 : ℝ) 3) :
    loopAngleClock r = upperLoopAngle ((r - 1) / 2) := by
  by_cases he : r = 1
  · subst r
    norm_num [loopAngleClock, leftUpperAngle_one, upperLoopAngle_zero]
  · simp [loopAngleClock, show ¬r ≤ 1 from not_le.mpr (lt_of_le_of_ne hr.1 (Ne.symm he)), hr.2]

private theorem loopAngleClock_right (r : ℝ) (hr : r ∈ Icc (3 : ℝ) 4) :
    loopAngleClock r = rightLoopAngle (r - 3) := by
  by_cases he : r = 3
  · subst r
    norm_num [loopAngleClock, upperLoopAngle_one, rightLoopAngle_zero]
  · simp [loopAngleClock, show ¬r ≤ 1 by linarith [hr.1],
      show ¬r ≤ 3 from not_le.mpr (lt_of_le_of_ne hr.1 (Ne.symm he)), hr.2]

private theorem loopAngleClock_lower (r : ℝ) (hr : r ∈ Icc (4 : ℝ) 6) :
    loopAngleClock r = -upperLoopAngle ((6 - r) / 2) := by
  by_cases he : r = 4
  · subst r
    norm_num [loopAngleClock, rightLoopAngle_one, upperLoopAngle_one]
  · simp [loopAngleClock, show ¬r ≤ 1 by linarith [hr.1],
      show ¬r ≤ 3 by linarith [hr.1], show ¬r ≤ 4 from not_le.mpr (lt_of_le_of_ne hr.1 (Ne.symm he)), hr.2]

private theorem loopAngleClock_last (r : ℝ) (hr : r ∈ Icc (6 : ℝ) (51 / 8)) :
    loopAngleClock r = -leftUpperAngle (7 - r) := by
  by_cases he : r = 6
  · subst r
    norm_num [loopAngleClock, upperLoopAngle_zero, leftUpperAngle_one]
  · simp [loopAngleClock, show ¬r ≤ 1 by linarith [hr.1],
      show ¬r ≤ 3 by linarith [hr.1], show ¬r ≤ 4 by linarith [hr.1],
      show ¬r ≤ 6 from not_le.mpr (lt_of_le_of_ne hr.1 (Ne.symm he))]

private theorem loopAngleClock_B1 : loopAngleClock (5 / 8 : ℝ) = Real.pi := by
  norm_num [loopAngleClock, leftUpperAngle_B]

private theorem loopAngleClock_B2 : loopAngleClock (51 / 8 : ℝ) = -Real.pi := by
  norm_num [loopAngleClock, leftUpperAngle_B]

private theorem strictAntiOn_closed_glue {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hl : StrictAntiOn f (Icc a b))
    (hr : StrictAntiOn f (Icc b c)) : StrictAntiOn f (Icc a c) := by
  intro x hx y hy hxy
  by_cases hxb : x ≤ b
  · by_cases hyb : y ≤ b
    · exact hl ⟨hx.1, hxb⟩ ⟨hy.1, hyb⟩ hxy
    · by_cases he : x = b
      · subst x
        exact hr ⟨le_rfl, hbc⟩ ⟨by linarith, hy.2⟩ hxy
      · exact lt_of_le_of_lt (hr.antitoneOn ⟨le_rfl, hbc⟩ ⟨by linarith, hy.2⟩ (by linarith))
          (hl ⟨hx.1, hxb⟩ ⟨hab, le_rfl⟩ (lt_of_le_of_ne hxb he))
  · exact hr ⟨by linarith, hx.2⟩ ⟨by linarith, hy.2⟩ hxy

private theorem continuousOn_closed_glue {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hl : ContinuousOn f (Icc a b))
    (hr : ContinuousOn f (Icc b c)) : ContinuousOn f (Icc a c) := by
  rw [← Icc_union_Icc_eq_Icc hab hbc]
  exact hl.union_of_isClosed hr isClosed_Icc isClosed_Icc
private theorem loopAngleClock_continuousOn :
    ContinuousOn loopAngleClock (Icc (5 / 8 : ℝ) (51 / 8)) := by
  have h1 : ContinuousOn loopAngleClock (Icc (5 / 8 : ℝ) 1) := by
    have h : ContinuousOn leftUpperAngle (Icc (5 / 8 : ℝ) 1) :=
      fun r hr => (leftUpperAngle_hasDerivAt r hr).continuousAt.continuousWithinAt
    exact h.congr (fun r hr => loopAngleClock_left r hr)
  have h2 : ContinuousOn loopAngleClock (Icc (1 : ℝ) 3) := by
    have h : ContinuousOn (fun r : ℝ => upperLoopAngle ((r - 1) / 2)) (Icc (1 : ℝ) 3) := by
      intro r hr
      have hu : (r - 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      exact ((upperLoopAngle_hasDerivAt _ hu).comp r
        (((hasDerivAt_id r).sub_const 1).div_const 2)).continuousAt.continuousWithinAt
    exact h.congr (fun r hr => loopAngleClock_upper r hr)
  have h3 : ContinuousOn loopAngleClock (Icc (3 : ℝ) 4) := by
    have h : ContinuousOn (fun r : ℝ => rightLoopAngle (r - 3)) (Icc (3 : ℝ) 4) := by
      intro r hr
      have hp := (rightLoopAngle_hasDerivAt (r - 3)).comp r ((hasDerivAt_id r).sub_const 3)
      simpa only [Function.comp_def, id_eq] using hp.continuousAt.continuousWithinAt (s := Icc (3 : ℝ) 4)
    exact h.congr (fun r hr => loopAngleClock_right r hr)
  have h4 : ContinuousOn loopAngleClock (Icc (4 : ℝ) 6) := by
    have h : ContinuousOn (fun r : ℝ => -upperLoopAngle ((6 - r) / 2)) (Icc (4 : ℝ) 6) := by
      intro r hr
      have hu : (6 - r) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
      exact ((upperLoopAngle_hasDerivAt _ hu).neg.comp r
        (((hasDerivAt_const r (6 : ℝ)).sub (hasDerivAt_id r)).div_const 2)).continuousAt.continuousWithinAt
    exact h.congr (fun r hr => loopAngleClock_lower r hr)
  have h5 : ContinuousOn loopAngleClock (Icc (6 : ℝ) (51 / 8)) := by
    have h : ContinuousOn (fun r : ℝ => -leftUpperAngle (7 - r)) (Icc (6 : ℝ) (51 / 8)) := by
      intro r hr
      have hu : 7 - r ∈ Icc (5 / 8 : ℝ) 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
      exact ((leftUpperAngle_hasDerivAt _ hu).neg.comp r
        ((hasDerivAt_const r (7 : ℝ)).sub (hasDerivAt_id r))).continuousAt.continuousWithinAt
    exact h.congr (fun r hr => loopAngleClock_last r hr)
  have h13 := continuousOn_closed_glue (by norm_num : (5 / 8 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 3) h1 h2
  have h14 := continuousOn_closed_glue (by norm_num : (5 / 8 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 4) h13 h3
  have h16 := continuousOn_closed_glue (by norm_num : (5 / 8 : ℝ) ≤ 4) (by norm_num : (4 : ℝ) ≤ 6) h14 h4
  exact continuousOn_closed_glue (by norm_num : (5 / 8 : ℝ) ≤ 6) (by norm_num : (6 : ℝ) ≤ 51 / 8) h16 h5

private theorem loopAngleClock_strictAntiOn :
    StrictAntiOn loopAngleClock (Icc (5 / 8 : ℝ) (51 / 8)) := by
  have h1 : StrictAntiOn loopAngleClock (Icc (5 / 8 : ℝ) 1) := by
    intro r hr s hs hrs
    rw [loopAngleClock_left r hr, loopAngleClock_left s hs]
    exact leftUpperAngle_strictAntiOn hr hs hrs
  have h2 : StrictAntiOn loopAngleClock (Icc (1 : ℝ) 3) := by
    intro r hr s hs hrs
    rw [loopAngleClock_upper r hr, loopAngleClock_upper s hs]
    exact upperLoopAngle_strictAntiOn
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
      ⟨by linarith [hs.1], by linarith [hs.2]⟩ (by linarith)
  have h3 : StrictAntiOn loopAngleClock (Icc (3 : ℝ) 4) := by
    intro r hr s hs hrs
    rw [loopAngleClock_right r hr, loopAngleClock_right s hs]
    exact rightLoopAngle_strictAnti (by linarith)
  have h4 : StrictAntiOn loopAngleClock (Icc (4 : ℝ) 6) := by
    intro r hr s hs hrs
    rw [loopAngleClock_lower r hr, loopAngleClock_lower s hs]
    apply neg_lt_neg
    exact upperLoopAngle_strictAntiOn
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
      ⟨by linarith [hr.2], by linarith [hr.1]⟩ (by linarith)
  have h5 : StrictAntiOn loopAngleClock (Icc (6 : ℝ) (51 / 8)) := by
    intro r hr s hs hrs
    rw [loopAngleClock_last r hr, loopAngleClock_last s hs]
    apply neg_lt_neg
    exact leftUpperAngle_strictAntiOn
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
      ⟨by linarith [hr.2], by linarith [hr.1]⟩ (by linarith)
  have h13 := strictAntiOn_closed_glue (by norm_num : (5 / 8 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 3) h1 h2
  have h14 := strictAntiOn_closed_glue (by norm_num : (5 / 8 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 4) h13 h3
  have h16 := strictAntiOn_closed_glue (by norm_num : (5 / 8 : ℝ) ≤ 4) (by norm_num : (4 : ℝ) ≤ 6) h14 h4
  exact strictAntiOn_closed_glue (by norm_num : (5 / 8 : ℝ) ≤ 6) (by norm_num : (6 : ℝ) ≤ 51 / 8) h16 h5

private theorem loopAngleClock_image :
    loopAngleClock '' Icc (5 / 8 : ℝ) (51 / 8) = Icc (-Real.pi) Real.pi := by
  have h := loopAngleClock_continuousOn.image_Icc_of_antitoneOn
    (by norm_num : (5 / 8 : ℝ) ≤ 51 / 8) loopAngleClock_strictAntiOn.antitoneOn
  simpa [loopAngleClock_B1, loopAngleClock_B2] using h
private abbrev LoopClock := Icc (5 / 8 : ℝ) (51 / 8)

private def loopDirection (r : LoopClock) : Circle := Circle.exp (loopAngleClock r.val)

private theorem loopDirection_continuous : Continuous loopDirection :=
  Circle.exp.continuous.comp loopAngleClock_continuousOn.domRestrict

private theorem loopDirection_surjective : Surjective loopDirection := by
  intro z
  have hz : (z : ℂ).arg ∈ Icc (-Real.pi) Real.pi :=
    ⟨(Complex.arg_mem_Ioc (z : ℂ)).1.le, (Complex.arg_mem_Ioc (z : ℂ)).2⟩
  rw [← loopAngleClock_image] at hz
  obtain ⟨r, hr, he⟩ := hz
  refine ⟨⟨r, hr⟩, ?_⟩
  change Circle.exp (loopAngleClock r) = z
  rw [he]
  exact Circle.exp_arg z

private theorem bounded_angle_exp_fiber (x y : ℝ)
    (hx : x ∈ Icc (-Real.pi) Real.pi) (hy : y ∈ Icc (-Real.pi) Real.pi)
    (he : Circle.exp x = Circle.exp y) :
    x = y ∨ (x = Real.pi ∧ y = -Real.pi) ∨ (x = -Real.pi ∧ y = Real.pi) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp he
  have hp : 0 < 2 * Real.pi := by nlinarith [Real.pi_pos]
  have hl : (-1 : ℝ) ≤ (m : ℝ) := (mul_le_mul_iff_right₀ hp).mp
    (show (2 * Real.pi) * (-1 : ℝ) ≤ (2 * Real.pi) * (m : ℝ) by linarith [hx.1, hy.2])
  have hu : (m : ℝ) ≤ 1 := (mul_le_mul_iff_right₀ hp).mp
    (show (2 * Real.pi) * (m : ℝ) ≤ (2 * Real.pi) * (1 : ℝ) by linarith [hx.2, hy.1])
  have hli : (-1 : ℤ) ≤ m := by exact_mod_cast hl
  have hui : m ≤ (1 : ℤ) := by exact_mod_cast hu
  interval_cases m
  · right; right
    norm_num at hm
    constructor <;> linarith [hx.1, hy.2]
  · left
    simpa using hm
  · right; left
    norm_num at hm
    constructor <;> linarith [hx.2, hy.1]

private theorem loopAngleClock_mem (r : LoopClock) :
    loopAngleClock r.val ∈ Icc (-Real.pi) Real.pi := by
  rw [← loopAngleClock_image]
  exact mem_image_of_mem loopAngleClock r.property

private theorem loopDirection_fiber (r s : LoopClock) (he : loopDirection r = loopDirection s) :
    r = s ∨ (r.val = 5 / 8 ∧ s.val = 51 / 8) ∨ (r.val = 51 / 8 ∧ s.val = 5 / 8) := by
  obtain h | h | h := bounded_angle_exp_fiber _ _ (loopAngleClock_mem r) (loopAngleClock_mem s) he
  · exact Or.inl (Subtype.ext (loopAngleClock_strictAntiOn.injOn r.property s.property h))
  · right; left
    constructor
    · exact loopAngleClock_strictAntiOn.injOn r.property (by norm_num : (5 / 8 : ℝ) ∈ Icc (5 / 8 : ℝ) (51 / 8))
        (h.1.trans loopAngleClock_B1.symm)
    · exact loopAngleClock_strictAntiOn.injOn s.property (by norm_num : (51 / 8 : ℝ) ∈ Icc (5 / 8 : ℝ) (51 / 8))
        (h.2.trans loopAngleClock_B2.symm)
  · right; right
    constructor
    · exact loopAngleClock_strictAntiOn.injOn r.property (by norm_num : (51 / 8 : ℝ) ∈ Icc (5 / 8 : ℝ) (51 / 8))
        (h.1.trans loopAngleClock_B2.symm)
    · exact loopAngleClock_strictAntiOn.injOn s.property (by norm_num : (5 / 8 : ℝ) ∈ Icc (5 / 8 : ℝ) (51 / 8))
        (h.2.trans loopAngleClock_B1.symm)

private theorem actual_B_clock_curve_eq :
    afterRIII.curve (clockPoint (5 / 8 : ℝ)) = afterRIII.curve (clockPoint (51 / 8 : ℝ)) := by
  rw [after_left_upper _ (by norm_num : (5 / 8 : ℝ) ∈ Icc (5 / 8 : ℝ) 1),
    after_left_lower _ (by norm_num : (51 / 8 : ℝ) ∈ Icc (6 : ℝ) (51 / 8))]
  norm_num [bPhase_cos_B]

private theorem loopDirection_fiber_curve (r s : LoopClock) (he : loopDirection r = loopDirection s) :
    afterRIII.curve (clockPoint r.val) = afterRIII.curve (clockPoint s.val) := by
  obtain h | h | h := loopDirection_fiber r s he
  · subst s
    rfl
  · rw [h.1, h.2]
    exact actual_B_clock_curve_eq
  · rw [h.1, h.2]
    exact actual_B_clock_curve_eq.symm

private theorem euclideanSquare_pos (p : Plane) (hp : p ≠ 0) : 0 < euclideanSquare p := by
  by_cases hx : p 0 = 0
  · apply euclideanSquare_pos_y
    intro hy
    apply hp
    ext j
    fin_cases j
    · exact hx
    · exact hy
  · exact euclideanSquare_pos_x p hx

private def loopClockAt (z : Circle) : LoopClock := Classical.choose (loopDirection_surjective z)

private theorem loopDirection_loopClockAt (z : Circle) : loopDirection (loopClockAt z) = z :=
  Classical.choose_spec (loopDirection_surjective z)

/-- Actual five-piece 각도의 원상에서 실제 곡선의 Euclidean radius를 선택한다. -/
def loopRadius (z : Circle) : ℝ :=
  Real.sqrt (euclideanSquare (afterRIII.curve (clockPoint (loopClockAt z).val)))

theorem loopRadius_pos (z : Circle) : 0 < loopRadius z := by
  apply Real.sqrt_pos.mpr
  exact euclideanSquare_pos _ (actual_loop_clock_ne_zero _ (loopClockAt z).property)

private theorem loopRadius_direction (r : LoopClock) :
    loopRadius (loopDirection r) = Real.sqrt (euclideanSquare (afterRIII.curve (clockPoint r.val))) := by
  unfold loopRadius
  rw [loopDirection_fiber_curve (loopClockAt (loopDirection r)) r (loopDirection_loopClockAt _)]

private theorem actual_loop_clock_continuous : Continuous (fun r : ℝ => afterRIII.curve (clockPoint r)) := by
  change Continuous (afterRIII.curve ∘ fun r : ℝ => Circle.exp (2 * Real.pi / 28 * r))
  exact afterRIII.smooth.continuous.comp
    (Circle.exp.continuous.comp (continuous_const.mul continuous_id))

private theorem loopLength_continuous :
    Continuous (fun r : LoopClock => Real.sqrt (euclideanSquare (afterRIII.curve (clockPoint r.val)))) := by
  have hq : Continuous euclideanSquare := by unfold euclideanSquare; fun_prop
  exact Real.continuous_sqrt.comp (hq.comp (actual_loop_clock_continuous.comp continuous_subtype_val))

theorem loopRadius_continuous : Continuous loopRadius := by
  apply (Topology.IsQuotientMap.of_surjective_continuous
    loopDirection_surjective loopDirection_continuous).continuous_iff.mpr
  simpa only [Function.comp_def, loopRadius_direction] using loopLength_continuous
private def planeLength (p : Plane) : ℝ := Real.sqrt (euclideanSquare p)

private def polarPoint (R θ : ℝ) : Plane := ![R * Real.cos θ, R * Real.sin θ]

private def reflectY (p : Plane) : Plane := ![p 0, -p 1]

private theorem planeLength_neg (p : Plane) : planeLength (-p) = planeLength p := by
  simp [planeLength, euclideanSquare]

private theorem planeLength_reflectY (p : Plane) : planeLength (reflectY p) = planeLength p := by
  simp [planeLength, euclideanSquare, reflectY]

private theorem polarPoint_pi_add (R θ : ℝ) : polarPoint R (Real.pi + θ) = -polarPoint R θ := by
  ext j
  fin_cases j <;> simp [polarPoint, Real.cos_add, Real.sin_add]

private theorem reflectY_polarPoint (R θ : ℝ) : reflectY (polarPoint R θ) = polarPoint R (-θ) := by
  ext j
  fin_cases j <;> simp [reflectY, polarPoint, Real.cos_neg, Real.sin_neg]

private theorem sqrt_ratio (x y : ℝ) (hx : 0 < x) :
    Real.sqrt (1 + (y / x) ^ 2) = Real.sqrt (x ^ 2 + y ^ 2) / x := by
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (div_nonneg (Real.sqrt_nonneg _) hx.le)).mp
  rw [Real.sq_sqrt (by positivity : 0 ≤ 1 + (y / x) ^ 2)]
  simp only [div_pow]
  rw [Real.sq_sqrt (by positivity : 0 ≤ x ^ 2 + y ^ 2)]
  field_simp [hx.ne']

private theorem polar_atan_x_pos (p : Plane) (hx : 0 < p 0) :
    p = polarPoint (planeLength p) (Real.arctan (p 1 / p 0)) := by
  have hs := sqrt_ratio (p 0) (p 1) hx
  have hL : Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (euclideanSquare_pos_x p hx.ne')).ne'
  ext j
  fin_cases j
  · change p 0 = planeLength p * Real.cos (Real.arctan (p 1 / p 0))
    rw [Real.cos_arctan, hs]
    dsimp [planeLength, euclideanSquare]
    field_simp [hx.ne', hL]
  · change p 1 = planeLength p * Real.sin (Real.arctan (p 1 / p 0))
    rw [Real.sin_arctan, hs]
    dsimp [planeLength, euclideanSquare]
    field_simp [hx.ne', hL]

private theorem polar_atan_x_neg (p : Plane) (hx : p 0 < 0) :
    p = polarPoint (planeLength p) (Real.pi + Real.arctan (p 1 / p 0)) := by
  have h := polar_atan_x_pos (-p) (show 0 < (-p) 0 by simpa using neg_pos.mpr hx)
  simp only [Pi.neg_apply, neg_div_neg_eq, planeLength_neg] at h
  rw [polarPoint_pi_add]
  simpa using congrArg (fun q : Plane => -q) h

private theorem polar_atan_y_pos (p : Plane) (hy : 0 < p 1) :
    p = polarPoint (planeLength p) (Real.pi / 2 - Real.arctan (p 0 / p 1)) := by
  have hs : Real.sqrt (1 + (p 0 / p 1) ^ 2) = Real.sqrt (p 0 ^ 2 + p 1 ^ 2) / p 1 := by
    simpa only [add_comm] using sqrt_ratio (p 1) (p 0) hy
  have hL : Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (euclideanSquare_pos_y p hy.ne')).ne'
  ext j
  fin_cases j
  · change p 0 = planeLength p * Real.cos (Real.pi / 2 - Real.arctan (p 0 / p 1))
    rw [Real.cos_pi_div_two_sub, Real.sin_arctan, hs]
    dsimp [planeLength, euclideanSquare]
    field_simp [hy.ne', hL]
  · change p 1 = planeLength p * Real.sin (Real.pi / 2 - Real.arctan (p 0 / p 1))
    rw [Real.sin_pi_div_two_sub, Real.cos_arctan, hs]
    dsimp [planeLength, euclideanSquare]
    field_simp [hy.ne', hL]

private theorem leftUpper_polar (s : ℝ) (hs : s ∈ Icc (5 / 8 : ℝ) 1) :
    leftUpperPiece s = polarPoint (planeLength (leftUpperPiece s)) (leftUpperAngle s) := by
  apply polar_atan_x_neg
  change -4 + 2 * s < 0
  linarith [hs.2]

private theorem upperLoop_polar (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    upperLoopPiece u = polarPoint (planeLength (upperLoopPiece u)) (upperLoopAngle u) := by
  apply polar_atan_y_pos
  have hb := mul_nonneg (show 0 ≤ 1 - u by linarith [hu.2]) (Real.smoothTransition.nonneg u)
  change 0 < 1 + 4 * (1 - u) * Real.smoothTransition u
  nlinarith

private theorem rightLoop_polar (s : ℝ) :
    rightLoopPiece s = polarPoint (planeLength (rightLoopPiece s)) (rightLoopAngle s) := by
  apply polar_atan_x_pos
  change 0 < 3 - Real.cos (bPhase (1 - s))
  linarith [Real.cos_le_one (bPhase (1 - s))]

private theorem lowerLoop_polar (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    lowerLoopPiece u = polarPoint (planeLength (lowerLoopPiece u)) (-upperLoopAngle u) := by
  change reflectY (upperLoopPiece u) =
    polarPoint (planeLength (reflectY (upperLoopPiece u))) (-upperLoopAngle u)
  rw [planeLength_reflectY, ← reflectY_polarPoint]
  exact congrArg reflectY (upperLoop_polar u hu)
private theorem after_right_piece (r : ℝ) (hr : r ∈ Icc (3 : ℝ) 4) :
    afterRIII.curve (clockPoint r) = rightLoopPiece (r - 3) := by
  rw [after_right r hr]
  have he : 1 - (r - 3) = 4 - r := by ring
  ext j
  fin_cases j
  · simp [rightLoopPiece, he]
  · simp [rightLoopPiece]
    ring

private theorem after_last_piece (r : ℝ) (hr : r ∈ Icc (6 : ℝ) (51 / 8)) :
    afterRIII.curve (clockPoint r) = reflectY (leftUpperPiece (7 - r)) := by
  rw [after_left_lower r hr]
  ext j
  fin_cases j
  · simp [reflectY, leftUpperPiece]
    ring
  · simp [reflectY, leftUpperPiece]

/-- Whole actual CLOSED loop에 대한 실제 Euclidean polar 좌표 equality. -/
private theorem actual_loop_polar (r : ℝ) (hr : r ∈ Icc (5 / 8 : ℝ) (51 / 8)) :
    afterRIII.curve (clockPoint r) =
      polarPoint (planeLength (afterRIII.curve (clockPoint r))) (loopAngleClock r) := by
  by_cases h1 : r ≤ 1
  · have hc : r ∈ Icc (5 / 8 : ℝ) 1 := ⟨hr.1, h1⟩
    rw [after_left_upper r hc, loopAngleClock_left r hc]
    exact leftUpper_polar r hc
  · by_cases h3 : r ≤ 3
    · have hc : r ∈ Icc (1 : ℝ) 3 := ⟨le_of_not_ge h1, h3⟩
      rw [after_upper_connector r hc, loopAngleClock_upper r hc]
      exact upperLoop_polar _ ⟨by linarith [hc.1], by linarith [hc.2]⟩
    · by_cases h4 : r ≤ 4
      · have hc : r ∈ Icc (3 : ℝ) 4 := ⟨le_of_not_ge h3, h4⟩
        rw [after_right_piece r hc, loopAngleClock_right r hc]
        exact rightLoop_polar _
      · by_cases h6 : r ≤ 6
        · have hc : r ∈ Icc (4 : ℝ) 6 := ⟨le_of_not_ge h4, h6⟩
          rw [after_lower_connector r hc, loopAngleClock_lower r hc]
          exact lowerLoop_polar _ ⟨by linarith [hc.2], by linarith [hc.1]⟩
        · have hc : r ∈ Icc (6 : ℝ) (51 / 8) := ⟨le_of_not_ge h6, hr.2⟩
          rw [after_last_piece r hc, loopAngleClock_last r hc, planeLength_reflectY,
            ← reflectY_polarPoint]
          exact congrArg reflectY (leftUpper_polar _ ⟨by linarith [hc.2], by linarith [hc.1]⟩)

private theorem actual_loop_radius_polar (r : LoopClock) :
    afterRIII.curve (clockPoint r.val) =
      polarPoint (loopRadius (loopDirection r)) (loopAngleClock r.val) := by
  simpa only [loopRadius_direction, planeLength] using actual_loop_polar r.val r.property

private theorem loopRadius_negative_axis : loopRadius (Circle.exp Real.pi) = 11 / 4 := by
  have hr : (5 / 8 : ℝ) ∈ Icc (5 / 8 : ℝ) (51 / 8) := by norm_num
  have h := loopRadius_direction ⟨5 / 8, hr⟩
  change loopRadius (Circle.exp (loopAngleClock (5 / 8))) = _ at h
  rw [loopAngleClock_B1,
    after_left_upper _ (by norm_num : (5 / 8 : ℝ) ∈ Icc (5 / 8 : ℝ) 1)] at h
  norm_num [euclideanSquare, bPhase_cos_B, Real.sqrt_div] at h
  exact h
private theorem planeLength_continuous : Continuous planeLength := by
  unfold planeLength euclideanSquare
  fun_prop

private theorem planeLength_zero : planeLength (0 : Plane) = 0 := by
  simp [planeLength, euclideanSquare]

private theorem planeLength_pos (p : Plane) (hp : p ≠ 0) : 0 < planeLength p :=
  Real.sqrt_pos.mpr (euclideanSquare_pos p hp)

private def planeComplex (p : Plane) : ℂ := ⟨p 0, p 1⟩

private theorem planeComplex_continuous : Continuous planeComplex := by
  unfold planeComplex
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

private theorem planeLength_eq_norm (p : Plane) : planeLength p = ‖planeComplex p‖ := by
  simp [planeLength, euclideanSquare, planeComplex, Complex.norm_def, Complex.normSq_apply, pow_two]

private theorem planeComplex_injective : Injective planeComplex := by
  intro p q he
  have hx := congrArg Complex.re he
  have hy := congrArg Complex.im he
  ext j
  fin_cases j
  · exact hx
  · exact hy

private def planeDirection (p : Plane) : Circle := Circle.exp (planeComplex p).arg

private theorem planeDirection_normalized (p : Plane) (hp : p ≠ 0) :
    (planeDirection p : ℂ) = planeComplex p / (planeLength p : ℂ) := by
  have hL : (planeLength p : ℂ) ≠ 0 := by exact_mod_cast (planeLength_pos p hp).ne'
  apply (eq_div_iff hL).mpr
  change Complex.exp ((planeComplex p).arg * Complex.I) * (planeLength p : ℂ) = planeComplex p
  rw [planeLength_eq_norm, mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I (planeComplex p)

private theorem planeDirection_continuousAt (p : Plane) (hp : p ≠ 0) :
    ContinuousAt planeDirection p := by
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  change ContinuousAt (fun q : Plane => (planeDirection q : ℂ)) p
  have hL : (planeLength p : ℂ) ≠ 0 := by exact_mod_cast (planeLength_pos p hp).ne'
  have h : ContinuousAt (fun q : Plane => planeComplex q / (planeLength q : ℂ)) p :=
    planeComplex_continuous.continuousAt.div
      (Complex.continuous_ofReal.comp planeLength_continuous).continuousAt hL
  apply h.congr_of_eventuallyEq
  have hn : ∀ᶠ q : Plane in 𝓝 p, q ≠ 0 :=
    isClosed_singleton.isOpen_compl.mem_nhds (by simpa using hp)
  filter_upwards [hn] with q hq
  exact planeDirection_normalized q hq

private theorem planeLength_polarPoint (R θ : ℝ) : planeLength (polarPoint R θ) = |R| := by
  have he : (R * Real.cos θ) ^ 2 + (R * Real.sin θ) ^ 2 = R ^ 2 := by
    calc
      _ = R ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = R ^ 2 := by rw [Real.cos_sq_add_sin_sq]; ring
  simpa only [planeLength, euclideanSquare, polarPoint, Matrix.cons_val_zero,
    Matrix.cons_val_one, he] using Real.sqrt_sq_eq_abs R

private theorem planeComplex_polarPoint (R θ : ℝ) :
    planeComplex (polarPoint R θ) = (R : ℂ) * (Circle.exp θ : ℂ) := by
  apply Complex.ext <;> simp [planeComplex, polarPoint, Circle.coe_exp, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

private theorem planeDirection_polarPoint (R θ : ℝ) (hR : 0 < R) :
    planeDirection (polarPoint R θ) = Circle.exp θ := by
  have hp : polarPoint R θ ≠ 0 := by
    intro he
    have h := congrArg planeLength he
    rw [planeLength_polarPoint, planeLength_zero, abs_of_pos hR] at h
    linarith
  apply Subtype.ext
  rw [planeDirection_normalized _ hp, planeComplex_polarPoint, planeLength_polarPoint, abs_of_pos hR]
  have hc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  field_simp [hc]

private theorem actual_loop_direction (r : LoopClock) :
    planeDirection (afterRIII.curve (clockPoint r.val)) = loopDirection r := by
  rw [actual_loop_radius_polar]
  exact planeDirection_polarPoint _ _ (loopRadius_pos _)

private theorem loopRadius_uniform_positive : ∃ m : ℝ, 0 < m ∧ ∀ z : Circle, m ≤ loopRadius z := by
  obtain ⟨m, hm, h⟩ := isCompact_univ.exists_forall_le' loopRadius_continuous.continuousOn
    (fun z _ => loopRadius_pos z)
  exact ⟨m, hm, fun z => h z (mem_univ z)⟩

/-- 원점에서도 total 정의하고 실제 uniform positive radius로 연속성을 증명한다. -/
def radialGauge (p : Plane) : ℝ := planeLength p / loopRadius (planeDirection p)

private theorem radialGauge_zero : radialGauge (0 : Plane) = 0 := by
  simp [radialGauge, planeLength_zero]

private theorem radialGauge_nonneg (p : Plane) : 0 ≤ radialGauge p :=
  div_nonneg (Real.sqrt_nonneg _) (loopRadius_pos _).le

theorem radialGauge_continuous : Continuous radialGauge := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : p = 0
  · subst p
    obtain ⟨m, hm, h⟩ := loopRadius_uniform_positive
    have hbound : ∀ q : Plane, radialGauge q ≤ planeLength q / m := by
      intro q
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hm (h _)
    have hL : Tendsto (fun q : Plane => planeLength q / m) (𝓝 (0 : Plane)) (𝓝 0) := by
      simpa [planeLength_zero] using (planeLength_continuous.continuousAt (x := (0 : Plane))).tendsto.div_const m
    simpa only [ContinuousAt, radialGauge_zero] using squeeze_zero radialGauge_nonneg hbound hL
  · exact planeLength_continuous.continuousAt.div
      (loopRadius_continuous.continuousAt.comp (planeDirection_continuousAt p hp))
      (loopRadius_pos _).ne'

private theorem actual_loop_gauge_one (r : LoopClock) :
    radialGauge (afterRIII.curve (clockPoint r.val)) = 1 := by
  rw [radialGauge, actual_loop_direction, actual_loop_radius_polar, planeLength_polarPoint,
    abs_of_pos (loopRadius_pos _)]
  exact div_self (loopRadius_pos _).ne'

/-- 실제 positive continuous radius의 star region이며 global smooth chart는 별도 출력이다. -/
def monogon : Set Plane := {p | radialGauge p < 1}

theorem monogon_nonempty : (0 : Plane) ∈ monogon := by
  change radialGauge 0 < 1
  rw [radialGauge_zero]
  norm_num
private theorem plane_polar_arg (p : Plane) :
    p = polarPoint (planeLength p) (planeComplex p).arg := by
  ext j
  fin_cases j
  · change p 0 = planeLength p * Real.cos (planeComplex p).arg
    rw [planeLength_eq_norm]
    exact (Complex.norm_mul_cos_arg (planeComplex p)).symm
  · change p 1 = planeLength p * Real.sin (planeComplex p).arg
    rw [planeLength_eq_norm]
    exact (Complex.norm_mul_sin_arg (planeComplex p)).symm

private theorem polarPoint_eq_of_exp_eq (R θ ψ : ℝ) (h : Circle.exp θ = Circle.exp ψ) :
    polarPoint R θ = polarPoint R ψ := by
  apply planeComplex_injective
  rw [planeComplex_polarPoint, planeComplex_polarPoint, h]

private theorem radialGauge_eq_one_iff (p : Plane) :
    radialGauge p = 1 ↔ ∃ r : LoopClock, p = afterRIII.curve (clockPoint r.val) := by
  constructor
  · intro hp
    have hL : planeLength p = loopRadius (planeDirection p) := by
      simpa only [one_mul] using
        (div_eq_iff (loopRadius_pos (planeDirection p)).ne').mp hp
    obtain ⟨r, hr⟩ := loopDirection_surjective (planeDirection p)
    refine ⟨r, ?_⟩
    have hangle : Circle.exp (planeComplex p).arg = Circle.exp (loopAngleClock r.val) := hr.symm
    calc
      p = polarPoint (planeLength p) (planeComplex p).arg := plane_polar_arg p
      _ = polarPoint (loopRadius (planeDirection p)) (planeComplex p).arg := by rw [hL]
      _ = polarPoint (loopRadius (loopDirection r)) (loopAngleClock r.val) := by
        rw [hr]
        exact polarPoint_eq_of_exp_eq _ _ _ hangle
      _ = afterRIII.curve (clockPoint r.val) := (actual_loop_radius_polar r).symm
  · rintro ⟨r, rfl⟩
    exact actual_loop_gauge_one r

/-- 원하는 boundary를 입력하지 않고 actual five-piece radius로 실제 closed loop 경계를 공급한다. -/
theorem loop_boundary :
    Set.range (fun t : Icc (0 : ℝ) 1 => M1TriangleReplacement.loopCurve t.val) =
      {p : Plane | radialGauge p = 1} := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    have hr : 5 / 8 + (23 / 4) * t.val ∈ Icc (5 / 8 : ℝ) (51 / 8) :=
      ⟨by linarith [t.property.1], by linarith [t.property.2]⟩
    change radialGauge (afterRIII.curve (clockPoint (5 / 8 + (23 / 4) * t.val))) = 1
    exact actual_loop_gauge_one ⟨_, hr⟩
  · intro hp
    obtain ⟨r, hr⟩ := (radialGauge_eq_one_iff p).mp hp
    let t : ℝ := (4 / 23) * (r.val - 5 / 8)
    have ht : t ∈ Icc (0 : ℝ) 1 := by
      dsimp [t]
      constructor <;> linarith [r.property.1, r.property.2]
    refine ⟨⟨t, ht⟩, ?_⟩
    have hc : 5 / 8 + (23 / 4) * t = r.val := by dsimp [t]; ring
    change afterRIII.curve (clockPoint (5 / 8 + (23 / 4) * t)) = p
    rw [hc]
    exact hr.symm

private theorem monogon_isOpen : IsOpen monogon := isOpen_lt radialGauge_continuous continuous_const
private theorem bPhase_cos_A : Real.cos (bPhase (3 / 8 : ℝ)) = 0 := by
  have h1 : Real.smoothTransition (4 * (3 / 8 : ℝ) - 1) = 1 / 2 := by
    convert transition_half using 1; norm_num
  have h2 : Real.smoothTransition (4 * (3 / 8 : ℝ) - 2) = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    norm_num
  rw [bPhase_explicit, h1, h2, add_zero,
    show -Real.pi * (1 / 2) = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]

private theorem actual_A2_clock :
    afterRIII.curve (clockPoint (53 / 8 : ℝ)) = ![-13 / 4, (0 : ℝ)] := by
  have hf := (M1TriangleReplacement.protected_A 1).1
  change afterRIII.curve (clockPoint (53 / 8 : ℝ)) =
    M1TriangleReplacement.beforeDiagram.curve (clockPoint (53 / 8 : ℝ)) at hf
  rw [hf]
  have h := original_left_lower (5 / 8) (by norm_num : (5 / 8 : ℝ) ∈ Icc (0 : ℝ) 1)
  norm_num [bPhase_cos_A] at h
  simpa only [neg_div] using h

private theorem radialGauge_A2 :
    radialGauge (afterRIII.curve (clockPoint (53 / 8 : ℝ))) = 13 / 11 := by
  rw [actual_A2_clock]
  have hp : (![-13 / 4, (0 : ℝ)] : Plane) = polarPoint (13 / 4) Real.pi := by
    ext j
    fin_cases j <;> simp [polarPoint, neg_div]
  rw [hp, radialGauge, planeDirection_polarPoint _ _ (by norm_num),
    planeLength_polarPoint, loopRadius_negative_axis]
  norm_num

private theorem complementary_gauge_ne_one (r : ℝ)
    (hr : r ∈ Ioo (51 / 8 : ℝ) (5 / 8 + 28)) :
    radialGauge (afterRIII.curve (clockPoint r)) ≠ 1 := by
  intro he
  obtain ⟨s, hs⟩ := (radialGauge_eq_one_iff _).mp he
  exact complementary_clock_boundary_avoid s.val r s.property hr hs.symm

private def complementaryGauge (t : ℝ) : ℝ :=
  radialGauge (afterRIII.curve (clockPoint (51 / 8 + (89 / 4) * t)))

private theorem complementaryGauge_continuous : Continuous complementaryGauge :=
  radialGauge_continuous.comp (actual_loop_clock_continuous.comp
    (continuous_const.add (continuous_const.mul continuous_id)))

private theorem complementaryGauge_anchor : complementaryGauge (1 / 89 : ℝ) = 13 / 11 := by
  unfold complementaryGauge
  norm_num
  exact radialGauge_A2

/-- Whole complementary clock boundary guard와 실제 A2 값을 IVT로 내부 회피에 올린다. -/
theorem complement_clock_exterior (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    1 < radialGauge (afterRIII.curve (clockPoint (51 / 8 + (89 / 4) * t))) := by
  have hne : ∀ u ∈ Ioo (0 : ℝ) 1, complementaryGauge u ≠ 1 := by
    intro u hu
    apply complementary_gauge_ne_one
    constructor <;> linarith [hu.1, hu.2]
  change 1 < complementaryGauge t
  by_contra hn
  have hle : complementaryGauge t ≤ 1 := le_of_not_gt hn
  have ha : 1 ≤ complementaryGauge (1 / 89 : ℝ) := by
    rw [complementaryGauge_anchor]
    norm_num
  by_cases htb : t ≤ 1 / 89
  · have hv := intermediate_value_Icc htb complementaryGauge_continuous.continuousOn
    obtain ⟨u, hu, he⟩ := hv (show (1 : ℝ) ∈ Icc (complementaryGauge t)
      (complementaryGauge (1 / 89)) from ⟨hle, ha⟩)
    exact hne u ⟨by linarith [ht.1, hu.1], by linarith [hu.2]⟩ he
  · have hv := intermediate_value_Icc' (le_of_not_ge htb) complementaryGauge_continuous.continuousOn
    obtain ⟨u, hu, he⟩ := hv (show (1 : ℝ) ∈ Icc (complementaryGauge t)
      (complementaryGauge (1 / 89)) from ⟨hle, ha⟩)
    exact hne u ⟨by linarith [hu.1], by linarith [ht.2, hu.2]⟩ he

private theorem complementary_interval_exterior (r : ℝ)
    (hr : r ∈ Ioo (51 / 8 : ℝ) (5 / 8 + 28)) :
    1 < radialGauge (afterRIII.curve (clockPoint r)) := by
  let t : ℝ := (4 / 89) * (r - 51 / 8)
  have ht : t ∈ Ioo (0 : ℝ) 1 := by
    dsimp [t]
    constructor <;> linarith [hr.1, hr.2]
  have hc : 51 / 8 + (89 / 4) * t = r := by dsimp [t]; ring
  simpa only [hc] using complement_clock_exterior t ht

private theorem clockPoint_add28 (r : ℝ) : clockPoint (r + 28) = clockPoint r := by
  change Circle.exp (2 * Real.pi / 28 * (r + 28)) = Circle.exp (2 * Real.pi / 28 * r)
  rw [show 2 * Real.pi / 28 * (r + 28) = 2 * Real.pi / 28 * r + 2 * Real.pi by ring]
  exact Circle.periodic_exp _

private theorem whole_curve_gauge_ge_one (z : Circle) : 1 ≤ radialGauge (afterRIII.curve z) := by
  obtain ⟨r, hr, rfl⟩ := clockPoint_coverage z
  by_cases hb : r ∈ Icc (5 / 8 : ℝ) (51 / 8)
  · exact (actual_loop_gauge_one ⟨r, hb⟩).symm.le
  · by_cases hl : r < 5 / 8
    · have hc : r + 28 ∈ Ioo (51 / 8 : ℝ) (5 / 8 + 28) :=
        ⟨by linarith [hr.1], by linarith⟩
      have h := complementary_interval_exterior (r + 28) hc
      rw [clockPoint_add28] at h
      exact h.le
    · have hc : r ∈ Ioo (51 / 8 : ℝ) (5 / 8 + 28) := by
        constructor
        · have hh : (51 / 8 : ℝ) < r := by
            by_contra hn
            exact hb ⟨le_of_not_gt hl, le_of_not_gt hn⟩
          exact hh
        · linarith [hr.2]
      exact (complementary_interval_exterior r hc).le

/-- 실제 whole curve의 내부 회피로 foreign source 및 B endpoints도 포함한다. -/
theorem actual_empty_monogon (z : Circle)
    (_hz : z ∉ clockPoint '' Ioo (5 / 8 : ℝ) (51 / 8)) :
    afterRIII.curve z ∉ monogon := by
  exact not_lt.mpr (whole_curve_gauge_ge_one z)

/-- Whole actual clock curve의 native C∞. CLOSED piece 식을 미분한 가정이 아니다. -/
private theorem actual_clock_smooth :
    ContDiff ℝ ∞ (fun r : ℝ => afterRIII.curve (clockPoint r)) := by
  exact (afterRIII.smooth.comp (PeriodicCircleCurve.scaled_exp_contMDiff 28)).contDiff

private theorem actual_clock_hasDerivAt (r : ℝ) :
    HasDerivAt (fun s : ℝ => afterRIII.curve (clockPoint s))
      (deriv (fun s : ℝ => afterRIII.curve (clockPoint s)) r) r :=
  (actual_clock_smooth.differentiable (by simp) r).hasDerivAt

private theorem bPhase_sin_B : Real.sin (bPhase (5 / 8 : ℝ)) = 1 := by
  rw [bPhase_B, show -(3 * Real.pi / 2) = -(Real.pi / 2 + Real.pi) by ring,
    Real.sin_neg, Real.sin_add_pi, Real.sin_pi_div_two]
  norm_num

private theorem bPhase_deriv_B : deriv bPhase (5 / 8 : ℝ) = -8 * Real.pi := by
  rw [(bPhase_hasDerivAt _).deriv]
  norm_num only
  rw [transition_deriv_zero_of_one_le (3 / 2) (by norm_num), transition_deriv_half]
  ring

private theorem leftUpperVelocity_B : leftUpperVelocity (5 / 8 : ℝ) = ![2, 8 * Real.pi] := by
  ext j
  fin_cases j <;> simp [leftUpperVelocity, bPhase_sin_B, bPhase_deriv_B]

/-- Actual C∞ 도함수와 한쪽 CLOSED piece 도함수는 UniqueDiff Icc로 같은 값이다. -/
private theorem actual_B1_hasDerivAt :
    HasDerivAt (fun r : ℝ => afterRIII.curve (clockPoint r))
      (![2, 8 * Real.pi] : Plane) (5 / 8 : ℝ) := by
  have ha := actual_clock_hasDerivAt (5 / 8)
  have hl : HasDerivWithinAt (fun r : ℝ => afterRIII.curve (clockPoint r))
      (leftUpperVelocity (5 / 8)) (Icc (5 / 8 : ℝ) 1) (5 / 8) :=
    (leftUpperPiece_hasDerivAt (5 / 8)).hasDerivWithinAt.congr_of_mem
      (fun r hr => after_left_upper r hr) (by norm_num)
  have hu := (uniqueDiffOn_Icc (by norm_num : (5 / 8 : ℝ) < 1))
    (5 / 8) (by norm_num : (5 / 8 : ℝ) ∈ Icc (5 / 8 : ℝ) 1)
  have he := hu.eq_deriv _ ha.hasDerivWithinAt hl
  rw [leftUpperVelocity_B] at he
  rwa [he] at ha

private def lastLoopVelocity (r : ℝ) : Plane :=
  ![-2, -Real.sin (bPhase (7 - r)) * deriv bPhase (7 - r)]

private theorem lastLoopPiece_hasDerivAt (r : ℝ) :
    HasDerivAt (fun s : ℝ => reflectY (leftUpperPiece (7 - s))) (lastLoopVelocity r) r := by
  have ht : HasDerivAt (fun s : ℝ => 7 - s) (-1 : ℝ) r := by
    convert (hasDerivAt_id r).neg.const_add 7 using 1; simp [sub_eq_add_neg]
  have h := (leftUpperPiece_hasDerivAt (7 - r)).scomp r ht
  rw [hasDerivAt_pi]
  intro j
  have hc := hasDerivAt_pi.mp h
  fin_cases j
  · convert hc 0 using 1 <;> first | (funext x; rfl) | simp [leftUpperVelocity, lastLoopVelocity]
  · convert (hc 1).neg using 1 <;> first | (funext x; rfl) | simp [leftUpperVelocity, lastLoopVelocity]

private theorem lastLoopVelocity_B : lastLoopVelocity (51 / 8 : ℝ) = ![-2, 8 * Real.pi] := by
  have hs : 7 - (51 / 8 : ℝ) = 5 / 8 := by norm_num
  ext j
  fin_cases j <;> simp [lastLoopVelocity, hs, bPhase_sin_B, bPhase_deriv_B]

private theorem actual_B2_hasDerivAt :
    HasDerivAt (fun r : ℝ => afterRIII.curve (clockPoint r))
      (![-2, 8 * Real.pi] : Plane) (51 / 8 : ℝ) := by
  have ha := actual_clock_hasDerivAt (51 / 8)
  have hl : HasDerivWithinAt (fun r : ℝ => afterRIII.curve (clockPoint r))
      (lastLoopVelocity (51 / 8)) (Icc (6 : ℝ) (51 / 8)) (51 / 8) :=
    (lastLoopPiece_hasDerivAt (51 / 8)).hasDerivWithinAt.congr_of_mem
      (fun r hr => after_last_piece r hr) (by norm_num)
  have hu := (uniqueDiffOn_Icc (by norm_num : (6 : ℝ) < 51 / 8))
    (51 / 8) (by norm_num : (51 / 8 : ℝ) ∈ Icc (6 : ℝ) (51 / 8))
  have he := hu.eq_deriv _ ha.hasDerivWithinAt hl
  rw [lastLoopVelocity_B] at he
  rwa [he] at ha

private def crossingCenter : Plane := ![-11 / 4, 0]

private def crossingModelSum (p : Plane) : Plane :=
  affinePlane (riTemplate afterTime 0 (-1 / 2 + p 0)) +
    affinePlane (riTemplate afterTime 0 (1 / 2 + p 1)) - crossingCenter

private def crossingTargetSum (p : Plane) : Plane :=
  afterRIII.curve (clockPoint (51 / 8 - 11 * p 0)) +
    afterRIII.curve (clockPoint (5 / 8 - 11 * p 1)) - crossingCenter

private theorem affineAfter_hasDerivAt_core (s : ℝ) (hs : |s| < 1) :
    HasDerivAt (fun v : ℝ => affinePlane (riTemplate afterTime 0 v))
      (![-44 * s, -176 * Real.pi * (3 * s ^ 2 - 1 / 4)] : Plane) s := by
  have hp : HasDerivAt
      (fun v : ℝ => (![-11 / 4 - 22 * (v ^ 2 - 1 / 4),
        -176 * Real.pi * (v ^ 3 - (1 / 4) * v)] : Plane))
      (![-44 * s, -176 * Real.pi * (3 * s ^ 2 - 1 / 4)] : Plane) s := by
    rw [hasDerivAt_pi]
    intro j
    fin_cases j
    · convert (((hasDerivAt_id s).pow 2).sub_const (1 / 4)).const_mul (-22) |>.const_add (-11 / 4) using 1
      · funext v
        simp
        ring
      · simp
        ring
    · convert (((hasDerivAt_id s).pow 3).sub ((hasDerivAt_id s).const_mul (1 / 4))).const_mul (-176 * Real.pi) using 1
      · funext v
        simp
      · simp
  apply hp.congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hs] with v hv
  change affineMap (riTemplate afterTime 0 v) = _
  ext j
  fin_cases j <;> simp [affineMap, riTemplate, afterTime, cutoff_one (le_of_lt hv)]

private theorem affineAfter_hasDerivAt_minus :
    HasDerivAt (fun v : ℝ => affinePlane (riTemplate afterTime 0 v))
      (![22, -88 * Real.pi] : Plane) (-1 / 2 : ℝ) := by
  convert affineAfter_hasDerivAt_core (-1 / 2) (by norm_num) using 1; norm_num; ring

private theorem affineAfter_hasDerivAt_plus :
    HasDerivAt (fun v : ℝ => affinePlane (riTemplate afterTime 0 v))
      (![-22, -88 * Real.pi] : Plane) (1 / 2 : ℝ) := by
  convert affineAfter_hasDerivAt_core (1 / 2) (by norm_num) using 1; norm_num; ring

private def crossingDerivative : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.toSpanSingleton ℝ (![22, -88 * Real.pi] : Plane)).comp
      (ContinuousLinearMap.proj 0) +
    (ContinuousLinearMap.toSpanSingleton ℝ (![-22, -88 * Real.pi] : Plane)).comp
      (ContinuousLinearMap.proj 1)

/-- 실제 동일 derivative의 역행렬까지 명시한다. -/
private def crossingLinearEquiv : Plane ≃L[ℝ] Plane :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => ![22 * (p 0 - p 1), -88 * Real.pi * (p 0 + p 1)]
      invFun := fun p => ![p 0 / 44 - p 1 / (176 * Real.pi),
        -p 0 / 44 - p 1 / (176 * Real.pi)]
      map_add' := by
        intro p q
        ext j
        fin_cases j <;> simp <;> ring
      map_smul' := by
        intro c p
        ext j
        fin_cases j <;> simp <;> ring
      left_inv := by
        intro p
        ext j
        fin_cases j <;> simp <;> field_simp <;> ring
      right_inv := by
        intro p
        ext j
        fin_cases j <;> simp <;> field_simp <;> ring }

private theorem crossingLinearEquiv_eq :
    (crossingLinearEquiv : Plane →L[ℝ] Plane) = crossingDerivative := by
  ext p j
  fin_cases j <;> simp [crossingLinearEquiv, crossingDerivative] <;> ring

private theorem crossingModelSum_smooth : ContDiff ℝ ∞ crossingModelSum := by
  have h0 : ContDiff ℝ ∞ (fun p : Plane => -1 / 2 + p 0) := by fun_prop
  have h1 : ContDiff ℝ ∞ (fun p : Plane => 1 / 2 + p 1) := by fun_prop
  exact ((affineMap_smooth.comp ((riTemplate_smooth 0).comp
    (contDiff_const.prodMk h0))).add (affineMap_smooth.comp ((riTemplate_smooth 0).comp
    (contDiff_const.prodMk h1)))).sub contDiff_const

private theorem crossingTargetSum_smooth : ContDiff ℝ ∞ crossingTargetSum := by
  have h0 : ContDiff ℝ ∞ (fun p : Plane => 51 / 8 - 11 * p 0) := by fun_prop
  have h1 : ContDiff ℝ ∞ (fun p : Plane => 5 / 8 - 11 * p 1) := by fun_prop
  exact ((actual_clock_smooth.comp h0).add (actual_clock_smooth.comp h1)).sub contDiff_const

private theorem crossingModelSum_hasFDerivAt :
    HasFDerivAt crossingModelSum (crossingLinearEquiv : Plane →L[ℝ] Plane) (0 : Plane) := by
  have h0 : HasFDerivAt (fun p : Plane => -1 / 2 + p 0)
      (ContinuousLinearMap.proj 0) (0 : Plane) :=
    (hasFDerivAt_apply (𝕜 := ℝ) 0 (0 : Plane)).const_add (-1 / 2 : ℝ)
  have h1 : HasFDerivAt (fun p : Plane => 1 / 2 + p 1)
      (ContinuousLinearMap.proj 1) (0 : Plane) :=
    (hasFDerivAt_apply (𝕜 := ℝ) 1 (0 : Plane)).const_add (1 / 2 : ℝ)
  have ha0 : HasFDerivAt (fun v : ℝ => affinePlane (riTemplate afterTime 0 v))
      (ContinuousLinearMap.toSpanSingleton ℝ (![22, -88 * Real.pi] : Plane))
      (-1 / 2 + (0 : Plane) 0) := by simpa using affineAfter_hasDerivAt_minus.hasFDerivAt
  have hb0 : HasFDerivAt (fun v : ℝ => affinePlane (riTemplate afterTime 0 v))
      (ContinuousLinearMap.toSpanSingleton ℝ (![-22, -88 * Real.pi] : Plane))
      (1 / 2 + (0 : Plane) 1) := by simpa using affineAfter_hasDerivAt_plus.hasFDerivAt
  have ha := ha0.comp (0 : Plane) h0
  have hb := hb0.comp (0 : Plane) h1
  rw [crossingLinearEquiv_eq]
  exact (ha.add hb).sub_const crossingCenter

private theorem crossingTargetSum_hasFDerivAt :
    HasFDerivAt crossingTargetSum (crossingLinearEquiv : Plane →L[ℝ] Plane) (0 : Plane) := by
  have h0 : HasFDerivAt (fun p : Plane => 51 / 8 - 11 * p 0)
      ((-11 : ℝ) • (ContinuousLinearMap.proj (0 : Fin 2) : Plane →L[ℝ] ℝ)) (0 : Plane) := by
    convert (((-11 : ℝ) • (ContinuousLinearMap.proj (0 : Fin 2) : Plane →L[ℝ] ℝ)).hasFDerivAt.const_add (51 / 8 : ℝ)) using 1
    · funext p
      simp
      ring
  have h1 : HasFDerivAt (fun p : Plane => 5 / 8 - 11 * p 1)
      ((-11 : ℝ) • (ContinuousLinearMap.proj (1 : Fin 2) : Plane →L[ℝ] ℝ)) (0 : Plane) := by
    convert (((-11 : ℝ) • (ContinuousLinearMap.proj (1 : Fin 2) : Plane →L[ℝ] ℝ)).hasFDerivAt.const_add (5 / 8 : ℝ)) using 1
    · funext p
      simp
      ring
  have ha0 : HasFDerivAt (fun r : ℝ => afterRIII.curve (clockPoint r))
      (ContinuousLinearMap.toSpanSingleton ℝ (![-2, 8 * Real.pi] : Plane))
      (51 / 8 - 11 * (0 : Plane) 0) := by simpa using actual_B2_hasDerivAt.hasFDerivAt
  have hb0 : HasFDerivAt (fun r : ℝ => afterRIII.curve (clockPoint r))
      (ContinuousLinearMap.toSpanSingleton ℝ (![2, 8 * Real.pi] : Plane))
      (5 / 8 - 11 * (0 : Plane) 1) := by simpa using actual_B1_hasDerivAt.hasFDerivAt
  have ha := ha0.comp (0 : Plane) h0
  have hb := hb0.comp (0 : Plane) h1
  have h := (ha.add hb).sub_const crossingCenter
  convert h using 1
  · rfl
  · rw [crossingLinearEquiv_eq]
    ext p j
    fin_cases j <;> simp [crossingDerivative] <;> ring

private theorem crossingModelSum_zero : crossingModelSum (0 : Plane) = crossingCenter := by
  unfold crossingModelSum
  simp only [Pi.zero_apply, add_zero]
  change affineMap (riTemplate afterTime 0 (-1 / 2)) +
    affineMap (riTemplate afterTime 0 (1 / 2)) - crossingCenter = crossingCenter
  ext j
  fin_cases j <;> norm_num [crossingCenter, affineMap,
    riTemplate, afterTime, cutoff_one (by norm_num : |(1 / 2 : ℝ)| ≤ 1),
    cutoff_one (by norm_num : |(-1 / 2 : ℝ)| ≤ 1)]

private theorem actual_B1_value : afterRIII.curve (clockPoint (5 / 8 : ℝ)) = crossingCenter := by
  rw [after_left_upper (5 / 8) (by norm_num), bPhase_cos_B]
  norm_num [crossingCenter]

private theorem actual_B2_value : afterRIII.curve (clockPoint (51 / 8 : ℝ)) = crossingCenter := by
  rw [after_left_lower (51 / 8) (by norm_num)]
  norm_num [bPhase_cos_B, crossingCenter]

private theorem crossingTargetSum_zero : crossingTargetSum (0 : Plane) = crossingCenter := by
  simp [crossingTargetSum, actual_B1_value, actual_B2_value]

/-- 실제 미분의 가역 열린 영역으로 제한한 native IFT 차트. -/
private def nativeIFTChart (F : Plane → Plane) (L : Plane ≃L[ℝ] Plane)
    (hF : ContDiff ℝ ∞ F) (hD : HasFDerivAt F (L : Plane →L[ℝ] Plane) (0 : Plane)) :
    OpenPartialHomeomorph Plane Plane :=
  (hF.contDiffAt.toOpenPartialHomeomorph F hD (by simp)).restrOpen
    {p : Plane | ∃ T : Plane ≃L[ℝ] Plane, (T : Plane →L[ℝ] Plane) = fderiv ℝ F p}
    (ContinuousLinearEquiv.isOpen.preimage (hF.continuous_fderiv (by simp)))

private theorem nativeIFTChart_zero_mem (F : Plane → Plane) (L : Plane ≃L[ℝ] Plane)
    (hF : ContDiff ℝ ∞ F) (hD : HasFDerivAt F (L : Plane →L[ℝ] Plane) (0 : Plane)) :
    (0 : Plane) ∈ (nativeIFTChart F L hF hD).source := by
  change (0 : Plane) ∈ (hF.contDiffAt.toOpenPartialHomeomorph F hD (by simp)).source ∩
    {p : Plane | ∃ T : Plane ≃L[ℝ] Plane, (T : Plane →L[ℝ] Plane) = fderiv ℝ F p}
  exact ⟨hF.contDiffAt.mem_toOpenPartialHomeomorph_source hD (by simp), ⟨L, hD.fderiv.symm⟩⟩

private theorem nativeIFTChart_smoothOn (F : Plane → Plane) (L : Plane ≃L[ℝ] Plane)
    (hF : ContDiff ℝ ∞ F) (hD : HasFDerivAt F (L : Plane →L[ℝ] Plane) (0 : Plane)) :
    ContDiffOn ℝ ∞ (fun p : Plane => nativeIFTChart F L hF hD p)
      (nativeIFTChart F L hF hD).source := hF.contDiffOn

private theorem nativeIFTChartInverse_smoothOn (F : Plane → Plane) (L : Plane ≃L[ℝ] Plane)
    (hF : ContDiff ℝ ∞ F) (hD : HasFDerivAt F (L : Plane →L[ℝ] Plane) (0 : Plane)) :
    ContDiffOn ℝ ∞ (fun p : Plane => (nativeIFTChart F L hF hD).symm p)
      (nativeIFTChart F L hF hD).target := by
  intro y hy
  let A := nativeIFTChart F L hF hD
  have hx := A.map_target hy
  change A.symm y ∈ (hF.contDiffAt.toOpenPartialHomeomorph F hD (by simp)).source ∩
    {p : Plane | ∃ T : Plane ≃L[ℝ] Plane, (T : Plane →L[ℝ] Plane) = fderiv ℝ F p} at hx
  obtain ⟨T, hT⟩ := hx.2
  have hd : HasFDerivAt (fun p : Plane => A p) (T : Plane →L[ℝ] Plane) (A.symm y) := by
    change HasFDerivAt F (T : Plane →L[ℝ] Plane) (A.symm y)
    rw [hT]
    exact (hF.differentiable (by simp) (A.symm y)).hasFDerivAt
  exact (A.contDiffAt_symm hy hd hF.contDiffAt).contDiffWithinAt
/-- 두 실제 sum maps에 각각 native IFT를 적용하며 desired local chart를 입력하지 않는다. -/
private def crossingModelChart : OpenPartialHomeomorph Plane Plane :=
  nativeIFTChart crossingModelSum crossingLinearEquiv crossingModelSum_smooth crossingModelSum_hasFDerivAt

private def crossingTargetChart : OpenPartialHomeomorph Plane Plane :=
  nativeIFTChart crossingTargetSum crossingLinearEquiv crossingTargetSum_smooth crossingTargetSum_hasFDerivAt

private def localNormalizer : OpenPartialHomeomorph Plane Plane :=
  crossingModelChart.symm.trans crossingTargetChart

private theorem crossingModelChart_zero_mem : (0 : Plane) ∈ crossingModelChart.source :=
  nativeIFTChart_zero_mem crossingModelSum crossingLinearEquiv crossingModelSum_smooth crossingModelSum_hasFDerivAt

private theorem crossingTargetChart_zero_mem : (0 : Plane) ∈ crossingTargetChart.source :=
  nativeIFTChart_zero_mem crossingTargetSum crossingLinearEquiv crossingTargetSum_smooth crossingTargetSum_hasFDerivAt

private theorem localNormalizer_center_mem : crossingCenter ∈ localNormalizer.source := by
  have hc : crossingModelChart (0 : Plane) = crossingCenter := crossingModelSum_zero
  have hi : crossingModelChart.symm crossingCenter = 0 := by
    rw [← hc]
    exact crossingModelChart.left_inv crossingModelChart_zero_mem
  change crossingCenter ∈ crossingModelChart.target ∧ crossingModelChart.symm crossingCenter ∈ crossingTargetChart.source
  refine ⟨hc ▸ crossingModelChart.map_source crossingModelChart_zero_mem, ?_⟩
  rw [hi]
  exact crossingTargetChart_zero_mem

private theorem localNormalizer_center : localNormalizer crossingCenter = crossingCenter := by
  change crossingTargetChart (crossingModelChart.symm crossingCenter) = crossingCenter
  have hc : crossingModelChart (0 : Plane) = crossingCenter := crossingModelSum_zero
  have hi : crossingModelChart.symm crossingCenter = 0 := by
    rw [← hc]
    exact crossingModelChart.left_inv crossingModelChart_zero_mem
  rw [hi]
  exact crossingTargetSum_zero

private theorem crossingModelChart_inverse_center :
    crossingModelChart.symm crossingCenter = 0 := by
  have hc : crossingModelChart (0 : Plane) = crossingCenter := crossingModelSum_zero
  rw [← hc]
  exact crossingModelChart.left_inv crossingModelChart_zero_mem

private theorem crossingModelChart_center_target : crossingCenter ∈ crossingModelChart.target := by
  have hc : crossingModelChart (0 : Plane) = crossingCenter := crossingModelSum_zero
  exact hc ▸ crossingModelChart.map_source crossingModelChart_zero_mem

private theorem crossingModelChartInverse_hasFDerivAt :
    HasFDerivAt crossingModelChart.symm (crossingLinearEquiv.symm : Plane →L[ℝ] Plane)
      crossingCenter := by
  apply crossingModelChart.hasFDerivAt_symm crossingModelChart_center_target
  rw [crossingModelChart_inverse_center]
  exact crossingModelSum_hasFDerivAt

private theorem crossingModelChartInverse_contDiffAt :
    ContDiffAt ℝ ∞ crossingModelChart.symm crossingCenter := by
  apply crossingModelChart.contDiffAt_symm crossingModelChart_center_target
    (f₀' := crossingLinearEquiv)
  · rw [crossingModelChart_inverse_center]
    exact crossingModelSum_hasFDerivAt
  · exact crossingModelSum_smooth.contDiffAt

private theorem localNormalizer_hasFDerivAt :
    HasFDerivAt (fun p : Plane => localNormalizer p) (ContinuousLinearMap.id ℝ Plane) crossingCenter := by
  have ht : HasFDerivAt crossingTargetSum (crossingLinearEquiv : Plane →L[ℝ] Plane)
      (crossingModelChart.symm crossingCenter) := by
    rw [crossingModelChart_inverse_center]
    exact crossingTargetSum_hasFDerivAt
  convert ht.comp crossingCenter crossingModelChartInverse_hasFDerivAt using 1
  · rfl
  · exact (ContinuousLinearEquiv.coe_comp_coe_symm crossingLinearEquiv).symm

private theorem localNormalizer_contDiffAt : ContDiffAt ℝ ∞ localNormalizer crossingCenter :=
  crossingTargetSum_smooth.contDiffAt.comp crossingCenter crossingModelChartInverse_contDiffAt

/-- 실제 두 sum maps의 같은 source germ을 localNormalizer가 직접 맞춘다. -/
private theorem localNormalizer_sum_germ :
    ∀ᶠ p : Plane in 𝓝 (0 : Plane), localNormalizer (crossingModelSum p) = crossingTargetSum p := by
  filter_upwards [crossingModelChart.open_source.mem_nhds crossingModelChart_zero_mem] with p hp
  change crossingTargetChart (crossingModelChart.symm (crossingModelChart p)) = crossingTargetChart p
  rw [crossingModelChart.left_inv hp]

private theorem localNormalizer_smoothOn :
    ContDiffOn ℝ ∞ (fun p : Plane => localNormalizer p) localNormalizer.source := by
  have hI := nativeIFTChartInverse_smoothOn crossingModelSum crossingLinearEquiv
    crossingModelSum_smooth crossingModelSum_hasFDerivAt
  have hT := nativeIFTChart_smoothOn crossingTargetSum crossingLinearEquiv
    crossingTargetSum_smooth crossingTargetSum_hasFDerivAt
  apply hT.comp (hI.mono ?_) ?_
  · intro p hp
    change p ∈ crossingModelChart.target ∧ crossingModelChart.symm p ∈ crossingTargetChart.source at hp
    exact hp.1
  · intro p hp
    change p ∈ crossingModelChart.target ∧ crossingModelChart.symm p ∈ crossingTargetChart.source at hp
    exact hp.2

private theorem localNormalizerInverse_smoothOn :
    ContDiffOn ℝ ∞ (fun p : Plane => localNormalizer.symm p) localNormalizer.target := by
  have hI := nativeIFTChartInverse_smoothOn crossingTargetSum crossingLinearEquiv
    crossingTargetSum_smooth crossingTargetSum_hasFDerivAt
  have hM := nativeIFTChart_smoothOn crossingModelSum crossingLinearEquiv
    crossingModelSum_smooth crossingModelSum_hasFDerivAt
  apply hM.comp (hI.mono ?_) ?_
  · intro p hp
    change p ∈ crossingTargetChart.target ∧ crossingTargetChart.symm p ∈ crossingModelChart.source at hp
    exact hp.1
  · intro p hp
    change p ∈ crossingTargetChart.target ∧ crossingTargetChart.symm p ∈ crossingModelChart.source at hp
    exact hp.2

/-- SAME actual smooth local normalizer의 전역 C∞ representative를 실제 bump extension에서 얻는다. -/
private theorem exists_normalizerRepresentative :
    ∃ g : Plane → Plane, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      g =ᶠ[𝓝 crossingCenter] (fun p : Plane => localNormalizer p) :=
  localNormalizer_smoothOn.exists_contDiff_eventuallyEq_of_finiteDimensional
    (localNormalizer.open_source.mem_nhds localNormalizer_center_mem)

private def normalizerRepresentative : Plane → Plane := exists_normalizerRepresentative.choose

private theorem normalizerRepresentative_smooth : ContDiff ℝ ∞ normalizerRepresentative :=
  exists_normalizerRepresentative.choose_spec.1

private theorem normalizerRepresentative_germ :
    normalizerRepresentative =ᶠ[𝓝 crossingCenter] (fun p : Plane => localNormalizer p) :=
  exists_normalizerRepresentative.choose_spec.2.2

private theorem normalizerRepresentative_center : normalizerRepresentative crossingCenter = crossingCenter := by
  rw [normalizerRepresentative_germ.eq_of_nhds, localNormalizer_center]

private def normalizerError (p : Plane) : Plane := normalizerRepresentative p - p

private theorem normalizerError_smooth : ContDiff ℝ ∞ normalizerError :=
  normalizerRepresentative_smooth.sub contDiff_id

private theorem normalizerError_center : normalizerError crossingCenter = 0 := by
  rw [normalizerError, normalizerRepresentative_center, sub_self]

private theorem normalizerError_hasFDerivAt_center :
    HasFDerivAt (fun p : Plane => normalizerError p) (0 : Plane →L[ℝ] Plane) crossingCenter := by
  have hd : HasFDerivAt normalizerRepresentative (ContinuousLinearMap.id ℝ Plane) crossingCenter :=
    localNormalizer_hasFDerivAt.congr_of_eventuallyEq normalizerRepresentative_germ
  convert hd.sub (hasFDerivAt_id crossingCenter) using 1
  · rfl
  · exact (sub_self _).symm

private theorem normalizerError_fderiv_center : fderiv ℝ normalizerError crossingCenter = 0 :=
  normalizerError_hasFDerivAt_center.fderiv

/-- Actual zero first-order error의 Taylor smallness를 closed ball 전체에서 공급한다. -/
private theorem normalizerError_uniform_small (α : ℝ) (hα : 0 < α) :
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ Metric.closedBall crossingCenter r,
      ‖fderiv ℝ normalizerError p‖ ≤ α ∧ ‖normalizerError p‖ ≤ α * ‖p - crossingCenter‖ := by
  have hD : Continuous (fun p : Plane => ‖fderiv ℝ normalizerError p‖) :=
    (normalizerError_smooth.continuous_fderiv (by simp)).norm
  have hnh : {p : Plane | ‖fderiv ℝ normalizerError p‖ < α} ∈ 𝓝 crossingCenter := by
    apply (isOpen_lt hD continuous_const).mem_nhds
    change ‖fderiv ℝ normalizerError crossingCenter‖ < α
    rw [normalizerError_fderiv_center, norm_zero]
    exact hα
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnh
  let r : ℝ := δ / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hbound : ∀ p ∈ Metric.closedBall crossingCenter r, ‖fderiv ℝ normalizerError p‖ ≤ α := by
    intro p hp
    have hh := Metric.mem_closedBall.mp hp
    have hpball : p ∈ Metric.ball crossingCenter δ := by
      apply Metric.mem_ball.mpr
      dsimp [r] at hh
      linarith
    exact (hball hpball).le
  refine ⟨r, hr, fun p hp => ⟨hbound p hp, ?_⟩⟩
  have he := (convex_closedBall crossingCenter r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x _ => (normalizerError_smooth.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
    hbound (Metric.mem_closedBall_self hr.le) hp
  simpa only [normalizerError_center, sub_zero] using he

private def normalizerUnitBump : ContDiffBump (0 : Plane) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private theorem normalizerUnitBump_smooth : ContDiff ℝ ∞ (fun p : Plane => normalizerUnitBump p) :=
  normalizerUnitBump.contDiff

private theorem normalizerUnitBump_deriv_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p : Plane, ‖fderiv ℝ (fun x : Plane => normalizerUnitBump x) p‖ ≤ M := by
  obtain ⟨M, hM⟩ := (normalizerUnitBump_smooth.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (normalizerUnitBump.hasCompactSupport.fderiv (𝕜 := ℝ))
  exact ⟨M, (norm_nonneg _).trans (hM (0 : Plane)), hM⟩

private def normalizerScaledBump (r : ℝ) (p : Plane) : ℝ :=
  normalizerUnitBump (r⁻¹ • (p - crossingCenter))

private theorem normalizerScaledBump_smooth (r : ℝ) : ContDiff ℝ ∞ (normalizerScaledBump r) :=
  normalizerUnitBump_smooth.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹)

private theorem normalizerScaledBump_memIcc (r : ℝ) (p : Plane) :
    normalizerScaledBump r p ∈ Icc (0 : ℝ) 1 :=
  ⟨normalizerUnitBump.nonneg, normalizerUnitBump.le_one⟩

private theorem normalizerScaledBump_norm_le (r : ℝ) (p : Plane) : ‖normalizerScaledBump r p‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (normalizerScaledBump_memIcc r p).1]
  exact (normalizerScaledBump_memIcc r p).2

private theorem normalizerScaledBump_fderiv (r : ℝ) (p : Plane) :
    fderiv ℝ (normalizerScaledBump r) p =
      (fderiv ℝ (fun x : Plane => normalizerUnitBump x) (r⁻¹ • (p - crossingCenter))).comp
        (r⁻¹ • ContinuousLinearMap.id ℝ Plane) := by
  have hi : HasFDerivAt (fun x : Plane => r⁻¹ • (x - crossingCenter))
      (r⁻¹ • ContinuousLinearMap.id ℝ Plane) p :=
    ((hasFDerivAt_id p).sub_const crossingCenter).const_smul r⁻¹
  exact ((normalizerUnitBump_smooth.differentiable (by simp) _).hasFDerivAt.comp p hi).fderiv

private theorem normalizerScaledBump_deriv_bound (r M : ℝ) (hr : 0 < r)
    (hM : ∀ p : Plane, ‖fderiv ℝ (fun x : Plane => normalizerUnitBump x) p‖ ≤ M) (p : Plane) :
    ‖fderiv ℝ (normalizerScaledBump r) p‖ ≤ M / r := by
  have hi : ‖r⁻¹ • ContinuousLinearMap.id ℝ Plane‖ = r⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ContinuousLinearMap.norm_id, mul_one]
  rw [normalizerScaledBump_fderiv]
  calc
    _ ≤ ‖fderiv ℝ (fun x : Plane => normalizerUnitBump x) (r⁻¹ • (p - crossingCenter))‖ *
        ‖r⁻¹ • ContinuousLinearMap.id ℝ Plane‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ M * r⁻¹ := by rw [hi]; exact mul_le_mul_of_nonneg_right (hM _) (inv_nonneg.mpr hr.le)
    _ = M / r := by rw [div_eq_mul_inv]

private theorem normalizerScaledBump_zero (r : ℝ) (hr : 0 < r) (p : Plane)
    (hp : r ≤ dist p crossingCenter) : normalizerScaledBump r p = 0 := by
  apply normalizerUnitBump.zero_of_le_dist
  have he : dist (r⁻¹ • (p - crossingCenter)) (0 : Plane) = dist p crossingCenter / r := by
    rw [dist_eq_norm, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), dist_eq_norm, div_eq_mul_inv]
    ring
  change (1 : ℝ) ≤ dist (r⁻¹ • (p - crossingCenter)) (0 : Plane)
  rw [he]
  exact (le_div_iff₀ hr).mpr (by simpa using hp)

private theorem normalizerScaledBump_tsupport (r : ℝ) (hr : 0 < r) :
    tsupport (normalizerScaledBump r) ⊆ Metric.closedBall crossingCenter r := by
  apply closure_minimal ?_ Metric.isClosed_closedBall
  intro p hp
  by_contra hn
  have hdist : r ≤ dist p crossingCenter :=
    (lt_of_not_ge (fun h => hn (Metric.mem_closedBall.mpr h))).le
  exact hp (normalizerScaledBump_zero r hr p hdist)

private theorem normalizerScaledBump_compact (r : ℝ) (hr : 0 < r) :
    HasCompactSupport (normalizerScaledBump r) :=
  (isCompact_closedBall crossingCenter r).of_isClosed_subset (isClosed_tsupport _)
    (normalizerScaledBump_tsupport r hr)

private theorem normalizerScaledBump_germ (r : ℝ) :
    normalizerScaledBump r =ᶠ[𝓝 crossingCenter] (fun _ => (1 : ℝ)) := by
  have ht : Tendsto (fun p : Plane => r⁻¹ • (p - crossingCenter)) (𝓝 crossingCenter) (𝓝 (0 : Plane)) := by
    have hc : Continuous (fun p : Plane => r⁻¹ • (p - crossingCenter)) :=
      (continuous_id.sub continuous_const).const_smul r⁻¹
    simpa using (hc.continuousAt (x := crossingCenter)).tendsto
  exact normalizerUnitBump.eventuallyEq_one.comp_tendsto ht

private def normalizerSupportedError (r : ℝ) (p : Plane) : Plane :=
  normalizerScaledBump r p • normalizerError p

private theorem normalizerSupportedError_smooth (r : ℝ) : ContDiff ℝ ∞ (normalizerSupportedError r) :=
  (normalizerScaledBump_smooth r).smul normalizerError_smooth

private theorem normalizerSupportedError_compact (r : ℝ) (hr : 0 < r) :
    HasCompactSupport (normalizerSupportedError r) :=
  (normalizerScaledBump_compact r hr).smul_right

private theorem normalizerSupportedError_tsupport (r : ℝ) (hr : 0 < r) :
    tsupport (normalizerSupportedError r) ⊆ Metric.closedBall crossingCenter r :=
  (tsupport_smul_subset_left (normalizerScaledBump r) normalizerError).trans (normalizerScaledBump_tsupport r hr)

private theorem normalizerSupportedError_germ (r : ℝ) :
    normalizerSupportedError r =ᶠ[𝓝 crossingCenter] (fun p : Plane => localNormalizer p - p) := by
  filter_upwards [normalizerScaledBump_germ r, normalizerRepresentative_germ] with p hp he
  simp only [normalizerSupportedError, hp, one_smul, normalizerError, he]

private theorem normalizerSupportedError_fderiv (r : ℝ) (p : Plane) :
    fderiv ℝ (normalizerSupportedError r) p =
      normalizerScaledBump r p • fderiv ℝ normalizerError p +
        (fderiv ℝ (normalizerScaledBump r) p).smulRight (normalizerError p) :=
  ((normalizerScaledBump_smooth r).differentiable (by simp) p).hasFDerivAt.smul
    (normalizerError_smooth.differentiable (by simp) p).hasFDerivAt |>.fderiv

/-- Actual scaled bump 식의 전역 norm/derivative 상계이며 desired inverse를 입력하지 않는다. -/
private theorem normalizerSupportedError_bounds (r α M : ℝ) (hr : 0 < r) (hα : 0 ≤ α) (hM0 : 0 ≤ M)
    (hM : ∀ p : Plane, ‖fderiv ℝ (fun x : Plane => normalizerUnitBump x) p‖ ≤ M)
    (hlocal : ∀ p ∈ Metric.closedBall crossingCenter r,
      ‖fderiv ℝ normalizerError p‖ ≤ α ∧ ‖normalizerError p‖ ≤ α * ‖p - crossingCenter‖)
    (p : Plane) : ‖normalizerSupportedError r p‖ ≤ α * r ∧
      ‖fderiv ℝ (normalizerSupportedError r) p‖ ≤ α * (M + 1) := by
  by_cases hp : p ∈ Metric.closedBall crossingCenter r
  · have hnorm : ‖p - crossingCenter‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hp
    have hE : ‖normalizerError p‖ ≤ α * r := (hlocal p hp).2.trans (mul_le_mul_of_nonneg_left hnorm hα)
    constructor
    · change ‖normalizerScaledBump r p • normalizerError p‖ ≤ _
      rw [norm_smul]
      calc
        _ ≤ 1 * (α * r) := mul_le_mul (normalizerScaledBump_norm_le r p) hE (norm_nonneg _) (by norm_num)
        _ = _ := one_mul _
    · rw [normalizerSupportedError_fderiv]
      calc
        _ ≤ ‖normalizerScaledBump r p‖ * ‖fderiv ℝ normalizerError p‖ +
            ‖fderiv ℝ (normalizerScaledBump r) p‖ * ‖normalizerError p‖ := by
          simpa only [norm_smul, ContinuousLinearMap.norm_smulRight_apply] using norm_add_le
            (normalizerScaledBump r p • fderiv ℝ normalizerError p)
            ((fderiv ℝ (normalizerScaledBump r) p).smulRight (normalizerError p))
        _ ≤ 1 * α + (M / r) * (α * r) := by
          gcongr
          · exact normalizerScaledBump_norm_le r p
          · exact (hlocal p hp).1
          · exact normalizerScaledBump_deriv_bound r M hr hM p
        _ = α * (M + 1) := by field_simp [hr.ne']; ring
  · have ht : p ∉ tsupport (normalizerSupportedError r) := fun h => hp (normalizerSupportedError_tsupport r hr h)
    have hv : normalizerSupportedError r p = 0 := notMem_tsupport_iff_eventuallyEq.mp ht |>.eq_of_nhds
    simp only [hv, fderiv_of_notMem_tsupport ℝ ht, norm_zero]
    exact ⟨mul_nonneg hα hr.le, mul_nonneg hα (add_nonneg hM0 zero_le_one)⟩

/-- 이미 공급한 actual Taylor/bump 상계에서 반경을 선택한다. C1-small 결과를 입력하지 않는다. -/
private theorem exists_smallSupportedNormalizerError (R c : ℝ) (hR : 0 < R) (hc : 0 < c) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ∀ p : Plane,
      ‖normalizerSupportedError r p‖ ≤ c / 2 ∧ ‖fderiv ℝ (normalizerSupportedError r) p‖ ≤ c / 2 := by
  obtain ⟨M, hM0, hM⟩ := normalizerUnitBump_deriv_bound
  have hMpos : 0 < M + 1 := by linarith
  let α : ℝ := (c / 2) / (M + 1)
  have hα : 0 < α := div_pos (by positivity) hMpos
  obtain ⟨δ, hδ, hδbound⟩ := normalizerError_uniform_small α hα
  let r : ℝ := min δ (min (R / 2) ((c / 2) / α))
  have hr : 0 < r := lt_min hδ (lt_min (by positivity) (div_pos (by positivity) hα))
  have hrδ : r ≤ δ := min_le_left _ _
  have hrR : r < R := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hrval : r ≤ (c / 2) / α := (min_le_right _ _).trans (min_le_right _ _)
  have hval : α * r ≤ c / 2 := by
    simpa only [mul_comm] using (le_div_iff₀ hα).mp hrval
  have hlocal : ∀ p ∈ Metric.closedBall crossingCenter r,
      ‖fderiv ℝ normalizerError p‖ ≤ α ∧ ‖normalizerError p‖ ≤ α * ‖p - crossingCenter‖ := by
    intro p hp
    exact hδbound p (Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hp).trans hrδ))
  have hcoef : α * (M + 1) = c / 2 := div_mul_cancel₀ _ hMpos.ne'
  refine ⟨r, hr, hrR, fun p => ?_⟩
  have hb := normalizerSupportedError_bounds r α M hr hα.le hM0 hM hlocal p
  exact ⟨hb.1.trans hval, hcoef ▸ hb.2⟩

private def smallNormalizerRadius (R c : ℝ) (hR : 0 < R) (hc : 0 < c) : ℝ :=
  (exists_smallSupportedNormalizerError R c hR hc).choose

private theorem smallNormalizerRadius_pos (R c : ℝ) (hR : 0 < R) (hc : 0 < c) :
    0 < smallNormalizerRadius R c hR hc :=
  (exists_smallSupportedNormalizerError R c hR hc).choose_spec.1

private theorem smallNormalizerRadius_lt (R c : ℝ) (hR : 0 < R) (hc : 0 < c) :
    smallNormalizerRadius R c hR hc < R :=
  (exists_smallSupportedNormalizerError R c hR hc).choose_spec.2.1

private theorem smallNormalizerError_bounds (R c : ℝ) (hR : 0 < R) (hc : 0 < c) (p : Plane) :
    ‖normalizerSupportedError (smallNormalizerRadius R c hR hc) p‖ ≤ c / 2 ∧
      ‖fderiv ℝ (normalizerSupportedError (smallNormalizerRadius R c hR hc)) p‖ ≤ c / 2 :=
  (exists_smallSupportedNormalizerError R c hR hc).choose_spec.2.2 p

private def smallNormalizerMap (R c : ℝ) (hR : 0 < R) (hc : 0 < c) (p : Plane) : Plane :=
  p + normalizerSupportedError (smallNormalizerRadius R c hR hc) p

private theorem smallNormalizerMap_smooth (R c : ℝ) (hR : 0 < R) (hc : 0 < c) :
    ContDiff ℝ ∞ (smallNormalizerMap R c hR hc) :=
  contDiff_id.add (normalizerSupportedError_smooth _)

private theorem smallNormalizerMap_germ (R c : ℝ) (hR : 0 < R) (hc : 0 < c) :
    smallNormalizerMap R c hR hc =ᶠ[𝓝 crossingCenter] (fun p : Plane => localNormalizer p) := by
  filter_upwards [normalizerSupportedError_germ (smallNormalizerRadius R c hR hc)] with p hp
  simp only [smallNormalizerMap, hp, add_sub_cancel]

private theorem smallNormalizerMap_center (R c : ℝ) (hR : 0 < R) (hc : 0 < c) :
    smallNormalizerMap R c hR hc crossingCenter = crossingCenter := by
  rw [smallNormalizerMap_germ R c hR hc |>.eq_of_nhds, localNormalizer_center]

private theorem smallNormalizerMap_origin (R c : ℝ) (hR : 0 < R) (hc : 0 < c)
    (hR0 : R ≤ dist (0 : Plane) crossingCenter) : smallNormalizerMap R c hR hc 0 = 0 := by
  have hr := smallNormalizerRadius_pos R c hR hc
  have hbound := (smallNormalizerRadius_lt R c hR hc).le.trans hR0
  rw [smallNormalizerMap, normalizerSupportedError,
    normalizerScaledBump_zero _ hr 0 hbound, zero_smul, zero_add]

/-- Norm<1의 actual derivative error는 finite-dimensional bijective linear map을 준다. -/
private theorem small_linear_bijective {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (T : V →L[ℝ] V) (hT : ‖T - ContinuousLinearMap.id ℝ V‖ < 1) :
    Function.Bijective T := by
  have hinj : Function.Injective T := by
    intro x y hxy
    have hz : T (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have he : (T - ContinuousLinearMap.id ℝ V) (x - y) = -(x - y) := by
      simp only [sub_apply, ContinuousLinearMap.id_apply, hz, zero_sub]
    have hb := (T - ContinuousLinearMap.id ℝ V).le_opNorm (x - y)
    rw [he, norm_neg] at hb
    have hn : ‖x - y‖ = 0 := by
      by_contra hn
      have hp : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (fun h => hn h.symm)
      have hl := mul_lt_mul_of_pos_right hT hp
      rw [one_mul] at hl
      exact not_lt_of_ge hb hl
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := T.toLinearMap)).mp hinj⟩

private def smallNormalizerConstant (c : ℝ) (hc : 0 < c) : ℝ≥0 := ⟨c / 2, by positivity⟩

private theorem smallNormalizerError_lipschitz (R c : ℝ) (hR : 0 < R) (hc : 0 < c) :
    LipschitzWith (smallNormalizerConstant c hc)
      (normalizerSupportedError (smallNormalizerRadius R c hR hc)) := by
  apply lipschitzWith_of_nnnorm_fderiv_le
    ((normalizerSupportedError_smooth _).differentiable (by simp))
  intro p
  exact_mod_cast (smallNormalizerError_bounds R c hR hc p).2

private theorem smallNormalizerMap_approximates (R c : ℝ) (hR : 0 < R) (hc : 0 < c) :
    ApproximatesLinearOn (smallNormalizerMap R c hR hc)
      (ContinuousLinearMap.id ℝ Plane) univ (smallNormalizerConstant c hc) := by
  intro x _ y _
  have he : smallNormalizerMap R c hR hc x - smallNormalizerMap R c hR hc y -
      (ContinuousLinearMap.id ℝ Plane) (x - y) =
      normalizerSupportedError (smallNormalizerRadius R c hR hc) x -
        normalizerSupportedError (smallNormalizerRadius R c hR hc) y := by
    simp only [smallNormalizerMap, ContinuousLinearMap.id_apply]
    abel
  rw [he]
  exact (smallNormalizerError_lipschitz R c hR hc).norm_sub_le x y

/-- Existing actual Banach iteration backend의 전역 homeomorphism; 역함수 witness를 입력하지 않는다. -/
private def smallNormalizerHomeomorph (R c : ℝ) (hR : 0 < R) (hc : 0 < c) (hc1 : c ≤ 1) :
    Plane ≃ₜ Plane :=
  (smallNormalizerMap_approximates R c hR hc).toHomeomorph (smallNormalizerMap R c hR hc)
    (f' := ContinuousLinearEquiv.refl ℝ Plane) (Or.inr (by
      have hh : (smallNormalizerConstant c hc : ℝ) < 1 := by
        change c / 2 < 1
        linarith
      simpa using hh))

private theorem smallNormalizerHomeomorph_apply (R c : ℝ) (hR : 0 < R) (hc : 0 < c)
    (hc1 : c ≤ 1) (p : Plane) : smallNormalizerHomeomorph R c hR hc hc1 p =
      smallNormalizerMap R c hR hc p := rfl

private theorem smallNormalizerMap_derivativeEquiv (R c : ℝ) (hR : 0 < R) (hc : 0 < c)
    (hc1 : c ≤ 1) (p : Plane) :
    ∃ L : Plane ≃L[ℝ] Plane, HasFDerivAt (smallNormalizerMap R c hR hc)
      (L : Plane →L[ℝ] Plane) p := by
  let D := fderiv ℝ (normalizerSupportedError (smallNormalizerRadius R c hR hc)) p
  have hD : ‖D‖ ≤ c / 2 := (smallNormalizerError_bounds R c hR hc p).2
  have hsmall : ‖ContinuousLinearMap.id ℝ Plane + D - ContinuousLinearMap.id ℝ Plane‖ < 1 := by
    rw [add_sub_cancel_left]
    exact lt_of_le_of_lt hD (by linarith)
  have hbij := small_linear_bijective (ContinuousLinearMap.id ℝ Plane + D) hsmall
  let L := ContinuousLinearEquiv.ofBijective (ContinuousLinearMap.id ℝ Plane + D)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  refine ⟨L, ?_⟩
  exact (hasFDerivAt_id p).add
    ((normalizerSupportedError_smooth _).differentiable (by simp) p).hasFDerivAt

private theorem smallNormalizerHomeomorphInverse_smooth (R c : ℝ) (hR : 0 < R) (hc : 0 < c)
    (hc1 : c ≤ 1) :
    ContDiff ℝ ∞ (fun p : Plane => (smallNormalizerHomeomorph R c hR hc hc1).symm p) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  let H := smallNormalizerHomeomorph R c hR hc hc1
  obtain ⟨L, hL⟩ := smallNormalizerMap_derivativeEquiv R c hR hc hc1 (H.symm p)
  exact H.toOpenPartialHomeomorph.contDiffAt_symm (mem_univ p) hL
    (smallNormalizerMap_smooth R c hR hc).contDiffAt

private def smallNormalizerDiffeomorph (R c : ℝ) (hR : 0 < R) (hc : 0 < c) (hc1 : c ≤ 1) :
    Plane ≃ₘ⟮𝓘(ℝ, Plane), 𝓘(ℝ, Plane)⟯ Plane where
  toFun := smallNormalizerMap R c hR hc
  invFun := (smallNormalizerHomeomorph R c hR hc hc1).symm
  left_inv := (smallNormalizerHomeomorph R c hR hc hc1).symm_apply_apply
  right_inv := (smallNormalizerHomeomorph R c hR hc hc1).apply_symm_apply
  contMDiff_toFun := (smallNormalizerMap_smooth R c hR hc).contMDiff
  contMDiff_invFun := (smallNormalizerHomeomorphInverse_smooth R c hR hc hc1).contMDiff
/-- Actual τ 도함수는 [0,1] 밖에서 영이며 그 닫힌구간으로 compact support를 공급한다. -/
private theorem transition_deriv_compact : HasCompactSupport (deriv Real.smoothTransition) := by
  apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))
  intro u hu
  by_cases h0 : u ≤ 0
  · rw [transition_deriv_formula, expNegInvGlue.zero_of_nonpos h0]
    simp
  · exact transition_deriv_zero_of_one_le u (by
      by_contra h1
      exact hu ⟨(lt_of_not_ge h0).le, (lt_of_not_ge h1).le⟩)

private theorem transition_global_deriv_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, ‖deriv Real.smoothTransition u‖ ≤ M := by
  obtain ⟨M, hM⟩ :=
    ((Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).continuous_deriv
      (by simp)).bounded_above_of_compact_support transition_deriv_compact
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩

private def timeTransitionConstant : ℝ≥0 :=
  ⟨transition_global_deriv_bound.choose, transition_global_deriv_bound.choose_spec.1⟩

private theorem transition_global_lipschitz : LipschitzWith timeTransitionConstant Real.smoothTransition := by
  apply lipschitzWith_of_nnnorm_deriv_le
    ((Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).differentiable (by simp))
  intro u
  exact_mod_cast transition_global_deriv_bound.choose_spec.2 u

private def jointNormalizerConstant (c : ℝ) (hc : 0 < c) : ℝ≥0 :=
  (timeTransitionConstant + 1) * smallNormalizerConstant c hc

private def jointNormalizerError (R c : ℝ) (hR : 0 < R) (hc : 0 < c)
    (z : ℝ × Plane) : ℝ × Plane :=
  (0, Real.smoothTransition z.1 • normalizerSupportedError (smallNormalizerRadius R c hR hc) z.2)

private theorem jointNormalizerError_smooth (R c : ℝ) (hR : 0 < R) (hc : 0 < c) :
    ContDiff ℝ ∞ (jointNormalizerError R c hR hc) := by
  exact contDiff_const.prodMk
    ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
      ((normalizerSupportedError_smooth _).comp contDiff_snd))

/-- Whole real time에서도 τ의 actual 전역 Lip상계와 실제error의 값·Lip상계를 함께 쓴다. -/
private theorem jointNormalizerError_lipschitz (R c : ℝ) (hR : 0 < R) (hc : 0 < c) :
    LipschitzWith (jointNormalizerConstant c hc) (jointNormalizerError R c hR hc) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  let e := normalizerSupportedError (smallNormalizerRadius R c hR hc)
  have hτ : ‖Real.smoothTransition z.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have he : ‖e z.2 - e w.2‖ ≤ c / 2 * ‖z.2 - w.2‖ :=
    (smallNormalizerError_lipschitz R c hR hc).norm_sub_le _ _
  have hv : ‖e w.2‖ ≤ c / 2 := (smallNormalizerError_bounds R c hR hc w.2).1
  have ht := transition_global_lipschitz.norm_sub_le z.1 w.1
  have hsplit : Real.smoothTransition z.1 • e z.2 - Real.smoothTransition w.1 • e w.2 =
      Real.smoothTransition z.1 • (e z.2 - e w.2) +
        (Real.smoothTransition z.1 - Real.smoothTransition w.1) • e w.2 := by
    rw [smul_sub, sub_smul]
    abel
  rw [dist_eq_norm, dist_eq_norm]
  change ‖((0 : ℝ) - 0, Real.smoothTransition z.1 • e z.2 -
    Real.smoothTransition w.1 • e w.2)‖ ≤ (jointNormalizerConstant c hc : ℝ) * ‖z - w‖
  simp only [sub_self, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
  rw [hsplit]
  calc
    _ ≤ ‖Real.smoothTransition z.1 • (e z.2 - e w.2)‖ +
        ‖(Real.smoothTransition z.1 - Real.smoothTransition w.1) • e w.2‖ := norm_add_le _ _
    _ = ‖Real.smoothTransition z.1‖ * ‖e z.2 - e w.2‖ +
        ‖Real.smoothTransition z.1 - Real.smoothTransition w.1‖ * ‖e w.2‖ := by rw [norm_smul, norm_smul]
    _ ≤ 1 * (c / 2 * ‖z.2 - w.2‖) +
        ((timeTransitionConstant : ℝ) * ‖z.1 - w.1‖) * (c / 2) := by gcongr
    _ ≤ 1 * (c / 2 * ‖z - w‖) +
        ((timeTransitionConstant : ℝ) * ‖z - w‖) * (c / 2) := by
      gcongr
      · exact norm_snd_le (z - w)
      · exact norm_fst_le (z - w)
    _ = (jointNormalizerConstant c hc : ℝ) * ‖z - w‖ := by
      change 1 * (c / 2 * ‖z - w‖) +
        ((timeTransitionConstant : ℝ) * ‖z - w‖) * (c / 2) =
        (((timeTransitionConstant : ℝ) + 1) * (c / 2)) * ‖z - w‖
      ring

private theorem jointNormalizerConstant_lt_one (c : ℝ) (hc : 0 < c)
    (hsmall : c ≤ ((timeTransitionConstant : ℝ) + 1)⁻¹) : jointNormalizerConstant c hc < 1 := by
  apply NNReal.coe_lt_coe.mp
  change ((timeTransitionConstant : ℝ) + 1) * (c / 2) < 1
  have hp : 0 < (timeTransitionConstant : ℝ) + 1 := by positivity
  have hb := mul_le_mul_of_nonneg_right hsmall hp.le
  rw [inv_mul_cancel₀ hp.ne'] at hb
  nlinarith

private def jointNormalizerMap (R c : ℝ) (hR : 0 < R) (hc : 0 < c)
    (z : ℝ × Plane) : ℝ × Plane := z + jointNormalizerError R c hR hc z

private theorem jointNormalizerMap_smooth (R c : ℝ) (hR : 0 < R) (hc : 0 < c) :
    ContDiff ℝ ∞ (jointNormalizerMap R c hR hc) := contDiff_id.add (jointNormalizerError_smooth R c hR hc)

private theorem jointNormalizerMap_fst (R c : ℝ) (hR : 0 < R) (hc : 0 < c) (z : ℝ × Plane) :
    (jointNormalizerMap R c hR hc z).1 = z.1 := by simp [jointNormalizerMap, jointNormalizerError]

private theorem jointNormalizerMap_approximates (R c : ℝ) (hR : 0 < R) (hc : 0 < c) :
    ApproximatesLinearOn (jointNormalizerMap R c hR hc)
      (ContinuousLinearMap.id ℝ (ℝ × Plane)) univ (jointNormalizerConstant c hc) := by
  intro z _ w _
  have he : jointNormalizerMap R c hR hc z - jointNormalizerMap R c hR hc w -
      (ContinuousLinearMap.id ℝ (ℝ × Plane)) (z - w) =
      jointNormalizerError R c hR hc z - jointNormalizerError R c hR hc w := by
    simp only [jointNormalizerMap, ContinuousLinearMap.id_apply]
    abel
  rw [he]
  exact (jointNormalizerError_lipschitz R c hR hc).norm_sub_le z w

/-- Whole-real joint map의 actual Banach 역함수를 구성한다. -/
private def jointNormalizerHomeomorph (R c : ℝ) (hR : 0 < R) (hc : 0 < c)
    (hsmall : c ≤ ((timeTransitionConstant : ℝ) + 1)⁻¹) : (ℝ × Plane) ≃ₜ (ℝ × Plane) :=
  (jointNormalizerMap_approximates R c hR hc).toHomeomorph (jointNormalizerMap R c hR hc)
    (f' := ContinuousLinearEquiv.refl ℝ (ℝ × Plane))
    (Or.inr (by simpa using jointNormalizerConstant_lt_one c hc hsmall))

private theorem jointNormalizerHomeomorph_apply (R c : ℝ) (hR : 0 < R) (hc : 0 < c)
    (hsmall : c ≤ ((timeTransitionConstant : ℝ) + 1)⁻¹) (z : ℝ × Plane) :
    jointNormalizerHomeomorph R c hR hc hsmall z = jointNormalizerMap R c hR hc z := rfl

private theorem jointNormalizerMap_derivativeEquiv (R c : ℝ) (hR : 0 < R) (hc : 0 < c)
    (hsmall : c ≤ ((timeTransitionConstant : ℝ) + 1)⁻¹) (z : ℝ × Plane) :
    ∃ L : (ℝ × Plane) ≃L[ℝ] (ℝ × Plane), HasFDerivAt (jointNormalizerMap R c hR hc)
      (L : (ℝ × Plane) →L[ℝ] (ℝ × Plane)) z := by
  let D := fderiv ℝ (jointNormalizerError R c hR hc) z
  have hD : ‖D‖ ≤ (jointNormalizerConstant c hc : ℝ) :=
    norm_fderiv_le_of_lipschitz ℝ (jointNormalizerError_lipschitz R c hR hc)
  have hsmallD : ‖ContinuousLinearMap.id ℝ (ℝ × Plane) + D -
      ContinuousLinearMap.id ℝ (ℝ × Plane)‖ < 1 := by
    rw [add_sub_cancel_left]
    exact lt_of_le_of_lt hD (by exact_mod_cast jointNormalizerConstant_lt_one c hc hsmall)
  have hbij := small_linear_bijective (ContinuousLinearMap.id ℝ (ℝ × Plane) + D) hsmallD
  let L := ContinuousLinearEquiv.ofBijective (ContinuousLinearMap.id ℝ (ℝ × Plane) + D)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  refine ⟨L, ?_⟩
  exact (hasFDerivAt_id z).add
    ((jointNormalizerError_smooth R c hR hc).differentiable (by simp) z).hasFDerivAt

private theorem jointNormalizerHomeomorphInverse_smooth (R c : ℝ) (hR : 0 < R) (hc : 0 < c)
    (hsmall : c ≤ ((timeTransitionConstant : ℝ) + 1)⁻¹) :
    ContDiff ℝ ∞ (fun z : ℝ × Plane => (jointNormalizerHomeomorph R c hR hc hsmall).symm z) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  let H := jointNormalizerHomeomorph R c hR hc hsmall
  obtain ⟨L, hL⟩ := jointNormalizerMap_derivativeEquiv R c hR hc hsmall (H.symm z)
  exact H.toOpenPartialHomeomorph.contDiffAt_symm (mem_univ z) hL
    (jointNormalizerMap_smooth R c hR hc).contDiffAt

private theorem jointNormalizerInverse_fst (R c : ℝ) (hR : 0 < R) (hc : 0 < c)
    (hsmall : c ≤ ((timeTransitionConstant : ℝ) + 1)⁻¹) (z : ℝ × Plane) :
    ((jointNormalizerHomeomorph R c hR hc hsmall).symm z).1 = z.1 := by
  have h := congrArg Prod.fst ((jointNormalizerHomeomorph R c hR hc hsmall).apply_symm_apply z)
  change (jointNormalizerMap R c hR hc
    ((jointNormalizerHomeomorph R c hR hc hsmall).symm z)).1 = z.1 at h
  rwa [jointNormalizerMap_fst] at h

private theorem unitJointInclusion_smooth :
    ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, Plane)) 𝓘(ℝ, ℝ × Plane) ∞
      (fun p : unitInterval × Plane => ((p.1 : ℝ), p.2)) := by
  apply (contMDiff_prod_module_iff _).mpr
  exact ⟨contMDiff_subtypeVal_Icc.comp contMDiff_fst, contMDiff_snd⟩

private def unitJointNormalizerMap (R c : ℝ) (hR : 0 < R) (hc : 0 < c)
    (p : unitInterval × Plane) : unitInterval × Plane :=
  (p.1, (jointNormalizerMap R c hR hc ((p.1 : ℝ), p.2)).2)

private def unitJointNormalizerInverse (R c : ℝ) (hR : 0 < R) (hc : 0 < c)
    (hsmall : c ≤ ((timeTransitionConstant : ℝ) + 1)⁻¹) (p : unitInterval × Plane) :
    unitInterval × Plane :=
  (p.1, ((jointNormalizerHomeomorph R c hR hc hsmall).symm ((p.1 : ℝ), p.2)).2)

private theorem unitJointNormalizerMap_smooth (R c : ℝ) (hR : 0 < R) (hc : 0 < c) :
    ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, Plane)) ((𝓡∂ 1).prod 𝓘(ℝ, Plane)) ∞
      (unitJointNormalizerMap R c hR hc) :=
  contMDiff_fst.prodMk ((jointNormalizerMap_smooth R c hR hc).snd.comp_contMDiff unitJointInclusion_smooth)

private theorem unitJointNormalizerInverse_smooth (R c : ℝ) (hR : 0 < R) (hc : 0 < c)
    (hsmall : c ≤ ((timeTransitionConstant : ℝ) + 1)⁻¹) :
    ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, Plane)) ((𝓡∂ 1).prod 𝓘(ℝ, Plane)) ∞
      (unitJointNormalizerInverse R c hR hc hsmall) :=
  contMDiff_fst.prodMk
    ((jointNormalizerHomeomorphInverse_smooth R c hR hc hsmall).snd.comp_contMDiff unitJointInclusion_smooth)

private theorem unitJointNormalizer_left_inv (R c : ℝ) (hR : 0 < R) (hc : 0 < c)
    (hsmall : c ≤ ((timeTransitionConstant : ℝ) + 1)⁻¹) (p : unitInterval × Plane) :
    unitJointNormalizerInverse R c hR hc hsmall (unitJointNormalizerMap R c hR hc p) = p := by
  apply Prod.ext
  · rfl
  change ((jointNormalizerHomeomorph R c hR hc hsmall).symm
    ((p.1 : ℝ), (jointNormalizerMap R c hR hc ((p.1 : ℝ), p.2)).2)).2 = p.2
  have hp : ((p.1 : ℝ), (jointNormalizerMap R c hR hc ((p.1 : ℝ), p.2)).2) =
      jointNormalizerMap R c hR hc ((p.1 : ℝ), p.2) :=
    Prod.ext (jointNormalizerMap_fst R c hR hc _).symm rfl
  rw [hp]
  exact congrArg Prod.snd ((jointNormalizerHomeomorph R c hR hc hsmall).symm_apply_apply _)

private theorem unitJointNormalizer_right_inv (R c : ℝ) (hR : 0 < R) (hc : 0 < c)
    (hsmall : c ≤ ((timeTransitionConstant : ℝ) + 1)⁻¹) (p : unitInterval × Plane) :
    unitJointNormalizerMap R c hR hc (unitJointNormalizerInverse R c hR hc hsmall p) = p := by
  apply Prod.ext
  · rfl
  change (jointNormalizerMap R c hR hc ((p.1 : ℝ),
    ((jointNormalizerHomeomorph R c hR hc hsmall).symm ((p.1 : ℝ), p.2)).2)).2 = p.2
  have hp : ((p.1 : ℝ), ((jointNormalizerHomeomorph R c hR hc hsmall).symm ((p.1 : ℝ), p.2)).2) =
      (jointNormalizerHomeomorph R c hR hc hsmall).symm ((p.1 : ℝ), p.2) :=
    Prod.ext (jointNormalizerInverse_fst R c hR hc hsmall ((p.1 : ℝ), p.2)).symm rfl
  rw [hp]
  exact congrArg Prod.snd ((jointNormalizerHomeomorph R c hR hc hsmall).apply_symm_apply _)

/-- Same actual supported error의 native joint diffeotopy; whole joint inverse∞를 실제 공급한다. -/
private def smallNormalizerMotion (R c : ℝ) (hR : 0 < R) (hc : 0 < c)
    (hsmall : c ≤ ((timeTransitionConstant : ℝ) + 1)⁻¹) :
    TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane where
  toDiffeomorph :=
    { toFun := unitJointNormalizerMap R c hR hc
      invFun := unitJointNormalizerInverse R c hR hc hsmall
      left_inv := unitJointNormalizer_left_inv R c hR hc hsmall
      right_inv := unitJointNormalizer_right_inv R c hR hc hsmall
      contMDiff_toFun := unitJointNormalizerMap_smooth R c hR hc
      contMDiff_invFun := unitJointNormalizerInverse_smooth R c hR hc hsmall }
  fst_apply _ := rfl
  snd_apply_zero' p := by
    change p + Real.smoothTransition (0 : ℝ) •
      normalizerSupportedError (smallNormalizerRadius R c hR hc) p = p
    rw [Real.smoothTransition.zero, zero_smul, add_zero]

private theorem smallNormalizerMotion_apply (R c : ℝ) (hR : 0 < R) (hc : 0 < c)
    (hsmall : c ≤ ((timeTransitionConstant : ℝ) + 1)⁻¹) (t : unitInterval) (p : Plane) :
    smallNormalizerMotion R c hR hc hsmall (t, p) =
      p + Real.smoothTransition (t : ℝ) • normalizerSupportedError (smallNormalizerRadius R c hR hc) p := rfl

private theorem smallNormalizerMotion_final (R c : ℝ) (hR : 0 < R) (hc : 0 < c)
    (hsmall : c ≤ ((timeTransitionConstant : ℝ) + 1)⁻¹) (p : Plane) :
    smallNormalizerMotion R c hR hc hsmall (1, p) = smallNormalizerMap R c hR hc p := by
  rw [smallNormalizerMotion_apply]
  change p + Real.smoothTransition (1 : ℝ) •
    normalizerSupportedError (smallNormalizerRadius R c hR hc) p =
    p + normalizerSupportedError (smallNormalizerRadius R c hR hc) p
  rw [Real.smoothTransition.one, one_smul]

/-- 각 CLOSED piece의 값 equality와 실제 wholeclock 미분을 one-sided uniqueness로 연결한다. -/
private theorem actual_clock_deriv_from_closed_piece {a b r : ℝ} {f : ℝ → Plane} {v : Plane}
    (hab : a < b) (hr : r ∈ Icc a b)
    (hpiece : ∀ s ∈ Icc a b, afterRIII.curve (clockPoint s) = f s)
    (hder : HasDerivAt f v r) :
    deriv (fun s : ℝ => afterRIII.curve (clockPoint s)) r = v :=
  UniqueDiffWithinAt.eq_deriv (Icc a b) (uniqueDiffOn_Icc hab r hr)
    (actual_clock_hasDerivAt r).hasDerivWithinAt
    (hder.hasDerivWithinAt.congr_of_mem hpiece hr)

private theorem actual_clock_deriv_left (r : ℝ) (hr : r ∈ Icc (5 / 8 : ℝ) 1) :
    deriv (fun s : ℝ => afterRIII.curve (clockPoint s)) r = leftUpperVelocity r :=
  actual_clock_deriv_from_closed_piece (by norm_num) hr
    after_left_upper (leftUpperPiece_hasDerivAt r)

private theorem actual_clock_deriv_upper (r : ℝ) (hr : r ∈ Icc (1 : ℝ) 3) :
    deriv (fun s : ℝ => afterRIII.curve (clockPoint s)) r =
      (1 / 2 : ℝ) • upperLoopVelocity ((r - 1) / 2) := by
  apply actual_clock_deriv_from_closed_piece (by norm_num) hr after_upper_connector
  have hinner : HasDerivAt (fun s : ℝ => (s - 1) / 2) (1 / 2 : ℝ) r := by
    (convert ((hasDerivAt_id r).sub_const 1).div_const 2 using 1; norm_num)
  exact (upperLoopPiece_hasDerivAt ((r - 1) / 2)).scomp r hinner

private theorem actual_clock_deriv_right (r : ℝ) (hr : r ∈ Icc (3 : ℝ) 4) :
    deriv (fun s : ℝ => afterRIII.curve (clockPoint s)) r = rightLoopVelocity (r - 3) := by
  apply actual_clock_deriv_from_closed_piece (by norm_num) hr after_right_piece
  convert (rightLoopPiece_hasDerivAt (r - 3)).scomp r
    ((hasDerivAt_id r).sub_const 3) using 1
  all_goals first
  | rfl
  | (ext i; change rightLoopVelocity (r - 3) i = (1 : ℝ) * rightLoopVelocity (r - 3) i; rw [one_mul])

private theorem actual_clock_deriv_lower (r : ℝ) (hr : r ∈ Icc (4 : ℝ) 6) :
    deriv (fun s : ℝ => afterRIII.curve (clockPoint s)) r =
      (-1 / 2 : ℝ) • lowerLoopVelocity ((6 - r) / 2) := by
  apply actual_clock_deriv_from_closed_piece (by norm_num) hr after_lower_connector
  have hinner : HasDerivAt (fun s : ℝ => (6 - s) / 2) (-1 / 2 : ℝ) r := by
    convert ((hasDerivAt_const r (6 : ℝ)).sub (hasDerivAt_id r)).div_const 2 using 1 <;> norm_num
  exact (lowerLoopPiece_hasDerivAt ((6 - r) / 2)).scomp r hinner

private theorem actual_clock_deriv_last (r : ℝ) (hr : r ∈ Icc (6 : ℝ) (51 / 8)) :
    deriv (fun s : ℝ => afterRIII.curve (clockPoint s)) r = lastLoopVelocity r :=
  actual_clock_deriv_from_closed_piece (by norm_num) hr after_last_piece (lastLoopPiece_hasDerivAt r)

private theorem det2_smul_right (p v : Plane) (a : ℝ) : det2 p (a • v) = a * det2 p v := by
  simp only [det2, Pi.smul_apply, smul_eq_mul]
  ring

private theorem lastLoop_det_eq (r : ℝ) :
    det2 (reflectY (leftUpperPiece (7 - r))) (lastLoopVelocity r) =
      det2 (leftUpperPiece (7 - r)) (leftUpperVelocity (7 - r)) := by
  simp [det2, reflectY, leftUpperPiece, leftUpperVelocity, lastLoopVelocity]

/-- Actual native velocity의 strict star determinant가 다섯 CLOSED piece와 모든 seam에서 성립한다. -/
private theorem actual_clock_det_neg (r : ℝ) (hr : r ∈ Icc (5 / 8 : ℝ) (51 / 8)) :
    det2 (afterRIII.curve (clockPoint r))
      (deriv (fun s : ℝ => afterRIII.curve (clockPoint s)) r) < 0 := by
  by_cases h1 : r ≤ 1
  · have hi : r ∈ Icc (5 / 8 : ℝ) 1 := ⟨hr.1, h1⟩
    rw [after_left_upper r hi, actual_clock_deriv_left r hi]
    exact leftUpper_det_neg r hi
  have hr1 : 1 ≤ r := (lt_of_not_ge h1).le
  by_cases h3 : r ≤ 3
  · have hi : r ∈ Icc (1 : ℝ) 3 := ⟨hr1, h3⟩
    rw [after_upper_connector r hi, actual_clock_deriv_upper r hi, det2_smul_right]
    have hn := upperLoop_det_neg ((r - 1) / 2) (by constructor <;> linarith)
    nlinarith
  have hr3 : 3 ≤ r := (lt_of_not_ge h3).le
  by_cases h4 : r ≤ 4
  · have hi : r ∈ Icc (3 : ℝ) 4 := ⟨hr3, h4⟩
    rw [after_right_piece r hi, actual_clock_deriv_right r hi]
    exact rightLoop_det_neg _
  have hr4 : 4 ≤ r := (lt_of_not_ge h4).le
  by_cases h6 : r ≤ 6
  · have hi : r ∈ Icc (4 : ℝ) 6 := ⟨hr4, h6⟩
    rw [after_lower_connector r hi, actual_clock_deriv_lower r hi, det2_smul_right]
    have hp := lowerLoop_det_pos ((6 - r) / 2) (by constructor <;> linarith)
    nlinarith
  have hi : r ∈ Icc (6 : ℝ) (51 / 8) := ⟨(lt_of_not_ge h6).le, hr.2⟩
  rw [after_last_piece r hi, actual_clock_deriv_last r hi, lastLoop_det_eq]
  exact leftUpper_det_neg (7 - r) (by constructor <;> linarith [hi.1, hi.2])

private theorem actual_clock_det_continuous :
    Continuous (fun r : ℝ => det2 (afterRIII.curve (clockPoint r))
      (deriv (fun s : ℝ => afterRIII.curve (clockPoint s)) r)) := by
  have hγ := actual_clock_smooth.continuous
  have hv := actual_clock_smooth.continuous_deriv (by simp)
  exact (((continuous_apply 0).comp hγ).mul ((continuous_apply 1).comp hv)).sub
    (((continuous_apply 1).comp hγ).mul ((continuous_apply 0).comp hv))

private theorem actual_clock_uniform_det_margin :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Icc (5 / 8 : ℝ) (51 / 8),
      det2 (afterRIII.curve (clockPoint r))
        (deriv (fun s : ℝ => afterRIII.curve (clockPoint s)) r) ≤ -δ := by
  obtain ⟨δ, hδ, hb⟩ := (isCompact_Icc : IsCompact (Icc (5 / 8 : ℝ) (51 / 8))).exists_forall_le'
    actual_clock_det_continuous.neg.continuousOn (fun r hr => neg_pos.mpr (actual_clock_det_neg r hr))
  refine ⟨δ, hδ, fun r hr => ?_⟩
  have hg := hb r hr
  change δ ≤ -det2 (afterRIII.curve (clockPoint r))
    (deriv (fun s : ℝ => afterRIII.curve (clockPoint s)) r) at hg
  linarith

private theorem actual_clock_position_velocity_bound :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ r ∈ Icc (5 / 8 : ℝ) (51 / 8),
      ‖afterRIII.curve (clockPoint r)‖ ≤ M ∧
      ‖deriv (fun s : ℝ => afterRIII.curve (clockPoint s)) r‖ ≤ M := by
  let f := fun r : ℝ => ‖afterRIII.curve (clockPoint r)‖ +
    ‖deriv (fun s : ℝ => afterRIII.curve (clockPoint s)) r‖ + 1
  have hf : Continuous f :=
    (actual_clock_smooth.continuous.norm.add
      (actual_clock_smooth.continuous_deriv (by simp)).norm).add continuous_const
  obtain ⟨r, hr, hmax⟩ := (isCompact_Icc : IsCompact (Icc (5 / 8 : ℝ) (51 / 8))).exists_isMaxOn
    ⟨5 / 8, by norm_num⟩ hf.continuousOn
  refine ⟨f r, ?_, ?_⟩
  · dsimp [f]
    linarith [norm_nonneg (afterRIII.curve (clockPoint r)),
      norm_nonneg (deriv (fun s : ℝ => afterRIII.curve (clockPoint s)) r)]
  · intro s hs
    have hm := hmax hs
    dsimp [f] at hm ⊢
    constructor <;> linarith [norm_nonneg (afterRIII.curve (clockPoint s)),
      norm_nonneg (deriv (fun s : ℝ => afterRIII.curve (clockPoint s)) s)]

private theorem det2_abs_le (p v : Plane) : |det2 p v| ≤ 2 * ‖p‖ * ‖v‖ := by
  have hp : ∀ i : Fin 2, |p i| ≤ ‖p‖ := fun i => by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm p i
  have hv : ∀ i : Fin 2, |v i| ≤ ‖v‖ := fun i => by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i
  calc
    |det2 p v| ≤ ‖p 0 * v 1‖ + ‖p 1 * v 0‖ := by
      simpa only [det2, Real.norm_eq_abs] using norm_sub_le (p 0 * v 1) (p 1 * v 0)
    _ = |p 0| * |v 1| + |p 1| * |v 0| := by simp only [Real.norm_eq_abs, abs_mul]
    _ ≤ ‖p‖ * ‖v‖ + ‖p‖ * ‖v‖ := by
      gcongr <;> first | exact hp _ | exact hv _
    _ = 2 * ‖p‖ * ‖v‖ := by ring

private theorem small_linear_inverse_bounds {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (D : V →L[ℝ] V) (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (hD : ‖D‖ ≤ c / 2)
    (v w : V) (hvw : v + D v = w) : ‖v‖ ≤ 2 * ‖w‖ ∧ ‖v - w‖ ≤ c * ‖w‖ := by
  have hDv : ‖D v‖ ≤ c / 2 * ‖v‖ :=
    (D.le_opNorm v).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg v))
  have he : v = w - D v := eq_sub_of_add_eq hvw
  have hb : ‖v‖ ≤ ‖w‖ + c / 2 * ‖v‖ := calc
    ‖v‖ = ‖w - D v‖ := congrArg norm he
    _ ≤ ‖w‖ + ‖D v‖ := norm_sub_le _ _
    _ ≤ ‖w‖ + c / 2 * ‖v‖ := add_le_add le_rfl hDv
  have hh : c / 2 * ‖v‖ ≤ (1 / 2 : ℝ) * ‖v‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v)
  have hv : ‖v‖ ≤ 2 * ‖w‖ := by linarith
  refine ⟨hv, ?_⟩
  have hdiff : v - w = -(D v) := by
    calc
      v - w = v - (v + D v) := congrArg (fun q : V => v - q) hvw.symm
      _ = -(D v) := by abel
  rw [hdiff, norm_neg]
  calc
    ‖D v‖ ≤ c / 2 * ‖v‖ := hDv
    _ ≤ c / 2 * (2 * ‖w‖) := mul_le_mul_of_nonneg_left hv (by positivity)
    _ = c * ‖w‖ := by ring

private theorem smallNormalizerInverse_position_bound (R c : ℝ) (hR : 0 < R) (hc : 0 < c)
    (hc1 : c ≤ 1) (p : Plane) :
    ‖(smallNormalizerHomeomorph R c hR hc hc1).symm p - p‖ ≤ c / 2 := by
  let x := (smallNormalizerHomeomorph R c hR hc hc1).symm p
  let e := normalizerSupportedError (smallNormalizerRadius R c hR hc) x
  have h : x + e = p := (smallNormalizerHomeomorph R c hR hc hc1).apply_symm_apply p
  have he : x - p = -e := by
    calc
      x - p = x - (x + e) := congrArg (fun q : Plane => x - q) h.symm
      _ = -e := by abel
  change ‖x - p‖ ≤ c / 2
  rw [he, norm_neg]
  exact (smallNormalizerError_bounds R c hR hc x).1

private theorem smallNormalizerInverse_velocity_bound (R c : ℝ) (hR : 0 < R) (hc : 0 < c)
    (hc1 : c ≤ 1) (p w : Plane) :
    let v := fderiv ℝ (fun q : Plane => (smallNormalizerHomeomorph R c hR hc hc1).symm q) p w
    ‖v‖ ≤ 2 * ‖w‖ ∧ ‖v - w‖ ≤ c * ‖w‖ := by
  let H := smallNormalizerHomeomorph R c hR hc hc1
  let x := H.symm p
  let D := fderiv ℝ (normalizerSupportedError (smallNormalizerRadius R c hR hc)) x
  obtain ⟨L, hL⟩ := smallNormalizerMap_derivativeEquiv R c hR hc hc1 x
  have hFD : HasFDerivAt (smallNormalizerMap R c hR hc) (ContinuousLinearMap.id ℝ Plane + D) x :=
    (hasFDerivAt_id x).add
      ((normalizerSupportedError_smooth _).differentiable (by simp) x).hasFDerivAt
  have hEq : (L : Plane →L[ℝ] Plane) = ContinuousLinearMap.id ℝ Plane + D := hL.unique hFD
  have hInv : HasFDerivAt (fun q : Plane => H.symm q) (L.symm : Plane →L[ℝ] Plane) p :=
    H.toOpenPartialHomeomorph.hasFDerivAt_symm (mem_univ p) hL
  have ht : (L.symm w) + D (L.symm w) = w := by
    change (ContinuousLinearMap.id ℝ Plane + D) (L.symm w) = w
    rw [← hEq]
    exact L.apply_symm_apply w
  change ‖fderiv ℝ (fun q : Plane => H.symm q) p w‖ ≤ 2 * ‖w‖ ∧
    ‖fderiv ℝ (fun q : Plane => H.symm q) p w - w‖ ≤ c * ‖w‖
  rw [hInv.fderiv]
  exact small_linear_inverse_bounds D c hc hc1 (smallNormalizerError_bounds R c hR hc x).2 _ _ ht

private theorem smallNormalizerMotion_center (R c : ℝ) (hR : 0 < R) (hc : 0 < c)
    (hsmall : c ≤ ((timeTransitionConstant : ℝ) + 1)⁻¹) (t : unitInterval) :
    smallNormalizerMotion R c hR hc hsmall (t, crossingCenter) = crossingCenter := by
  have he : normalizerSupportedError (smallNormalizerRadius R c hR hc) crossingCenter = 0 := by
    have h := smallNormalizerMap_center R c hR hc
    change crossingCenter + normalizerSupportedError (smallNormalizerRadius R c hR hc) crossingCenter = crossingCenter at h
    exact add_eq_left.mp h
  rw [smallNormalizerMotion_apply, he, smul_zero, add_zero]

private theorem smallNormalizerMotion_origin (R c : ℝ) (hR : 0 < R) (hc : 0 < c)
    (hsmall : c ≤ ((timeTransitionConstant : ℝ) + 1)⁻¹)
    (hR0 : R ≤ dist (0 : Plane) crossingCenter) (t : unitInterval) :
    smallNormalizerMotion R c hR hc hsmall (t, 0) = 0 := by
  have he : normalizerSupportedError (smallNormalizerRadius R c hR hc) 0 = 0 := by
    have h := smallNormalizerMap_origin R c hR hc hR0
    change (0 : Plane) + normalizerSupportedError (smallNormalizerRadius R c hR hc) 0 = 0 at h
    simpa only [zero_add] using h
  rw [smallNormalizerMotion_apply, he, smul_zero, add_zero]

private theorem smallNormalizerMotion_uniform_compact (R c : ℝ) (hR : 0 < R) (hc : 0 < c)
    (hsmall : c ≤ ((timeTransitionConstant : ℝ) + 1)⁻¹) :
    ∃ K : Set Plane, IsCompact K ∧ ∀ t : unitInterval, ∀ p : Plane,
      p ∉ K → smallNormalizerMotion R c hR hc hsmall (t, p) = p := by
  let e := normalizerSupportedError (smallNormalizerRadius R c hR hc)
  refine ⟨tsupport e, normalizerSupportedError_compact _ (smallNormalizerRadius_pos R c hR hc), ?_⟩
  intro t p hp
  have he : e p = 0 := by
    by_contra hn
    exact hp (subset_closure hn)
  rw [smallNormalizerMotion_apply]
  change p + Real.smoothTransition (t : ℝ) • e p = p
  rw [he, smul_zero, add_zero]

private theorem det2_perturbation_bound (x p v w : Plane) (c M : ℝ) (hc : 0 < c) (hM : 0 ≤ M)
    (hx : ‖x - p‖ ≤ c / 2) (hp : ‖p‖ ≤ M) (hw : ‖w‖ ≤ M)
    (hv : ‖v‖ ≤ 2 * ‖w‖) (hvw : ‖v - w‖ ≤ c * ‖w‖) :
    |det2 x v - det2 p w| ≤ 2 * c * (M + 1) * M := by
  have hvel : ‖v‖ ≤ 2 * M := hv.trans (mul_le_mul_of_nonneg_left hw (by norm_num))
  have hdiff : ‖v - w‖ ≤ c * M := hvw.trans (mul_le_mul_of_nonneg_left hw hc.le)
  have he : det2 x v - det2 p w = det2 (x - p) v + det2 p (v - w) := by
    simp only [det2, Pi.sub_apply]
    ring
  rw [he]
  calc
    _ ≤ |det2 (x - p) v| + |det2 p (v - w)| := by
      simpa only [Real.norm_eq_abs] using norm_add_le (det2 (x - p) v) (det2 p (v - w))
    _ ≤ 2 * ‖x - p‖ * ‖v‖ + 2 * ‖p‖ * ‖v - w‖ :=
      add_le_add (det2_abs_le _ _) (det2_abs_le _ _)
    _ ≤ 2 * (c / 2) * (2 * M) + 2 * M * (c * M) := by gcongr
    _ = 2 * c * (M + 1) * M := by ring

private def normalizerStarMargin : ℝ := actual_clock_uniform_det_margin.choose
private def normalizerStarBound : ℝ := actual_clock_position_velocity_bound.choose

private theorem normalizerStarMargin_pos : 0 < normalizerStarMargin :=
  actual_clock_uniform_det_margin.choose_spec.1

private theorem normalizerStarBound_ge_one : 1 ≤ normalizerStarBound :=
  actual_clock_position_velocity_bound.choose_spec.1

private theorem smallNormalizerInverse_loop_det_neg (R c : ℝ) (hR : 0 < R) (hc : 0 < c)
    (hc1 : c ≤ 1) (hstar : c ≤ normalizerStarMargin / (8 * (normalizerStarBound + 1) ^ 2))
    (r : ℝ) (hr : r ∈ Icc (5 / 8 : ℝ) (51 / 8)) :
    det2 ((smallNormalizerHomeomorph R c hR hc hc1).symm (afterRIII.curve (clockPoint r)))
      (deriv (fun s : ℝ => (smallNormalizerHomeomorph R c hR hc hc1).symm
        (afterRIII.curve (clockPoint s))) r) < 0 := by
  let H := smallNormalizerHomeomorph R c hR hc hc1
  let p := afterRIII.curve (clockPoint r)
  let w := deriv (fun s : ℝ => afterRIII.curve (clockPoint s)) r
  let x := H.symm p
  let v := fderiv ℝ (fun q : Plane => H.symm q) p w
  have hd : HasDerivAt (fun s : ℝ => H.symm (afterRIII.curve (clockPoint s))) v r := by
    convert ((smallNormalizerHomeomorphInverse_smooth R c hR hc hc1).differentiable
      (by simp) p).hasFDerivAt.comp_hasDerivAt r (actual_clock_hasDerivAt r) using 1
    rfl
  rw [hd.deriv]
  change det2 x v < 0
  have hbounds := actual_clock_position_velocity_bound.choose_spec.2 r hr
  have hx := smallNormalizerInverse_position_bound R c hR hc hc1 p
  have hv := smallNormalizerInverse_velocity_bound R c hR hc hc1 p w
  have hM := normalizerStarBound_ge_one
  have habs := det2_perturbation_bound x p v w c normalizerStarBound hc (by linarith)
    hx hbounds.1 hbounds.2 hv.1 hv.2
  have hmarg := actual_clock_uniform_det_margin.choose_spec.2 r hr
  change det2 p w ≤ -normalizerStarMargin at hmarg
  have hden : 0 < 8 * (normalizerStarBound + 1) ^ 2 := by positivity
  have hmul := (le_div_iff₀ hden).mp hstar
  have hprod : 2 * c * (normalizerStarBound + 1) * normalizerStarBound ≤
      2 * c * (normalizerStarBound + 1) ^ 2 := by
    calc
      _ ≤ 2 * c * (normalizerStarBound + 1) * (normalizerStarBound + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have hsmall : 2 * c * (normalizerStarBound + 1) * normalizerStarBound < normalizerStarMargin := by
    nlinarith [normalizerStarMargin_pos]
  have he := (le_abs_self (det2 x v - det2 p w)).trans habs
  linarith

private def normalizerTolerance : ℝ :=
  min (1 / 2) (min ((timeTransitionConstant : ℝ) + 1)⁻¹
    (normalizerStarMargin / (8 * (normalizerStarBound + 1) ^ 2)))

private theorem normalizerTolerance_pos : 0 < normalizerTolerance := by
  have hM := normalizerStarBound_ge_one
  have hd : 0 < 8 * (normalizerStarBound + 1) ^ 2 := by positivity
  exact lt_min (by norm_num) (lt_min (by positivity) (div_pos normalizerStarMargin_pos hd))

private theorem normalizerTolerance_half : normalizerTolerance ≤ 1 / 2 := min_le_left _ _
private theorem normalizerTolerance_one : normalizerTolerance ≤ 1 := normalizerTolerance_half.trans (by norm_num)
private theorem normalizerTolerance_joint : normalizerTolerance ≤ ((timeTransitionConstant : ℝ) + 1)⁻¹ :=
  (min_le_right _ _).trans (min_le_left _ _)
private theorem normalizerTolerance_star :
    normalizerTolerance ≤ normalizerStarMargin / (8 * (normalizerStarBound + 1) ^ 2) :=
  (min_le_right _ _).trans (min_le_right _ _)

/-- Actual compact Taylor error와 whole-loop strictmargin에서 허용량을 선택한 native N 운동. -/
def normalizerMotion : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane :=
  smallNormalizerMotion 1 normalizerTolerance (by norm_num) normalizerTolerance_pos normalizerTolerance_joint

def normalizer : Plane ≃ₘ⟮𝓘(ℝ, Plane), 𝓘(ℝ, Plane)⟯ Plane := normalizerMotion.final

private theorem normalizer_apply (p : Plane) : normalizer p =
    smallNormalizerMap 1 normalizerTolerance (by norm_num) normalizerTolerance_pos p := by
  rw [normalizer, TauCeti.Diffeotopy.final_apply]
  exact smallNormalizerMotion_final 1 normalizerTolerance (by norm_num)
    normalizerTolerance_pos normalizerTolerance_joint p

private theorem normalizer_inverse_eq (p : Plane) : normalizer.symm p =
    (smallNormalizerHomeomorph 1 normalizerTolerance (by norm_num)
      normalizerTolerance_pos normalizerTolerance_one).symm p := by
  let H := smallNormalizerHomeomorph 1 normalizerTolerance (by norm_num)
    normalizerTolerance_pos normalizerTolerance_one
  apply H.injective
  rw [H.apply_symm_apply]
  change smallNormalizerMap 1 normalizerTolerance (by norm_num) normalizerTolerance_pos (normalizer.symm p) = p
  rw [← normalizer_apply]
  exact normalizer.apply_symm_apply p

private theorem normalizer_clock_det_neg (r : ℝ) (hr : r ∈ Icc (5 / 8 : ℝ) (51 / 8)) :
    det2 (normalizer.symm (afterRIII.curve (clockPoint r)))
      (deriv (fun s : ℝ => normalizer.symm (afterRIII.curve (clockPoint s))) r) < 0 := by
  simp_rw [normalizer_inverse_eq]
  exact smallNormalizerInverse_loop_det_neg 1 normalizerTolerance (by norm_num)
    normalizerTolerance_pos normalizerTolerance_one normalizerTolerance_star r hr

private theorem normalizer_center : normalizer crossingCenter = crossingCenter := by
  rw [normalizer_apply]
  exact smallNormalizerMap_center _ _ _ _

private theorem normalizer_germ : normalizer =ᶠ[𝓝 crossingCenter] (fun p : Plane => localNormalizer p) := by
  filter_upwards [smallNormalizerMap_germ 1 normalizerTolerance (by norm_num) normalizerTolerance_pos] with p hp
  rw [normalizer_apply]
  exact hp

private theorem normalizer_radius_origin_guard : (1 : ℝ) ≤ dist (0 : Plane) crossingCenter := by
  rw [dist_eq_norm, zero_sub, norm_neg]
  have hb : (11 / 4 : ℝ) ≤ ‖crossingCenter‖ := calc
    11 / 4 = ‖crossingCenter 0‖ := by norm_num [crossingCenter]
    _ ≤ ‖crossingCenter‖ := norm_le_pi_norm crossingCenter 0
  exact (by norm_num : (1 : ℝ) ≤ 11 / 4).trans hb

private theorem normalizer_origin : normalizer (0 : Plane) = 0 := by
  rw [normalizer_apply]
  exact smallNormalizerMap_origin _ _ _ _ normalizer_radius_origin_guard

private theorem normalizerMotion_origin (t : unitInterval) : normalizerMotion (t, (0 : Plane)) = 0 :=
  smallNormalizerMotion_origin _ _ _ _ normalizerTolerance_joint normalizer_radius_origin_guard t

private theorem normalizerMotion_uniform_compact :
    ∃ K : Set Plane, IsCompact K ∧ ∀ t : unitInterval, ∀ p : Plane,
      p ∉ K → normalizerMotion (t, p) = p :=
  smallNormalizerMotion_uniform_compact _ _ _ _ normalizerTolerance_joint

private theorem affineModel_minus_anchor : affinePlane (riTemplate afterTime 0 (-1 / 2)) = crossingCenter := by
  have hc := cutoff_one (s := (1 / 2 : ℝ)) (by norm_num)
  change affineMap (riTemplate afterTime 0 (-1 / 2)) = crossingCenter
  ext i
  fin_cases i <;> norm_num [affineMap, riTemplate, afterTime, crossingCenter, hc]

private theorem affineModel_plus_anchor : affinePlane (riTemplate afterTime 0 (1 / 2)) = crossingCenter := by
  have hc := cutoff_one (s := (1 / 2 : ℝ)) (by norm_num)
  change affineMap (riTemplate afterTime 0 (1 / 2)) = crossingCenter
  ext i
  fin_cases i <;> norm_num [affineMap, riTemplate, afterTime, crossingCenter, hc]

private theorem normalizer_sum_germ :
    ∀ᶠ p : Plane in 𝓝 (0 : Plane), normalizer (crossingModelSum p) = crossingTargetSum p := by
  have ht : Tendsto crossingModelSum (𝓝 (0 : Plane)) (𝓝 crossingCenter) := by
    simpa only [crossingModelSum_zero] using crossingModelSum_smooth.continuous.tendsto (0 : Plane)
  filter_upwards [normalizer_germ.comp_tendsto ht, localNormalizer_sum_germ] with p hp hs
  exact hp.trans hs

private theorem normalizer_minus_germ :
    ∀ᶠ u : ℝ in 𝓝 (0 : ℝ), normalizer (affinePlane (riTemplate afterTime 0 (-1 / 2 + u))) =
      afterRIII.curve (clockPoint (51 / 8 - 11 * u)) := by
  have hc : Continuous (fun u : ℝ => (![u, 0] : Plane)) := by fun_prop
  have hz : (![(0 : ℝ), 0] : Plane) = 0 := by ext i; fin_cases i <;> rfl
  have ht : Tendsto (fun u : ℝ => (![u, 0] : Plane)) (𝓝 (0 : ℝ)) (𝓝 (0 : Plane)) := by
    simpa only [hz] using hc.tendsto (0 : ℝ)
  filter_upwards [ht.eventually normalizer_sum_germ] with u hu
  have hplus : affinePlane (riTemplate afterTime 0 ((2 : ℝ)⁻¹)) = crossingCenter := by
    simpa only [one_div] using affineModel_plus_anchor
  simpa [crossingModelSum, crossingTargetSum, hplus, actual_B1_value] using hu

private theorem normalizer_plus_germ :
    ∀ᶠ u : ℝ in 𝓝 (0 : ℝ), normalizer (affinePlane (riTemplate afterTime 0 (1 / 2 + u))) =
      afterRIII.curve (clockPoint (5 / 8 - 11 * u)) := by
  have hc : Continuous (fun u : ℝ => (![0, u] : Plane)) := by fun_prop
  have hz : (![(0 : ℝ), 0] : Plane) = 0 := by ext i; fin_cases i <;> rfl
  have ht : Tendsto (fun u : ℝ => (![0, u] : Plane)) (𝓝 (0 : ℝ)) (𝓝 (0 : Plane)) := by
    simpa only [hz] using hc.tendsto (0 : ℝ)
  filter_upwards [ht.eventually normalizer_sum_germ] with u hu
  simpa [crossingModelSum, crossingTargetSum, affineModel_minus_anchor, actual_B2_value] using hu

/-- ε와 무관하게 실제 양쪽 B 가지의 공통 source-axis 반경을 얻는다. -/
private theorem exists_normalizer_axis_radius :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, |u| < δ →
      normalizer (affinePlane (riTemplate afterTime 0 (-1 / 2 + u))) =
        afterRIII.curve (clockPoint (51 / 8 - 11 * u)) ∧
      normalizer (affinePlane (riTemplate afterTime 0 (1 / 2 + u))) =
        afterRIII.curve (clockPoint (5 / 8 - 11 * u)) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (normalizer_minus_germ.and normalizer_plus_germ)
  refine ⟨δ, hδ, fun u hu => ?_⟩
  exact hball (by simpa only [Real.dist_eq, sub_zero] using hu)

private def normalizerAxisRadius : ℝ := exists_normalizer_axis_radius.choose
private theorem normalizerAxisRadius_pos : 0 < normalizerAxisRadius :=
  exists_normalizer_axis_radius.choose_spec.1
private theorem normalizerAxisRadius_spec (u : ℝ) (hu : |u| < normalizerAxisRadius) :
    normalizer (affinePlane (riTemplate afterTime 0 (-1 / 2 + u))) =
      afterRIII.curve (clockPoint (51 / 8 - 11 * u)) ∧
    normalizer (affinePlane (riTemplate afterTime 0 (1 / 2 + u))) =
      afterRIII.curve (clockPoint (5 / 8 - 11 * u)) :=
  exists_normalizer_axis_radius.choose_spec.2 u hu

/-- 실제 operator error ≤1/4이면 canonical 두 열의 determinant가 양수다. -/
private theorem near_identity_jacobian_pos (D : Plane →L[ℝ] Plane) (hD : ‖D‖ ≤ 1 / 4) :
    0 < det2 ((ContinuousLinearMap.id ℝ Plane + D) ![(1 : ℝ), 0])
      ((ContinuousLinearMap.id ℝ Plane + D) ![0, (1 : ℝ)]) := by
  let e0 : Plane := ![1, 0]
  let e1 : Plane := ![0, 1]
  have he0 : ‖e0‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    fin_cases i <;> norm_num [e0]
  have he1 : ‖e1‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    fin_cases i <;> norm_num [e1]
  have hcol : ∀ e : Plane, ‖e‖ ≤ 1 → ∀ i : Fin 2, |D e i| ≤ 1 / 4 := by
    intro e he i
    calc
      |D e i| ≤ ‖D e‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (D e) i
      _ ≤ ‖D‖ * ‖e‖ := D.le_opNorm e
      _ ≤ (1 / 4 : ℝ) * 1 := mul_le_mul hD he (norm_nonneg e) (by norm_num)
      _ = 1 / 4 := by ring
  have ha := abs_le.mp (hcol e0 he0 0)
  have hb := abs_le.mp (hcol e1 he1 1)
  have hA : (3 / 4 : ℝ) ≤ 1 + D e0 0 := by linarith [ha.1]
  have hB : (3 / 4 : ℝ) ≤ 1 + D e1 1 := by linarith [hb.1]
  have hdiag : (9 / 16 : ℝ) ≤ (1 + D e0 0) * (1 + D e1 1) := calc
    9 / 16 = (3 / 4 : ℝ) * (3 / 4) := by norm_num
    _ ≤ (1 + D e0 0) * (1 + D e1 1) := mul_le_mul hA hB (by norm_num) (by linarith)
  have hoff : |D e0 1 * D e1 0| ≤ 1 / 16 := calc
    _ = |D e0 1| * |D e1 0| := abs_mul _ _
    _ ≤ (1 / 4 : ℝ) * (1 / 4) :=
      mul_le_mul (hcol e0 he0 1) (hcol e1 he1 0) (abs_nonneg _) (by norm_num)
    _ = 1 / 16 := by norm_num
  change 0 < (1 + D e0 0) * (1 + D e1 1) - (0 + D e0 1) * (0 + D e1 0)
  simp only [zero_add]
  have hoff' := (le_abs_self (D e0 1 * D e1 0)).trans hoff
  linarith

private theorem normalizerMotion_hasFDerivAt (t : unitInterval) (p : Plane) :
    HasFDerivAt (fun q : Plane => normalizerMotion (t, q))
      (ContinuousLinearMap.id ℝ Plane + Real.smoothTransition (t : ℝ) •
        fderiv ℝ (normalizerSupportedError
          (smallNormalizerRadius 1 normalizerTolerance (by norm_num) normalizerTolerance_pos)) p) p := by
  have hd := (hasFDerivAt_id p).add
    (((normalizerSupportedError_smooth
      (smallNormalizerRadius 1 normalizerTolerance (by norm_num) normalizerTolerance_pos)).differentiable
      (by simp) p).hasFDerivAt.const_smul
      (Real.smoothTransition (t : ℝ)))
  convert hd using 1
  funext q
  exact smallNormalizerMotion_apply _ _ _ _ normalizerTolerance_joint t q

private theorem normalizerMotion_jacobian_pos (t : unitInterval) (p : Plane) :
    0 < det2 (fderiv ℝ (fun q : Plane => normalizerMotion (t, q)) p ![(1 : ℝ), 0])
      (fderiv ℝ (fun q : Plane => normalizerMotion (t, q)) p ![0, (1 : ℝ)]) := by
  let D := fderiv ℝ (normalizerSupportedError
    (smallNormalizerRadius 1 normalizerTolerance (by norm_num) normalizerTolerance_pos)) p
  have hD : ‖D‖ ≤ normalizerTolerance / 2 :=
    (smallNormalizerError_bounds 1 normalizerTolerance (by norm_num) normalizerTolerance_pos p).2
  have ht : ‖Real.smoothTransition (t : ℝ)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hs : ‖Real.smoothTransition (t : ℝ) • D‖ ≤ 1 / 4 := calc
    _ = ‖Real.smoothTransition (t : ℝ)‖ * ‖D‖ := norm_smul _ _
    _ ≤ 1 * (normalizerTolerance / 2) := mul_le_mul ht hD (norm_nonneg D) (by norm_num)
    _ = normalizerTolerance / 2 := one_mul _
    _ ≤ 1 / 4 := by linarith [normalizerTolerance_half]
  rw [(normalizerMotion_hasFDerivAt t p).fderiv]
  exact near_identity_jacobian_pos (Real.smoothTransition (t : ℝ) • D) hs

private theorem normalizer_jacobian_pos (p : Plane) :
    0 < det2 (fderiv ℝ (fun q : Plane => normalizer q) p ![(1 : ℝ), 0])
      (fderiv ℝ (fun q : Plane => normalizer q) p ![0, (1 : ℝ)]) := by
  have hf : (fun q : Plane => normalizer q) = (fun q : Plane => normalizerMotion (1, q)) := by
    funext q
    exact TauCeti.Diffeotopy.final_apply normalizerMotion q
  rw [hf]
  exact normalizerMotion_jacobian_pos 1 p

private def modelDirection (s : ℝ) : Circle :=
  planeDirection (affinePlane (riTemplate afterTime 0 s))

private theorem affineAfter_smooth :
    ContDiff ℝ ∞ (fun s : ℝ => affinePlane (riTemplate afterTime 0 s)) := by
  change ContDiff ℝ ∞ (fun s : ℝ => affineMap (riTemplate afterTime 0 s))
  exact affineMap_smooth.comp ((riTemplate_smooth 0).comp (contDiff_const.prodMk contDiff_id))

private theorem modelDirection_continuous : Continuous modelDirection := by
  apply continuous_iff_continuousAt.mpr
  intro s
  exact (planeDirection_continuousAt _ (affine_origin_not_after_graph s)).comp (f := fun s : ℝ => affinePlane (riTemplate afterTime 0 s))
    affineAfter_smooth.continuous.continuousAt

private theorem affineAfter_core_value (s : ℝ) (hs : |s| ≤ 1) :
    affinePlane (riTemplate afterTime 0 s) =
      (![11 / 4 - 22 * s ^ 2, -176 * Real.pi * (s ^ 3 - s / 4)] : Plane) := by
  change affineMap (riTemplate afterTime 0 s) = _
  have hc := cutoff_one hs
  ext i
  fin_cases i <;> simp [affineMap, riTemplate, afterTime, hc] <;> ring

private theorem modelDirection_negative_fibres (s : ℝ)
    (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2))
    (hdir : modelDirection s = Circle.exp Real.pi) :
    s = -1 / 2 ∨ s = 1 / 2 := by
  let p := affinePlane (riTemplate afterTime 0 s)
  have hp : p ≠ 0 := affine_origin_not_after_graph s
  have hL : (planeLength p : ℂ) ≠ 0 := by
    exact_mod_cast (planeLength_pos p hp).ne'
  have he : planeComplex p / (planeLength p : ℂ) = -1 := by
    rw [← planeDirection_normalized p hp]
    change (modelDirection s : ℂ) = -1
    rw [hdir, Circle.coe_exp, Complex.exp_pi_mul_I]
  have hm : planeComplex p = -(planeLength p : ℂ) := by
    simpa using (div_eq_iff hL).mp he
  have hi : p 1 = 0 := by
    simpa [planeComplex] using congrArg Complex.im hm
  have hr : p 0 < 0 := by
    have h := congrArg Complex.re hm
    have hpos := planeLength_pos p hp
    simp only [planeComplex, Complex.neg_re, Complex.ofReal_re] at h
    linarith
  have habs : |s| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2]
  have hv := affineAfter_core_value s habs
  change (affinePlane (riTemplate afterTime 0 s)) 1 = 0 at hi
  rw [hv] at hi
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hi
  have hpoly : s ^ 3 - s / 4 = 0 :=
    (mul_eq_zero.mp hi).resolve_left (by nlinarith [Real.pi_pos])
  have hfactor : s * (s + 1 / 2) * (s - 1 / 2) = 0 := by
    nlinarith [hpoly]
  rcases mul_eq_zero.mp hfactor with hleft | hright
  · rcases mul_eq_zero.mp hleft with hz | hminus
    · change (affinePlane (riTemplate afterTime 0 s)) 0 < 0 at hr
      rw [hv, hz] at hr
      norm_num at hr
    · left
      linarith
  · right
    linarith

private theorem modelDirection_minus_anchor :
    modelDirection (-1 / 2) = Circle.exp Real.pi := by
  have hp : crossingCenter = polarPoint (11 / 4) Real.pi := by
    ext i
    fin_cases i
    · simp [crossingCenter, polarPoint]
      ring
    · simp [crossingCenter, polarPoint]
  rw [modelDirection, affineModel_minus_anchor, hp]
  exact planeDirection_polarPoint _ _ (by norm_num)

private theorem modelDirection_plus_anchor :
    modelDirection (1 / 2) = Circle.exp Real.pi := by
  rw [modelDirection, affineModel_plus_anchor, ← affineModel_minus_anchor]
  exact modelDirection_minus_anchor

private def normalizerSectorRadius : ℝ :=
  min (1 / 4) (min normalizerAxisRadius (sourceBumpGap / 2))

private theorem normalizerSectorRadius_pos : 0 < normalizerSectorRadius := by
  exact lt_min (by norm_num) (lt_min normalizerAxisRadius_pos (div_pos sourceBumpGap_pos (by norm_num)))

private theorem normalizerSectorRadius_le_quarter : normalizerSectorRadius ≤ 1 / 4 :=
  min_le_left _ _

private theorem normalizerSectorRadius_le_axis : normalizerSectorRadius ≤ normalizerAxisRadius :=
  (min_le_right _ _).trans (min_le_left _ _)

private theorem normalizerSectorRadius_le_gap : normalizerSectorRadius ≤ sourceBumpGap / 2 :=
  (min_le_right _ _).trans (min_le_right _ _)

private def fixedBsector : Set Circle :=
  (modelDirection '' Icc (-1 / 2 + normalizerSectorRadius) (1 / 2 - normalizerSectorRadius))ᶜ

private theorem fixedBsector_open : IsOpen fixedBsector :=
  ((isCompact_Icc.image modelDirection_continuous).isClosed).isOpen_compl

private theorem negativeAxis_mem_fixedBsector : Circle.exp Real.pi ∈ fixedBsector := by
  rintro ⟨s, hs, hdir⟩
  have hfull : s ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
    constructor <;> linarith [hs.1, hs.2, normalizerSectorRadius_pos]
  rcases modelDirection_negative_fibres s hfull hdir with h | h
  · linarith [hs.1, normalizerSectorRadius_pos]
  · linarith [hs.2, normalizerSectorRadius_pos]

private theorem exists_model_tail_sector_radius :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, |u| < δ →
      modelDirection (-1 / 2 + u) ∈ fixedBsector ∧
      modelDirection (1 / 2 + u) ∈ fixedBsector := by
  have hn := fixedBsector_open.mem_nhds negativeAxis_mem_fixedBsector
  have hm : ∀ᶠ u : ℝ in 𝓝 0, modelDirection (-1 / 2 + u) ∈ fixedBsector := by
    have hc : ContinuousAt (fun u : ℝ => modelDirection (-1 / 2 + u)) 0 :=
      modelDirection_continuous.continuousAt.comp (continuous_const.add continuous_id).continuousAt
    have hnM : fixedBsector ∈ 𝓝 ((fun u : ℝ => modelDirection (-1 / 2 + u)) 0) := by
      simpa only [add_zero, modelDirection_minus_anchor] using hn
    exact hc.eventually hnM
  have hp : ∀ᶠ u : ℝ in 𝓝 0, modelDirection (1 / 2 + u) ∈ fixedBsector := by
    have hc : ContinuousAt (fun u : ℝ => modelDirection (1 / 2 + u)) 0 :=
      modelDirection_continuous.continuousAt.comp (continuous_const.add continuous_id).continuousAt
    have hnP : fixedBsector ∈ 𝓝 ((fun u : ℝ => modelDirection (1 / 2 + u)) 0) := by
      simpa only [add_zero, modelDirection_plus_anchor] using hn
    exact hc.eventually hnP
  rcases Metric.eventually_nhds_iff.mp (hm.and hp) with ⟨δ, hδ, hball⟩
  exact ⟨δ, hδ, fun u hu => hball (by simpa [Real.dist_eq] using hu)⟩

private def modelTailSectorRadius : ℝ := exists_model_tail_sector_radius.choose

private theorem modelTailSectorRadius_pos : 0 < modelTailSectorRadius :=
  exists_model_tail_sector_radius.choose_spec.1

private theorem model_tail_sector (u : ℝ) (hu : |u| < modelTailSectorRadius) :
    modelDirection (-1 / 2 + u) ∈ fixedBsector ∧
    modelDirection (1 / 2 + u) ∈ fixedBsector :=
  exists_model_tail_sector_radius.choose_spec.2 u hu

private theorem exists_final_clock_epsilon :
    ∃ q : ℚ, 0 < q ∧ (q : ℝ) < 1 / 12160 ∧
      (19 / 22 : ℝ) * q < normalizerSectorRadius / 2 ∧
      (19 / 22 : ℝ) * q < modelTailSectorRadius / 2 := by
  have hm : 0 < min (1 / 12160 : ℝ)
      (min (normalizerSectorRadius / 2) (modelTailSectorRadius / 2)) := by
    exact lt_min (by norm_num) (lt_min (div_pos normalizerSectorRadius_pos (by norm_num))
      (div_pos modelTailSectorRadius_pos (by norm_num)))
  rcases exists_pos_rat_lt hm with ⟨q, hq, hsmall⟩
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hcap := hsmall.trans_le (min_le_left _ _)
  have hrest := hsmall.trans_le (min_le_right _ _)
  have haxis := hrest.trans_le (min_le_left _ _)
  have htail := hrest.trans_le (min_le_right _ _)
  exact ⟨q, hq, hcap, by nlinarith, by nlinarith⟩

private def clockEpsilonRat : ℚ := exists_final_clock_epsilon.choose

private def clockEpsilon : ℝ := clockEpsilonRat

private theorem clockEpsilon_pos : 0 < clockEpsilon := by
  change 0 < (exists_final_clock_epsilon.choose : ℝ)
  exact_mod_cast exists_final_clock_epsilon.choose_spec.1

private theorem clockEpsilon_le : clockEpsilon ≤ 1 / 12160 :=
  exists_final_clock_epsilon.choose_spec.2.1.le

private theorem clockEpsilon_axis_small : (19 / 22 : ℝ) * clockEpsilon < normalizerSectorRadius / 2 :=
  exists_final_clock_epsilon.choose_spec.2.2.1

private theorem clockEpsilon_tail_small : (19 / 22 : ℝ) * clockEpsilon < modelTailSectorRadius / 2 :=
  exists_final_clock_epsilon.choose_spec.2.2.2

private def curlArc : SourceArc := curlArcAt clockEpsilon clockEpsilon_pos clockEpsilon_le

private def kappaCentralBump (s : ℝ) : ℝ := (5 / 4) * sourceBump ((5 / 4) * s)

private theorem kappaCentralBump_smooth : ContDiff ℝ ∞ kappaCentralBump :=
  contDiff_const.mul (sourceBump_smooth.comp (contDiff_const.mul contDiff_id))

private theorem kappaCentralBump_nonneg (s : ℝ) : 0 ≤ kappaCentralBump s :=
  mul_nonneg (by norm_num) (sourceBump_nonneg _)

private theorem kappaCentralBump_neg (s : ℝ) : kappaCentralBump (-s) = kappaCentralBump s := by
  simp only [kappaCentralBump, mul_neg, sourceBump_neg]

private theorem kappaCentralBump_zero (s : ℝ) (hs : 2 / 5 ≤ |s|) :
    kappaCentralBump s = 0 := by
  have hb : (1 / 2 : ℝ) ≤ |(5 / 4) * s| := by
    rw [abs_mul]
    norm_num
    linarith
  simp only [kappaCentralBump, sourceBump_zero _ hb, mul_zero]

private theorem kappaCentralBump_right_integral (s : ℝ) (hs : 2 / 5 ≤ s) :
    (∫ u in (0 : ℝ)..s, kappaCentralBump u) = 1 / 2 := by
  simp only [kappaCentralBump, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_mul_left sourceBump (by norm_num : (5 / 4 : ℝ) ≠ 0)]
  have hb := sourceBump_right_integral ((5 / 4) * s) (by linarith)
  simp only [mul_zero, smul_eq_mul]
  rw [hb]
  norm_num

private def kappaTailCutoff (s : ℝ) : ℝ :=
  Real.smoothTransition (s - 10) + Real.smoothTransition (-s - 10)

private theorem kappaTailCutoff_smooth : ContDiff ℝ ∞ kappaTailCutoff :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).add
    (Real.smoothTransition.contDiff.comp (contDiff_id.neg.sub contDiff_const))

private theorem kappaTailCutoff_neg (s : ℝ) : kappaTailCutoff (-s) = kappaTailCutoff s := by
  simp [kappaTailCutoff, add_comm]

private theorem kappaTailCutoff_nonneg (s : ℝ) : 0 ≤ kappaTailCutoff s :=
  add_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private theorem kappaTailCutoff_le_one (s : ℝ) : kappaTailCutoff s ≤ 1 := by
  by_cases hs : 0 ≤ s
  · have hz := Real.smoothTransition.zero_of_nonpos (show -s - 10 ≤ 0 by linarith)
    simpa only [kappaTailCutoff, hz, add_zero] using Real.smoothTransition.le_one (s - 10)
  · have hz := Real.smoothTransition.zero_of_nonpos (show s - 10 ≤ 0 by linarith)
    simpa only [kappaTailCutoff, hz, zero_add] using Real.smoothTransition.le_one (-s - 10)

private theorem kappaTailCutoff_zero (s : ℝ) (hs : |s| ≤ 10) : kappaTailCutoff s = 0 := by
  have hb := abs_le.mp hs
  simp only [kappaTailCutoff,
    Real.smoothTransition.zero_of_nonpos (show s - 10 ≤ 0 by linarith [hb.2]),
    Real.smoothTransition.zero_of_nonpos (show -s - 10 ≤ 0 by linarith [hb.1]), add_zero]

private theorem kappaTailCutoff_one (s : ℝ) (hs : 11 ≤ |s|) : kappaTailCutoff s = 1 := by
  by_cases hp : 0 ≤ s
  · rw [abs_of_nonneg hp] at hs
    simp only [kappaTailCutoff,
      Real.smoothTransition.one_of_one_le (show 1 ≤ s - 10 by linarith),
      Real.smoothTransition.zero_of_nonpos (show -s - 10 ≤ 0 by linarith), add_zero]
  · rw [abs_of_neg (lt_of_not_ge hp)] at hs
    simp only [kappaTailCutoff,
      Real.smoothTransition.zero_of_nonpos (show s - 10 ≤ 0 by linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ -s - 10 by linarith), zero_add]

private def kappaCoreDensity (s : ℝ) : ℝ :=
  (11 : ℝ)⁻¹ * clockDensity clockEpsilon s + (21 / 44) * kappaCentralBump s

private theorem kappaCoreDensity_smooth : ContDiff ℝ ∞ kappaCoreDensity :=
  (contDiff_const.mul (clockDensity_smooth clockEpsilon)).add
    (contDiff_const.mul kappaCentralBump_smooth)

private theorem kappaCoreDensity_pos (s : ℝ) : 0 < kappaCoreDensity s :=
  add_pos_of_pos_of_nonneg
    (mul_pos (by norm_num) (clockDensity_pos clockEpsilon clockEpsilon_pos clockEpsilon_le s))
    (mul_nonneg (by norm_num) (kappaCentralBump_nonneg s))

private theorem kappaCoreDensity_neg (s : ℝ) : kappaCoreDensity (-s) = kappaCoreDensity s := by
  simp only [kappaCoreDensity, clockDensity, sourceBump_neg, kappaCentralBump_neg]

private theorem kappaCoreDensity_tail (s : ℝ) (hs : 1 / 2 ≤ |s|) :
    kappaCoreDensity s = clockEpsilon / 11 := by
  have hc : (2 / 5 : ℝ) ≤ |s| := by linarith
  simp [kappaCoreDensity, clockDensity, sourceBump_zero s hs, kappaCentralBump_zero s hc,
    div_eq_mul_inv, mul_comm]

private theorem kappaCoreDensity_right_integral (s : ℝ) (hs : 1 / 2 ≤ s) :
    (∫ u in (0 : ℝ)..s, kappaCoreDensity u) = 1 / 2 + clockEpsilon / 11 * (s - 1 / 2) := by
  have hb := sourceBump_right_integral s hs
  have hc := kappaCentralBump_right_integral s (by linarith)
  have hclock : (∫ u in (0 : ℝ)..s, clockDensity clockEpsilon u) =
      s * clockEpsilon + (23 / 4 - clockEpsilon) / 2 := by
    simp only [clockDensity]
    rw [intervalIntegral.integral_add (f := fun _ : ℝ => clockEpsilon)
      (g := fun u : ℝ => (23 / 4 - clockEpsilon) * sourceBump u)
      (continuous_const.intervalIntegrable _ _)
      ((continuous_const.mul sourceBump_smooth.continuous).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hb]
    simp only [sub_zero, smul_eq_mul]
    ring
  simp only [kappaCoreDensity]
  rw [intervalIntegral.integral_add (f := fun u : ℝ => (11 : ℝ)⁻¹ * clockDensity clockEpsilon u)
    (g := fun u : ℝ => (21 / 44) * kappaCentralBump u)
    ((continuous_const.mul (clockDensity_smooth clockEpsilon).continuous).intervalIntegrable _ _)
    ((continuous_const.mul kappaCentralBump_smooth.continuous).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hclock, hc]
  ring

private def kappaBaseDensity (s : ℝ) : ℝ :=
  (1 - kappaTailCutoff s) * kappaCoreDensity s + kappaTailCutoff s

private theorem kappaBaseDensity_smooth : ContDiff ℝ ∞ kappaBaseDensity :=
  ((contDiff_const.sub kappaTailCutoff_smooth).mul kappaCoreDensity_smooth).add kappaTailCutoff_smooth

private theorem kappaBaseDensity_neg (s : ℝ) : kappaBaseDensity (-s) = kappaBaseDensity s := by
  simp only [kappaBaseDensity, kappaTailCutoff_neg, kappaCoreDensity_neg]

private theorem kappaBaseDensity_pos (s : ℝ) : 0 < kappaBaseDensity s := by
  have hθ := kappaTailCutoff_le_one s
  have hθ0 := kappaTailCutoff_nonneg s
  by_cases heq : kappaTailCutoff s = 1
  · simp [kappaBaseDensity, heq]
  · have hlt : kappaTailCutoff s < 1 := lt_of_le_of_ne hθ heq
    exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr hlt) (kappaCoreDensity_pos s)) hθ0

private theorem kappaBaseDensity_core (s : ℝ) (hs : |s| ≤ 10) :
    kappaBaseDensity s = kappaCoreDensity s := by
  simp [kappaBaseDensity, kappaTailCutoff_zero s hs]

private theorem kappaBaseDensity_tail (s : ℝ) (hs : 11 ≤ |s|) : kappaBaseDensity s = 1 := by
  simp [kappaBaseDensity, kappaTailCutoff_one s hs]

private theorem kappaBaseDensity_outer_le_one (s : ℝ) (hs : 10 ≤ |s|) :
    kappaBaseDensity s ≤ 1 := by
  have hc := kappaCoreDensity_tail s (show (1 / 2 : ℝ) ≤ |s| by linarith)
  have he : clockEpsilon / 11 ≤ 1 := by linarith [clockEpsilon_le]
  have hθ := kappaTailCutoff_le_one s
  have hmul := mul_le_mul_of_nonneg_left he (show 0 ≤ 1 - kappaTailCutoff s by linarith)
  rw [kappaBaseDensity, hc]
  nlinarith

private theorem kappaBaseDensity_integral_ten :
    (∫ u in (0 : ℝ)..10, kappaBaseDensity u) = 1 / 2 + (19 / 22) * clockEpsilon := by
  have heq : (∫ u in (0 : ℝ)..10, kappaBaseDensity u) = ∫ u in (0 : ℝ)..10, kappaCoreDensity u := by
    apply intervalIntegral.integral_congr
    intro u hu
    have hb : u ∈ Icc (0 : ℝ) 10 := by simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 10)] using hu
    exact kappaBaseDensity_core u (by rw [abs_of_nonneg hb.1]; exact hb.2)
  rw [heq, kappaCoreDensity_right_integral 10 (by norm_num)]
  ring

private theorem kappaBaseDensity_integral_lt_three :
    (∫ u in (0 : ℝ)..12, kappaBaseDensity u) < 3 := by
  have hi : (∫ u in (10 : ℝ)..12, kappaBaseDensity u) ≤ 2 := by
    have hmono := intervalIntegral.integral_mono_on (a := (10 : ℝ)) (b := 12)
      (μ := MeasureTheory.volume) (g := fun _ : ℝ => (1 : ℝ))
      (by norm_num) (kappaBaseDensity_smooth.continuous.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)
      (fun u hu => kappaBaseDensity_outer_le_one u (by rw [abs_of_nonneg (by linarith [hu.1])]; exact hu.1))
    norm_num at hmono
    exact hmono
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (kappaBaseDensity_smooth.continuous.intervalIntegrable (0 : ℝ) 10)
    (kappaBaseDensity_smooth.continuous.intervalIntegrable (10 : ℝ) 12)
  rw [kappaBaseDensity_integral_ten] at hadd
  linarith [clockEpsilon_le]

private def kappaMassDeficit : ℝ := 12 - ∫ u in (0 : ℝ)..12, kappaBaseDensity u

private theorem kappaMassDeficit_pos : 0 < kappaMassDeficit := by
  unfold kappaMassDeficit
  linarith [kappaBaseDensity_integral_lt_three]

private def kappaFarBump (s : ℝ) : ℝ := sourceBump (s - 23 / 2) + sourceBump (s + 23 / 2)

private theorem kappaFarBump_smooth : ContDiff ℝ ∞ kappaFarBump :=
  (sourceBump_smooth.comp (contDiff_id.sub contDiff_const)).add
    (sourceBump_smooth.comp (contDiff_id.add contDiff_const))

private theorem kappaFarBump_nonneg (s : ℝ) : 0 ≤ kappaFarBump s :=
  add_nonneg (sourceBump_nonneg _) (sourceBump_nonneg _)

private theorem kappaFarBump_neg (s : ℝ) : kappaFarBump (-s) = kappaFarBump s := by
  have hl : -s - 23 / 2 = -(s + 23 / 2) := by ring
  have hr : -s + 23 / 2 = -(s - 23 / 2) := by ring
  simp only [kappaFarBump, hl, hr, sourceBump_neg]
  ring

private theorem kappaFarBump_core_zero (s : ℝ) (hs : |s| ≤ 11) : kappaFarBump s = 0 := by
  have hminus := abs_sub_abs_le_abs_sub (23 / 2 : ℝ) s
  have hplus := abs_sub_abs_le_abs_sub (-23 / 2 : ℝ) s
  rw [abs_sub_comm] at hminus hplus
  norm_num at hminus hplus
  have hm : (1 / 2 : ℝ) ≤ |s - 23 / 2| := by linarith
  have hp : (1 / 2 : ℝ) ≤ |s + 23 / 2| := by linarith
  simp only [kappaFarBump, sourceBump_zero _ hm, sourceBump_zero _ hp, add_zero]

private theorem kappaFarBump_tail_zero (s : ℝ) (hs : 12 ≤ |s|) : kappaFarBump s = 0 := by
  have hminus := abs_sub_abs_le_abs_sub s (23 / 2 : ℝ)
  have hplus := abs_sub_abs_le_abs_sub s (-23 / 2 : ℝ)
  norm_num at hminus hplus
  have hm : (1 / 2 : ℝ) ≤ |s - 23 / 2| := by linarith
  have hp : (1 / 2 : ℝ) ≤ |s + 23 / 2| := by linarith
  simp only [kappaFarBump, sourceBump_zero _ hm, sourceBump_zero _ hp, add_zero]

private theorem kappaFarBump_integral : (∫ u in (0 : ℝ)..12, kappaFarBump u) = 1 := by
  have hm : (∫ u in (0 : ℝ)..12, sourceBump (u - 23 / 2)) = 1 := by
    rw [intervalIntegral.integral_comp_sub_right]
    norm_num only [zero_sub, show (12 : ℝ) - 23 / 2 = 1 / 2 by norm_num]
    have hsub := intervalIntegral.integral_interval_sub_left (a := (0 : ℝ)) (b := 1 / 2)
      (c := -23 / 2) (μ := MeasureTheory.volume)
      (sourceBump_smooth.continuous.intervalIntegrable _ _)
      (sourceBump_smooth.continuous.intervalIntegrable _ _)
    rw [sourceBump_half_integral, sourceBump_left_integral (-23 / 2) (by norm_num)] at hsub
    linarith
  have hp : (∫ u in (0 : ℝ)..12, sourceBump (u + 23 / 2)) = 0 := by
    rw [intervalIntegral.integral_comp_add_right]
    norm_num only [zero_add, show (12 : ℝ) + 23 / 2 = 47 / 2 by norm_num]
    have hsub := intervalIntegral.integral_interval_sub_left (a := (0 : ℝ)) (b := 47 / 2)
      (c := 23 / 2) (μ := MeasureTheory.volume)
      (sourceBump_smooth.continuous.intervalIntegrable _ _)
      (sourceBump_smooth.continuous.intervalIntegrable _ _)
    rw [sourceBump_right_integral (47 / 2) (by norm_num),
      sourceBump_right_integral (23 / 2) (by norm_num)] at hsub
    linarith
  simp only [kappaFarBump]
  rw [intervalIntegral.integral_add (f := fun u : ℝ => sourceBump (u - 23 / 2))
    (g := fun u : ℝ => sourceBump (u + 23 / 2))
    ((sourceBump_smooth.continuous.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _)
    ((sourceBump_smooth.continuous.comp (continuous_id.add continuous_const)).intervalIntegrable _ _), hm, hp]
  norm_num

private def kappaDensity (s : ℝ) : ℝ := kappaBaseDensity s + kappaMassDeficit * kappaFarBump s

private theorem kappaDensity_smooth : ContDiff ℝ ∞ kappaDensity :=
  kappaBaseDensity_smooth.add (contDiff_const.mul kappaFarBump_smooth)

private theorem kappaDensity_pos (s : ℝ) : 0 < kappaDensity s :=
  add_pos_of_pos_of_nonneg (kappaBaseDensity_pos s)
    (mul_nonneg kappaMassDeficit_pos.le (kappaFarBump_nonneg s))

private theorem kappaDensity_neg (s : ℝ) : kappaDensity (-s) = kappaDensity s := by
  simp only [kappaDensity, kappaBaseDensity_neg, kappaFarBump_neg]

private theorem kappaDensity_tail (s : ℝ) (hs : 12 ≤ |s|) : kappaDensity s = 1 := by
  simp only [kappaDensity, kappaBaseDensity_tail s (show 11 ≤ |s| by linarith),
    kappaFarBump_tail_zero s hs, mul_zero, add_zero]

private theorem kappaDensity_core (s : ℝ) (hs : |s| ≤ 10) : kappaDensity s = kappaCoreDensity s := by
  simp only [kappaDensity, kappaBaseDensity_core s hs,
    kappaFarBump_core_zero s (show |s| ≤ 11 by linarith), mul_zero, add_zero]

private theorem kappaDensity_compact : HasCompactSupport (fun s : ℝ => kappaDensity s - 1) := by
  apply HasCompactSupport.intro (K := Icc (-12 : ℝ) 12) isCompact_Icc
  intro s hs
  have hb : 12 ≤ |s| := by
    by_contra h
    have hlt : |s| < 12 := lt_of_not_ge h
    have hbounds := abs_lt.mp hlt
    exact hs ⟨hbounds.1.le, hbounds.2.le⟩
  simp only [kappaDensity_tail s hb, sub_self]

private theorem kappaDensity_half_integral : (∫ u in (0 : ℝ)..(1 / 2), kappaDensity u) = 1 / 2 := by
  have heq : (∫ u in (0 : ℝ)..(1 / 2), kappaDensity u) =
      ∫ u in (0 : ℝ)..(1 / 2), kappaCoreDensity u := by
    apply intervalIntegral.integral_congr
    intro u hu
    have hb : u ∈ Icc (0 : ℝ) (1 / 2) := by
      simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] using hu
    exact kappaDensity_core u (by rw [abs_of_nonneg hb.1]; linarith [hb.2])
  rw [heq, kappaCoreDensity_right_integral (1 / 2) (by norm_num)]
  ring

private theorem kappaDensity_twelve_integral : (∫ u in (0 : ℝ)..12, kappaDensity u) = 12 := by
  simp only [kappaDensity]
  rw [intervalIntegral.integral_add (f := kappaBaseDensity)
    (g := fun u : ℝ => kappaMassDeficit * kappaFarBump u)
    (kappaBaseDensity_smooth.continuous.intervalIntegrable _ _)
    ((continuous_const.mul kappaFarBump_smooth.continuous).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, kappaFarBump_integral]
  unfold kappaMassDeficit
  ring

private def kappaClock : ℝ → ℝ :=
  KnotHolonomy.Geometry.RegularArcClock.speedClock kappaDensity 0

private theorem kappaClock_smooth : ContDiff ℝ ∞ kappaClock :=
  KnotHolonomy.Geometry.RegularArcClock.speedClock_smooth _ kappaDensity_smooth 0

private theorem kappaClock_hasDerivAt (s : ℝ) : HasDerivAt kappaClock (kappaDensity s) s :=
  KnotHolonomy.Geometry.RegularArcClock.speedClock_hasDerivAt _ kappaDensity_smooth.continuous 0 s

private theorem kappaClock_neg (s : ℝ) : kappaClock (-s) = -kappaClock s := by
  change (∫ u in (0 : ℝ)..(-s), kappaDensity u) = -(∫ u in (0 : ℝ)..s, kappaDensity u)
  have h := intervalIntegral.integral_comp_neg kappaDensity (a := (0 : ℝ)) (b := s)
  simp only [kappaDensity_neg, neg_zero] at h
  rw [intervalIntegral.integral_symm (a := (0 : ℝ)) (b := -s)] at h
  linarith

private theorem kappaClock_half : kappaClock (1 / 2) = 1 / 2 := kappaDensity_half_integral

private theorem kappaClock_minus_half : kappaClock (-1 / 2) = -1 / 2 := by
  simpa only [neg_div] using (kappaClock_neg (1 / 2)).trans (congrArg Neg.neg kappaClock_half)

private theorem kappaClock_twelve : kappaClock 12 = 12 := kappaDensity_twelve_integral

private theorem kappaClock_minus_twelve : kappaClock (-12) = -12 := by
  rw [kappaClock_neg, kappaClock_twelve]

private theorem kappaClock_right_tail (s : ℝ) (hs : 12 ≤ s) : kappaClock s = s := by
  have h := KnotHolonomy.Geometry.RegularArcClock.speedClock_right_tail kappaDensity
    kappaDensity_smooth.continuous 0 12 s hs
    (fun u hu => kappaDensity_tail u (hu.trans (le_abs_self u)))
  change kappaClock s = kappaClock 12 + (s - 12) at h
  rw [kappaClock_twelve] at h
  linarith

private theorem kappaClock_left_tail (s : ℝ) (hs : s ≤ -12) : kappaClock s = s := by
  have h := kappaClock_right_tail (-s) (by linarith)
  rw [kappaClock_neg] at h
  linarith

private def kappa : ℝ ≃ₘ[ℝ] ℝ :=
  KnotHolonomy.Geometry.RegularArcClock.speedClockDiffeomorph kappaDensity kappaDensity_smooth
    kappaDensity_pos kappaDensity_compact 0

private theorem kappa_apply (s : ℝ) : kappa s = kappaClock s := rfl

private def kappaAt (t s : ℝ) : ℝ :=
  (1 - Real.smoothTransition t) * s + Real.smoothTransition t * kappaClock s

private theorem kappaAt_joint_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => kappaAt p.1 p.2) :=
  ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul contDiff_snd).add
    ((Real.smoothTransition.contDiff.comp contDiff_fst).mul (kappaClock_smooth.comp contDiff_snd))

private theorem kappaAt_smooth (t : ℝ) : ContDiff ℝ ∞ (kappaAt t) :=
  kappaAt_joint_smooth.comp (contDiff_const.prodMk contDiff_id)

private def kappaAtDensity (t s : ℝ) : ℝ :=
  1 - Real.smoothTransition t + Real.smoothTransition t * kappaDensity s

private theorem kappaAtDensity_smooth (t : ℝ) : ContDiff ℝ ∞ (kappaAtDensity t) :=
  contDiff_const.add (contDiff_const.mul kappaDensity_smooth)

private theorem kappaAtDensity_pos (t s : ℝ) : 0 < kappaAtDensity t s := by
  have hθ := Real.smoothTransition.le_one t
  have hθ0 := Real.smoothTransition.nonneg t
  have hd := kappaDensity_pos s
  by_cases hzero : Real.smoothTransition t = 0
  · simp [kappaAtDensity, hzero]
  · have hpos : 0 < Real.smoothTransition t := lt_of_le_of_ne hθ0 (Ne.symm hzero)
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hθ) (mul_pos hpos hd)

private theorem kappaAt_hasDerivAt (t s : ℝ) :
    HasDerivAt (kappaAt t) (kappaAtDensity t s) s := by
  convert ((hasDerivAt_id s).const_mul (1 - Real.smoothTransition t)).add
    ((kappaClock_hasDerivAt s).const_mul (Real.smoothTransition t)) using 1
  all_goals first | rfl | simp only [mul_one, kappaAtDensity]

private theorem kappaAt_strictMono (t : ℝ) : StrictMono (kappaAt t) :=
  strictMono_of_hasDerivAt_pos (kappaAt_hasDerivAt t) (kappaAtDensity_pos t)

private theorem kappaAt_left_stationary (t : ℝ) (ht : t ≤ 0) (s : ℝ) : kappaAt t s = s := by
  simp [kappaAt, Real.smoothTransition.zero_of_nonpos ht]

private theorem kappaAt_right_stationary (t : ℝ) (ht : 1 ≤ t) (s : ℝ) : kappaAt t s = kappaClock s := by
  simp [kappaAt, Real.smoothTransition.one_of_one_le ht]

private theorem kappaAt_source_stationary (t s : ℝ) (hs : 12 ≤ |s|) : kappaAt t s = s := by
  have hk : kappaClock s = s := by
    by_cases hp : 0 ≤ s
    · exact kappaClock_right_tail s (by rwa [abs_of_nonneg hp] at hs)
    · exact kappaClock_left_tail s (by rw [abs_of_neg (lt_of_not_ge hp)] at hs; linarith)
  rw [kappaAt, hk]
  ring

private theorem kappaAt_half (t : ℝ) : kappaAt t (1 / 2) = 1 / 2 := by
  rw [kappaAt, kappaClock_half]
  ring

private theorem kappaAt_minus_half (t : ℝ) : kappaAt t (-1 / 2) = -1 / 2 := by
  rw [kappaAt, kappaClock_minus_half]
  ring

private theorem kappaAt_neg (t s : ℝ) : kappaAt t (-s) = -kappaAt t s := by
  rw [kappaAt, kappaClock_neg, kappaAt]
  ring

private theorem kappaAt_zero (t : ℝ) : kappaAt t 0 = 0 := by
  have hzero : kappaClock 0 = 0 := by
    change (∫ u in (0 : ℝ)..0, kappaDensity u) = 0
    exact intervalIntegral.integral_same
  simp [kappaAt, hzero]

private theorem kappaAt_eq_half_iff (t s : ℝ) : kappaAt t s = 1 / 2 ↔ s = 1 / 2 := by
  have h : kappaAt t s = kappaAt t (1 / 2) ↔ s = 1 / 2 := (kappaAt_strictMono t).injective.eq_iff
  simpa only [kappaAt_half] using h

private theorem kappaAt_eq_minus_half_iff (t s : ℝ) : kappaAt t s = -1 / 2 ↔ s = -1 / 2 := by
  have h : kappaAt t s = kappaAt t (-1 / 2) ↔ s = -1 / 2 := (kappaAt_strictMono t).injective.eq_iff
  simpa only [kappaAt_minus_half] using h

private theorem kappaAtDensity_tail (t s : ℝ) (hs : 12 ≤ |s|) : kappaAtDensity t s = 1 := by
  rw [kappaAtDensity, kappaDensity_tail s hs]
  ring

private theorem kappaAtDensity_compact (t : ℝ) :
    HasCompactSupport (fun s : ℝ => kappaAtDensity t s - 1) := by
  apply HasCompactSupport.intro (K := Icc (-12 : ℝ) 12) isCompact_Icc
  intro s hs
  have hb : 12 ≤ |s| := by
    by_contra h
    have hbounds := abs_lt.mp (lt_of_not_ge h)
    exact hs ⟨hbounds.1.le, hbounds.2.le⟩
  simp only [kappaAtDensity_tail t s hb, sub_self]

private def kappaAtDiffeomorph (t : ℝ) : ℝ ≃ₘ[ℝ] ℝ :=
  KnotHolonomy.Geometry.RegularArcClock.speedClockDiffeomorph (kappaAtDensity t)
    (kappaAtDensity_smooth t) (kappaAtDensity_pos t) (kappaAtDensity_compact t) 0

private theorem kappaAtDiffeomorph_apply (t s : ℝ) : kappaAtDiffeomorph t s = kappaAt t s := by
  change (∫ u in (0 : ℝ)..s, kappaAtDensity t u) = kappaAt t s
  simp only [kappaAtDensity]
  rw [intervalIntegral.integral_add (f := fun _ : ℝ => 1 - Real.smoothTransition t)
    (g := fun u : ℝ => Real.smoothTransition t * kappaDensity u)
    (continuous_const.intervalIntegrable _ _)
    ((continuous_const.mul kappaDensity_smooth.continuous).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
  change (s - 0) • (1 - Real.smoothTransition t) + Real.smoothTransition t * kappaClock s = kappaAt t s
  simp only [smul_eq_mul, sub_zero, kappaAt]
  ring

private def kappaTrack (p : ℝ × ℝ) : Plane :=
  affinePlane (riTemplate afterTime 0 (kappaAt p.1 p.2))

private theorem kappaTrack_smooth : ContDiff ℝ ∞ kappaTrack :=
  affineAfter_smooth.comp kappaAt_joint_smooth

private theorem kappaTrack_left (t : ℝ) (ht : t ≤ 0) (s : ℝ) : kappaTrack (t, s) = kappaTrack (0, s) := by
  simp only [kappaTrack, kappaAt_left_stationary t ht s, kappaAt_left_stationary 0 le_rfl s]

private theorem kappaTrack_right (t : ℝ) (ht : 1 ≤ t) (s : ℝ) : kappaTrack (t, s) = kappaTrack (1, s) := by
  simp only [kappaTrack, kappaAt_right_stationary t ht s, kappaAt_right_stationary 1 le_rfl s]

private theorem kappaTrack_fixed (t s : ℝ) (hs : 12 ≤ |s|) : kappaTrack (t, s) = kappaTrack (0, s) := by
  simp only [kappaTrack, kappaAt_source_stationary t s hs, kappaAt_source_stationary 0 s hs]

private theorem kappaTrack_tail (t s : ℝ) (hs : 12 ≤ |s|) :
    kappaTrack (t, s) = affinePlane (RealArcGraphIsotopy.polynomialTail s) := by
  rw [kappaTrack, kappaAt_source_stationary t s hs]
  congr 1
  have hc := cutoff_zero (show (3 / 2 : ℝ) ≤ |s| by linarith)
  simp [riTemplate, RealArcGraphIsotopy.polynomialTail, hc]

private theorem kappaTrack_avoids_origin (t s : ℝ) : kappaTrack (t, s) ≠ 0 :=
  affine_origin_not_after_graph (kappaAt t s)

private theorem kappaTrack_fibres (t x y : ℝ) :
    kappaTrack (t, x) = kappaTrack (t, y) ↔
      x = y ∨ (x = 1 / 2 ∧ y = -1 / 2) ∨ (x = -1 / 2 ∧ y = 1 / 2) := by
  change affinePlane (riTemplate afterTime 0 (kappaAt t x)) =
    affinePlane (riTemplate afterTime 0 (kappaAt t y)) ↔ _
  change affinePlane.toEquiv (riTemplate afterTime 0 (kappaAt t x)) =
    affinePlane.toEquiv (riTemplate afterTime 0 (kappaAt t y)) ↔ _
  rw [affinePlane.toEquiv.injective.eq_iff]
  by_cases hxy : x = y
  · subst y
    simp
  · have hne : kappaAt t x ≠ kappaAt t y := (kappaAt_strictMono t).injective.ne hxy
    rw [ri_after_double_iff _ _ hne]
    simp only [← neg_div, kappaAt_eq_half_iff, kappaAt_eq_minus_half_iff, hxy, false_or]

private theorem kappaTrack_fixed_fibres (t v x y : ℝ) :
    kappaTrack (t, x) = kappaTrack (t, y) ↔ kappaTrack (v, x) = kappaTrack (v, y) := by
  rw [kappaTrack_fibres, kappaTrack_fibres]

private theorem kappaTrack_noTriple (t x y z : ℝ)
    (hxy : kappaTrack (t, x) = kappaTrack (t, y))
    (hxz : kappaTrack (t, x) = kappaTrack (t, z)) : x = y ∨ x = z ∨ y = z := by
  rcases (kappaTrack_fibres t x y).mp hxy with h | h | h
  · exact Or.inl h
  · rcases (kappaTrack_fibres t x z).mp hxz with hz | hz | hz
    · exact Or.inr (Or.inl hz)
    · exact Or.inr (Or.inr (h.2.trans hz.2.symm))
    · exfalso
      linarith [h.1, hz.1]
  · rcases (kappaTrack_fibres t x z).mp hxz with hz | hz | hz
    · exact Or.inr (Or.inl hz)
    · exfalso
      linarith [h.1, hz.1]
    · exact Or.inr (Or.inr (h.2.trans hz.2.symm))

private theorem affineAfter_first_value (s : ℝ) :
    (affinePlane (riTemplate afterTime 0 s)) 0 = 11 / 4 - 22 * s ^ 2 := by
  change (affineMap (riTemplate afterTime 0 s)) 0 = _
  simp [affineMap, riTemplate]
  ring

private theorem affineAfter_first_hasDerivAt (s : ℝ) :
    HasDerivAt (fun v : ℝ => (affinePlane (riTemplate afterTime 0 v)) 0) (-44 * s) s := by
  simp_rw [affineAfter_first_value]
  convert (hasDerivAt_const s (11 / 4 : ℝ)).sub ((hasDerivAt_pow 2 s).const_mul 22) using 1
  ring

private theorem affineAfter_hasDerivAt (s : ℝ) :
    HasDerivAt (fun v : ℝ => affinePlane (riTemplate afterTime 0 v))
      (deriv (fun v : ℝ => affinePlane (riTemplate afterTime 0 v)) s) s :=
  (affineAfter_smooth.differentiable (by simp)).differentiableAt.hasDerivAt

private theorem kappaTrack_hasDerivAt (t s : ℝ) :
    HasDerivAt (fun v : ℝ => kappaTrack (t, v))
      (kappaAtDensity t s • deriv (fun v : ℝ => affinePlane (riTemplate afterTime 0 v)) (kappaAt t s)) s :=
  (affineAfter_hasDerivAt (kappaAt t s)).scomp s (kappaAt_hasDerivAt t s)

private theorem kappaTrack_regular (t s : ℝ) : deriv (fun v : ℝ => kappaTrack (t, v)) s ≠ 0 := by
  intro hz
  have ha := affineAfter_hasDerivAt (kappaAt t s)
  have hfirst : (deriv (fun v : ℝ => affinePlane (riTemplate afterTime 0 v)) (kappaAt t s)) 0 =
      -44 * kappaAt t s :=
    (hasDerivAt_pi.mp ha 0).unique (affineAfter_first_hasDerivAt (kappaAt t s))
  have hfull := (kappaTrack_hasDerivAt t s).deriv
  have hzero := congrArg (fun v : Plane => v 0) hfull
  rw [hz] at hzero
  simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, hfirst] at hzero
  have hk : kappaAt t s = 0 := by
    have hprod : (-44 * kappaAt t s) * kappaAtDensity t s = 0 := by nlinarith
    have hleft : -44 * kappaAt t s = 0 :=
      (mul_eq_zero.mp hprod).resolve_right (kappaAtDensity_pos t s).ne'
    linarith
  have hc : HasDerivAt (fun v : ℝ => affinePlane (riTemplate afterTime 0 v))
      (![0, 44 * Real.pi] : Plane) (kappaAt t s) := by
    have hzcore := affineAfter_hasDerivAt_core 0 (by norm_num)
    have hv : (![-44 * (0 : ℝ), -176 * Real.pi * (3 * 0 ^ 2 - 1 / 4)] : Plane) = ![0, 44 * Real.pi] := by
      ext i
      fin_cases i
      · change -44 * (0 : ℝ) = 0
        ring
      · change -176 * Real.pi * (3 * (0 : ℝ) ^ 2 - 1 / 4) = 44 * Real.pi
        ring
    rw [hv] at hzcore
    simpa only [hk] using hzcore
  have hcore := (hc.scomp s (kappaAt_hasDerivAt t s)).deriv
  change deriv (fun v : ℝ => kappaTrack (t, v)) s = _ at hcore
  rw [hz] at hcore
  have hone := congrArg (fun v : Plane => v 1) hcore
  simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
    Matrix.cons_val_zero] at hone
  have hp := mul_pos (kappaAtDensity_pos t s) (mul_pos (by norm_num : (0 : ℝ) < 44) Real.pi_pos)
  linarith

private theorem kappaTrack_deriv_minus (t : ℝ) :
    deriv (fun v : ℝ => kappaTrack (t, v)) (-1 / 2) =
      kappaAtDensity t (-1 / 2) • (![22, -88 * Real.pi] : Plane) := by
  have hc : HasDerivAt (fun v : ℝ => affinePlane (riTemplate afterTime 0 v))
      (![22, -88 * Real.pi] : Plane) (kappaAt t (-1 / 2)) := by
    simpa only [kappaAt_minus_half] using affineAfter_hasDerivAt_minus
  exact (hc.scomp (-1 / 2) (kappaAt_hasDerivAt t (-1 / 2))).deriv

private theorem kappaTrack_deriv_plus (t : ℝ) :
    deriv (fun v : ℝ => kappaTrack (t, v)) (1 / 2) =
      kappaAtDensity t (1 / 2) • (![-22, -88 * Real.pi] : Plane) := by
  have hc : HasDerivAt (fun v : ℝ => affinePlane (riTemplate afterTime 0 v))
      (![-22, -88 * Real.pi] : Plane) (kappaAt t (1 / 2)) := by
    simpa only [kappaAt_half] using affineAfter_hasDerivAt_plus
  exact (hc.scomp (1 / 2) (kappaAt_hasDerivAt t (1 / 2))).deriv

private theorem plane_pair_linearIndependent (p q : Plane) (hdet : det2 p q ≠ 0) :
    LinearIndependent ℝ ![p, q] := by
  apply Matrix.linearIndependent_rows_of_det_ne_zero (A := (![p, q] : Matrix (Fin 2) (Fin 2) ℝ))
  simpa only [Matrix.det_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, det2] using hdet

private theorem kappaTrack_transverse (t x y : ℝ) (hne : x ≠ y)
    (heq : kappaTrack (t, x) = kappaTrack (t, y)) :
    LinearIndependent ℝ ![deriv (fun v : ℝ => kappaTrack (t, v)) x,
      deriv (fun v : ℝ => kappaTrack (t, v)) y] := by
  rcases (kappaTrack_fibres t x y).mp heq with h | h | h
  · exact (hne h).elim
  · rcases h with ⟨rfl, rfl⟩
    apply plane_pair_linearIndependent
    rw [kappaTrack_deriv_plus, kappaTrack_deriv_minus]
    simp only [det2, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hp := mul_pos (mul_pos (kappaAtDensity_pos t (1 / 2))
      (kappaAtDensity_pos t (-1 / 2))) Real.pi_pos
    nlinarith
  · rcases h with ⟨rfl, rfl⟩
    apply plane_pair_linearIndependent
    rw [kappaTrack_deriv_minus, kappaTrack_deriv_plus]
    simp only [det2, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hp := mul_pos (mul_pos (kappaAtDensity_pos t (1 / 2))
      (kappaAtDensity_pos t (-1 / 2))) Real.pi_pos
    nlinarith

private theorem kappaTrack_RegularFamily : RealArcGraphIsotopy.RegularFamily kappaTrack where
  regular := kappaTrack_regular
  noTriple := kappaTrack_noTriple
  transverse := kappaTrack_transverse

private theorem exists_kappa_motion :
    ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane, ∃ K : Set Plane,
      IsCompact K ∧ K ⊆ ({0} : Set Plane)ᶜ ∧
      (∀ (t : unitInterval) (y : Plane), y ∉ K → Φ (t, y) = y) ∧
      (∀ (t : unitInterval) (y : Plane), y ∉ ({0} : Set Plane)ᶜ → Φ (t, y) = y) ∧
      ∀ (t : unitInterval) (s : ℝ), Φ (t, kappaTrack (0, s)) = kappaTrack ((t : ℝ), s) := by
  apply exists_affine12_plane_motion kappaTrack_smooth kappaTrack_tail kappaTrack_RegularFamily
    kappaTrack_fixed_fibres kappaTrack_left kappaTrack_right 12 ({0} : Set Plane)ᶜ isClosed_singleton.isOpen_compl
    kappaTrack_fixed
  intro t ht s hs
  exact kappaTrack_avoids_origin t s

private def kappaMotion : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane := exists_kappa_motion.choose

private def kappaMotionSupport : Set Plane := exists_kappa_motion.choose_spec.choose

private theorem kappaMotionSupport_compact : IsCompact kappaMotionSupport :=
  exists_kappa_motion.choose_spec.choose_spec.1

private theorem kappaMotionSupport_avoids_origin : kappaMotionSupport ⊆ ({0} : Set Plane)ᶜ :=
  exists_kappa_motion.choose_spec.choose_spec.2.1

private theorem kappaMotion_eq_self (t : unitInterval) (y : Plane) (hy : y ∉ kappaMotionSupport) :
    kappaMotion (t, y) = y := exists_kappa_motion.choose_spec.choose_spec.2.2.1 t y hy

private theorem kappaMotion_origin (t : unitInterval) : kappaMotion (t, 0) = 0 :=
  kappaMotion_eq_self t 0 (fun h => kappaMotionSupport_avoids_origin h rfl)

private theorem kappaMotion_tracks (t : unitInterval) (s : ℝ) :
    kappaMotion (t, affinePlane (riTemplate afterTime 0 s)) =
      affinePlane (riTemplate afterTime 0 (kappaAt t s)) := by
  have h := exists_kappa_motion.choose_spec.choose_spec.2.2.2.2 t s
  simpa only [kappaMotion, kappaTrack, kappaAt_left_stationary 0 le_rfl] using h

private theorem kappaMotion_center (t : unitInterval) : kappaMotion (t, crossingCenter) = crossingCenter := by
  have h := kappaMotion_tracks t (1 / 2)
  simpa only [kappaAt_half, affineModel_plus_anchor] using h

private theorem kappaMotion_final_tracks (s : ℝ) :
    kappaMotion.final (affinePlane (riTemplate afterTime 0 s)) =
      affinePlane (riTemplate afterTime 0 (kappaClock s)) := by
  rw [TauCeti.Diffeotopy.final_apply]
  have h := kappaMotion_tracks 1 s
  change kappaMotion (1, affinePlane (riTemplate afterTime 0 s)) =
    affinePlane (riTemplate afterTime 0 (kappaAt (1 : ℝ) s)) at h
  simpa only [kappaAt_right_stationary 1 le_rfl] using h

private def jointKappaMap (p : ℝ × ℝ) : ℝ × ℝ := (p.1, kappaAt p.1 p.2)

private theorem jointKappaMap_smooth : ContDiff ℝ ∞ jointKappaMap :=
  contDiff_fst.prodMk kappaAt_joint_smooth

private theorem jointKappaMap_derivative_formula (p : ℝ × ℝ) :
    ∃ a : ℝ, ∀ h : ℝ × ℝ,
      fderiv ℝ jointKappaMap p h = (h.1, a * h.1 + kappaAtDensity p.1 p.2 * h.2) := by
  let D := fderiv ℝ jointKappaMap p
  have hD : HasFDerivAt jointKappaMap D p :=
    (jointKappaMap_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hf : HasFDerivAt (fun q : ℝ × ℝ => q.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp D) p :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := jointKappaMap p)).comp p hD
  have hfst := hf.unique (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have hcurve : HasDerivAt (fun s : ℝ => (p.1, s)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hsource : HasDerivAt (fun s : ℝ => jointKappaMap (p.1, s))
      (0, kappaAtDensity p.1 p.2) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (kappaAt_hasDerivAt p.1 p.2)
  have hchain : HasDerivAt (jointKappaMap ∘ fun s : ℝ => (p.1, s)) (D (0, 1)) p.2 :=
    hD.comp_hasDerivAt (l := jointKappaMap) (l' := D) (f := fun s : ℝ => (p.1, s)) p.2 hcurve
  have hcol1 : D (0, 1) = (0, kappaAtDensity p.1 p.2) := hchain.unique hsource
  let a : ℝ := (D (1, 0)).2
  have hcol0 : D (1, 0) = (1, a) := by
    apply Prod.ext
    · have h := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1, 0)) hfst
      exact h
    · rfl
  refine ⟨a, ?_⟩
  intro h
  have hrep : h = h.1 • ((1, 0) : ℝ × ℝ) + h.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  change D h = _
  calc
    D h = D (h.1 • ((1, 0) : ℝ × ℝ) + h.2 • ((0, 1) : ℝ × ℝ)) := congrArg D hrep
    _ = h.1 • D (1, 0) + h.2 • D (0, 1) := by rw [map_add, map_smul, map_smul]
    _ = (h.1, a * h.1 + kappaAtDensity p.1 p.2 * h.2) := by
      rw [hcol0, hcol1]
      ext <;> simp [mul_comm]

private theorem jointKappaMap_derivative_bijective (p : ℝ × ℝ) :
    Function.Bijective (fderiv ℝ jointKappaMap p) := by
  rcases jointKappaMap_derivative_formula p with ⟨a, hD⟩
  have hb : 0 < kappaAtDensity p.1 p.2 := kappaAtDensity_pos _ _
  constructor
  · intro x y hxy
    have hfirst := congrArg Prod.fst hxy
    rw [hD x, hD y] at hfirst
    change x.1 = y.1 at hfirst
    have hsecond := congrArg Prod.snd hxy
    rw [hD x, hD y] at hsecond
    change a * x.1 + kappaAtDensity p.1 p.2 * x.2 =
      a * y.1 + kappaAtDensity p.1 p.2 * y.2 at hsecond
    rw [hfirst] at hsecond
    have hmul : kappaAtDensity p.1 p.2 * x.2 = kappaAtDensity p.1 p.2 * y.2 := by linarith
    exact Prod.ext hfirst (mul_left_cancel₀ hb.ne' hmul)
  · intro y
    refine ⟨(y.1, (y.2 - a * y.1) / kappaAtDensity p.1 p.2), ?_⟩
    rw [hD]
    apply Prod.ext
    · rfl
    · change a * y.1 + kappaAtDensity p.1 p.2 *
        ((y.2 - a * y.1) / kappaAtDensity p.1 p.2) = y.2
      field_simp [hb.ne']
      ring

private theorem exists_jointKappaDerivativeEquiv (p : ℝ × ℝ) :
    ∃ L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), HasFDerivAt jointKappaMap (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p := by
  have hbij := jointKappaMap_derivative_bijective p
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ jointKappaMap p)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  refine ⟨L, ?_⟩
  change HasFDerivAt jointKappaMap (fderiv ℝ jointKappaMap p) p
  exact (jointKappaMap_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt

private def jointKappaDerivativeEquiv (p : ℝ × ℝ) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  (exists_jointKappaDerivativeEquiv p).choose

private theorem jointKappaDerivativeEquiv_hasFDerivAt (p : ℝ × ℝ) :
    HasFDerivAt jointKappaMap (jointKappaDerivativeEquiv p : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p :=
  (exists_jointKappaDerivativeEquiv p).choose_spec

private theorem jointKappaMap_isOpenMap : IsOpenMap jointKappaMap := by
  apply isOpenMap_of_hasStrictFDerivAt_equiv (f' := jointKappaDerivativeEquiv)
  intro p
  exact jointKappaMap_smooth.contDiffAt.hasStrictFDerivAt'
    (jointKappaDerivativeEquiv_hasFDerivAt p) (by simp)

private theorem jointKappaMap_bijective : Function.Bijective jointKappaMap := by
  constructor
  · intro p q h
    have ht := congrArg Prod.fst h
    change p.1 = q.1 at ht
    have hs := congrArg Prod.snd h
    change kappaAt p.1 p.2 = kappaAt q.1 q.2 at hs
    rw [← ht] at hs
    exact Prod.ext ht ((kappaAt_strictMono p.1).injective hs)
  · intro p
    obtain ⟨s, hs⟩ := (kappaAtDiffeomorph p.1).toEquiv.surjective p.2
    change kappaAtDiffeomorph p.1 s = p.2 at hs
    rw [kappaAtDiffeomorph_apply] at hs
    exact ⟨(p.1, s), Prod.ext rfl hs⟩

private def jointKappaHomeomorph : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  (Equiv.ofBijective jointKappaMap jointKappaMap_bijective).toHomeomorphOfContinuousOpen
    jointKappaMap_smooth.continuous jointKappaMap_isOpenMap

private theorem jointKappaHomeomorph_apply (p : ℝ × ℝ) :
    jointKappaHomeomorph p = jointKappaMap p := rfl

private theorem jointKappaHomeomorphInverse_smooth :
    ContDiff ℝ ∞ (jointKappaHomeomorph.symm : (ℝ × ℝ) → (ℝ × ℝ)) := by
  have hD : ∀ p : ℝ × ℝ, HasFDerivAt jointKappaHomeomorph
      (jointKappaDerivativeEquiv p : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p := by
    intro p
    change HasFDerivAt jointKappaMap _ p
    exact jointKappaDerivativeEquiv_hasFDerivAt p
  have hF : ContDiff ℝ ∞ (jointKappaHomeomorph : (ℝ × ℝ) → (ℝ × ℝ)) := by
    change ContDiff ℝ ∞ jointKappaMap
    exact jointKappaMap_smooth
  exact jointKappaHomeomorph.contDiff_symm hD hF

private def jointKappaDiffeomorph : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ) where
  toEquiv := jointKappaHomeomorph.toEquiv
  contMDiff_toFun := jointKappaMap_smooth.contMDiff
  contMDiff_invFun := jointKappaHomeomorphInverse_smooth.contMDiff

private theorem jointKappaDiffeomorph_apply (p : ℝ × ℝ) :
    jointKappaDiffeomorph p = (p.1, kappaAt p.1 p.2) := rfl

private theorem jointKappaInverse_fst (p : ℝ × ℝ) :
    (jointKappaDiffeomorph.symm p).1 = p.1 := by
  have h := congrArg Prod.fst (jointKappaDiffeomorph.apply_symm_apply p)
  exact h

private theorem jointKappaInverse_snd (p : ℝ × ℝ) :
    kappaAt p.1 (jointKappaDiffeomorph.symm p).2 = p.2 := by
  have h := congrArg Prod.snd (jointKappaDiffeomorph.apply_symm_apply p)
  change kappaAt (jointKappaDiffeomorph.symm p).1 (jointKappaDiffeomorph.symm p).2 = p.2 at h
  rwa [jointKappaInverse_fst] at h

private theorem sourceBump_primitive_neg (s : ℝ) :
    (∫ u in (0 : ℝ)..(-s), sourceBump u) = -(∫ u in (0 : ℝ)..s, sourceBump u) := by
  have h := intervalIntegral.integral_comp_neg sourceBump (a := (0 : ℝ)) (b := s)
  simp only [sourceBump_neg, neg_zero] at h
  rw [intervalIntegral.integral_symm (a := (0 : ℝ)) (b := -s)] at h
  linarith

private theorem clockTime_neg (s : ℝ) : clockTime clockEpsilon (-s) = 7 - clockTime clockEpsilon s := by
  rw [clockTime_formula, clockTime_formula, sourceBump_primitive_neg]
  ring

private theorem kappaClock_core_integral (s : ℝ) (hs : 0 ≤ s) (hs10 : s ≤ 10) :
    kappaClock s = ∫ u in (0 : ℝ)..s, kappaCoreDensity u := by
  change (∫ u in (0 : ℝ)..s, kappaDensity u) = _
  apply intervalIntegral.integral_congr
  intro u hu
  have hb : u ∈ Icc (0 : ℝ) s := by simpa only [uIcc_of_le hs] using hu
  exact kappaDensity_core u (by rw [abs_of_nonneg hb.1]; exact hb.2.trans hs10)

private theorem kappaClock_mid_clock (s : ℝ) (hs : 2 / 5 ≤ s) (hs10 : s ≤ 10) :
    kappaClock s - 1 / 2 = (5 / 8 - clockTime clockEpsilon s) / 11 := by
  rw [kappaClock_core_integral s (by linarith) hs10]
  have hcentral := kappaCentralBump_right_integral s hs
  have hclock : (∫ u in (0 : ℝ)..s, clockDensity clockEpsilon u) =
      s * clockEpsilon + (23 / 4 - clockEpsilon) * (∫ u in (0 : ℝ)..s, sourceBump u) := by
    simp only [clockDensity]
    rw [intervalIntegral.integral_add (f := fun _ : ℝ => clockEpsilon)
      (g := fun u : ℝ => (23 / 4 - clockEpsilon) * sourceBump u)
      (continuous_const.intervalIntegrable _ _)
      ((continuous_const.mul sourceBump_smooth.continuous).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    simp only [smul_eq_mul, sub_zero]
  simp only [kappaCoreDensity]
  rw [intervalIntegral.integral_add (f := fun u : ℝ => (11 : ℝ)⁻¹ * clockDensity clockEpsilon u)
    (g := fun u : ℝ => (21 / 44) * kappaCentralBump u)
    ((continuous_const.mul (clockDensity_smooth clockEpsilon).continuous).intervalIntegrable _ _)
    ((continuous_const.mul kappaCentralBump_smooth.continuous).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hclock, hcentral,
    clockTime_formula]
  ring

private theorem kappaClock_left_mid_clock (s : ℝ) (hs : s ≤ -2 / 5) (hs10 : -10 ≤ s) :
    kappaClock s + 1 / 2 = (51 / 8 - clockTime clockEpsilon s) / 11 := by
  have h := kappaClock_mid_clock (-s) (by linarith) (by linarith)
  rw [kappaClock_neg, clockTime_neg] at h
  linarith

private theorem kappaClock_inner_gap : sourceBumpGap ≤ kappaClock (1 / 2) - kappaClock (2 / 5) := by
  have htail : (1 / 2 : ℝ) - (∫ u in (0 : ℝ)..(2 / 5), sourceBump u) = sourceBumpTail := by
    have h := intervalIntegral.integral_interval_sub_left (a := (0 : ℝ)) (b := 1 / 2)
      (c := 2 / 5) (μ := MeasureTheory.volume)
      (sourceBump_smooth.continuous.intervalIntegrable _ _)
      (sourceBump_smooth.continuous.intervalIntegrable _ _)
    rw [sourceBump_half_integral] at h
    exact h
  have hm := kappaClock_mid_clock (2 / 5) le_rfl (by norm_num)
  rw [clockTime_formula] at hm
  have hb : (∫ u in (0 : ℝ)..(2 / 5), sourceBump u) = 1 / 2 - sourceBumpTail := by linarith
  rw [hb] at hm
  have hformula : kappaClock (1 / 2) - kappaClock (2 / 5) =
      clockEpsilon / 110 + (23 / 4 - clockEpsilon) * sourceBumpTail / 11 := by
    rw [kappaClock_half]
    nlinarith
  rw [hformula]
  have hgap := clockDensity_tail_gap clockEpsilon clockEpsilon_le
  linarith [clockEpsilon_pos]

private theorem kappaClock_right_collar (s : ℝ) (hs : 1 / 2 ≤ s) (hs10 : s ≤ 10) :
    kappaClock s = 1 / 2 + clockEpsilon / 11 * (s - 1 / 2) := by
  rw [kappaClock_core_integral s (by linarith) hs10,
    kappaCoreDensity_right_integral s hs]

private theorem kappaClock_left_collar (s : ℝ) (hs : s ≤ -1 / 2) (hs10 : -10 ≤ s) :
    kappaClock s = -1 / 2 + clockEpsilon / 11 * (s + 1 / 2) := by
  have h := kappaClock_right_collar (-s) (by linarith) (by linarith)
  rw [kappaClock_neg] at h
  linarith


private theorem normalizer_kappa_right_collar (s : ℝ) (hs : 1 / 2 ≤ s) (hs10 : s ≤ 10) :
    normalizer (affinePlane (riTemplate afterTime 0 (kappaClock s))) =
      afterRIII.curve (clockPoint (clockTime clockEpsilon s)) := by
  let u := kappaClock s - 1 / 2
  have hu0 : 0 ≤ u := by
    dsimp [u]
    rw [kappaClock_right_collar s hs hs10]
    have h := mul_nonneg (div_nonneg clockEpsilon_pos.le (by norm_num : (0 : ℝ) ≤ 11)) (sub_nonneg.mpr hs)
    linarith
  have hub : u ≤ (19 / 22) * clockEpsilon := by
    dsimp [u]
    rw [kappaClock_right_collar s hs hs10]
    nlinarith [clockEpsilon_pos]
  have hu : |u| < normalizerAxisRadius := by
    rw [abs_of_nonneg hu0]
    have hsmall := clockEpsilon_axis_small
    have hδ := normalizerSectorRadius_le_axis
    nlinarith [normalizerAxisRadius_pos]
  have hN := (normalizerAxisRadius_spec u hu).2
  have harg : 1 / 2 + u = kappaClock s := by dsimp [u]; ring
  have hclock : 5 / 8 - 11 * u = clockTime clockEpsilon s := by
    have h := kappaClock_mid_clock s (by linarith) hs10
    dsimp [u]
    linarith
  simpa only [harg, hclock] using hN

private theorem normalizer_kappa_left_collar (s : ℝ) (hs : s ≤ -1 / 2) (hs10 : -10 ≤ s) :
    normalizer (affinePlane (riTemplate afterTime 0 (kappaClock s))) =
      afterRIII.curve (clockPoint (clockTime clockEpsilon s)) := by
  let u := kappaClock s + 1 / 2
  have hu0 : u ≤ 0 := by
    dsimp [u]
    rw [kappaClock_left_collar s hs hs10]
    have h := mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg clockEpsilon_pos.le (by norm_num : (0 : ℝ) ≤ 11)) (sub_nonpos.mpr hs)
    nlinarith
  have hub : -u ≤ (19 / 22) * clockEpsilon := by
    dsimp [u]
    rw [kappaClock_left_collar s hs hs10]
    nlinarith [clockEpsilon_pos]
  have hu : |u| < normalizerAxisRadius := by
    rw [abs_of_nonpos hu0]
    have hsmall := clockEpsilon_axis_small
    have hδ := normalizerSectorRadius_le_axis
    nlinarith [normalizerAxisRadius_pos]
  have hN := (normalizerAxisRadius_spec u hu).1
  have harg : -1 / 2 + u = kappaClock s := by dsimp [u]; ring
  have hclock : 51 / 8 - 11 * u = clockTime clockEpsilon s := by
    have h := kappaClock_left_mid_clock s (by linarith) hs10
    dsimp [u]
    linarith
  simpa only [harg, hclock] using hN


private theorem kappaClock_strictMono : StrictMono kappaClock :=
  strictMono_of_hasDerivAt_pos kappaClock_hasDerivAt kappaDensity_pos

private theorem kappaInverse_clock (v : ℝ) : kappaClock (kappa.symm v) = v :=
  kappa.apply_symm_apply v

private theorem kappaInverse_half_bounds (v : ℝ) (hv : v ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    kappa.symm v ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
  constructor
  · by_contra hn
    have h := kappaClock_strictMono (lt_of_not_ge hn)
    rw [kappaInverse_clock, kappaClock_minus_half] at h
    linarith [hv.1]
  · by_contra hn
    have h := kappaClock_strictMono (lt_of_not_ge hn)
    rw [kappaInverse_clock, kappaClock_half] at h
    linarith [hv.2]

private theorem normalizer_kappa_right_inner (v : ℝ)
    (hv : 1 / 2 - normalizerSectorRadius < v) (hvhalf : v ≤ 1 / 2) :
    normalizer (affinePlane (riTemplate afterTime 0 v)) =
      afterRIII.curve (clockPoint (clockTime clockEpsilon (kappa.symm v))) := by
  let s := kappa.symm v
  have hk : kappaClock s = v := kappaInverse_clock v
  have hs : 2 / 5 < s := by
    by_contra hn
    have hm := kappaClock_strictMono.monotone (le_of_not_gt hn)
    rw [hk] at hm
    have hgap := kappaClock_inner_gap
    rw [kappaClock_half] at hgap
    nlinarith [normalizerSectorRadius_le_gap, sourceBumpGap_pos]
  have hshi : s ≤ 1 / 2 := by
    by_contra hn
    have hm := kappaClock_strictMono (lt_of_not_ge hn)
    rw [hk, kappaClock_half] at hm
    linarith
  let u := v - 1 / 2
  have hu0 : u ≤ 0 := by dsimp [u]; linarith
  have hu : |u| < normalizerAxisRadius := by
    rw [abs_of_nonpos hu0]
    dsimp [u]
    linarith [normalizerSectorRadius_le_axis]
  have hN := (normalizerAxisRadius_spec u hu).2
  have harg : 1 / 2 + u = v := by dsimp [u]; ring
  have hclock : 5 / 8 - 11 * u = clockTime clockEpsilon s := by
    have hm := kappaClock_mid_clock s hs.le (by linarith)
    rw [hk] at hm
    dsimp [u]
    linarith
  simpa only [harg, hclock] using hN

private theorem normalizer_kappa_left_inner (v : ℝ)
    (hvhalf : -1 / 2 ≤ v) (hv : v < -1 / 2 + normalizerSectorRadius) :
    normalizer (affinePlane (riTemplate afterTime 0 v)) =
      afterRIII.curve (clockPoint (clockTime clockEpsilon (kappa.symm v))) := by
  let s := kappa.symm v
  have hk : kappaClock s = v := kappaInverse_clock v
  have hslo : -1 / 2 ≤ s := by
    by_contra hn
    have hm := kappaClock_strictMono (lt_of_not_ge hn)
    rw [hk, kappaClock_minus_half] at hm
    linarith
  have hs : s < -2 / 5 := by
    by_contra hn
    have hm := kappaClock_strictMono.monotone (le_of_not_gt hn)
    have hneg : (-2 / 5 : ℝ) = -(2 / 5) := by ring
    rw [hneg, kappaClock_neg, hk] at hm
    have hgap := kappaClock_inner_gap
    rw [kappaClock_half] at hgap
    nlinarith [normalizerSectorRadius_le_gap, sourceBumpGap_pos]
  let u := v + 1 / 2
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu : |u| < normalizerAxisRadius := by
    rw [abs_of_nonneg hu0]
    dsimp [u]
    linarith [normalizerSectorRadius_le_axis]
  have hN := (normalizerAxisRadius_spec u hu).1
  have harg : -1 / 2 + u = v := by dsimp [u]; ring
  have hclock : 51 / 8 - 11 * u = clockTime clockEpsilon s := by
    have hm := kappaClock_left_mid_clock s hs.le (by linarith)
    rw [hk] at hm
    dsimp [u]
    linarith
  simpa only [harg, hclock] using hN

/-- 고정된 열린 B 방향집합에서는 실제 역 source clock이 N의 B germ 안에 있다. -/
private theorem normalizer_model_fixedBsector (v : ℝ)
    (hv : v ∈ Icc (-1 / 2 : ℝ) (1 / 2)) (hsector : modelDirection v ∈ fixedBsector) :
    normalizer (affinePlane (riTemplate afterTime 0 v)) =
      afterRIII.curve (clockPoint (clockTime clockEpsilon (kappa.symm v))) := by
  have hnot : ¬ (v ∈ Icc (-1 / 2 + normalizerSectorRadius) (1 / 2 - normalizerSectorRadius)) := by
    intro hm
    exact hsector ⟨v, hm, rfl⟩
  by_cases hleft : v < -1 / 2 + normalizerSectorRadius
  · exact normalizer_kappa_left_inner v hv.1 hleft
  · have hright : 1 / 2 - normalizerSectorRadius < v := by
      by_contra hn
      exact hnot ⟨le_of_not_gt hleft, le_of_not_gt hn⟩
    exact normalizer_kappa_right_inner v hright hv.2

/-- 선택한 실제 N과 κ로 정의한 목표 루프. -/
def normalizedLoop (v : ℝ) : Plane :=
  normalizer.symm (afterRIII.curve (clockPoint (clockTime clockEpsilon (kappa.symm v))))

private theorem normalizedLoop_fixedBsector (v : ℝ)
    (hv : v ∈ Icc (-1 / 2 : ℝ) (1 / 2)) (hsector : modelDirection v ∈ fixedBsector) :
    normalizedLoop v = affinePlane (riTemplate afterTime 0 v) := by
  rw [normalizedLoop, ← normalizer_model_fixedBsector v hv hsector,
    normalizer.symm_apply_apply]

private theorem chosen_clockTime_smooth : ContDiff ℝ ∞ (clockTime clockEpsilon) := by
  have h := (clockDiffeomorphAt clockEpsilon clockEpsilon_pos clockEpsilon_le).contDiff
  have heq : (clockDiffeomorphAt clockEpsilon clockEpsilon_pos clockEpsilon_le : ℝ → ℝ) =
      clockTime clockEpsilon := funext (clockDiffeomorphAt_apply clockEpsilon clockEpsilon_pos clockEpsilon_le)
  rw [← heq]
  exact h

private theorem normalizedLoop_smooth : ContDiff ℝ ∞ normalizedLoop :=
  normalizer.symm.contDiff.comp
    (actual_clock_smooth.comp (chosen_clockTime_smooth.comp kappa.symm.contDiff))

private theorem kappaInverse_hasDerivAt (v : ℝ) :
    HasDerivAt (fun u : ℝ => kappa.symm u) (deriv (fun u : ℝ => kappa.symm u) v) v :=
  (kappa.symm.contDiff.differentiable (by simp) v).hasDerivAt

private theorem kappaInverse_deriv_pos (v : ℝ) : 0 < deriv (fun u : ℝ => kappa.symm u) v := by
  have hchain := (kappaClock_hasDerivAt (kappa.symm v)).comp v (kappaInverse_hasDerivAt v)
  have hidentity : HasDerivAt (fun u : ℝ => u)
      (kappaDensity (kappa.symm v) * deriv (fun u : ℝ => kappa.symm u) v) v := by
    convert hchain using 1
    ext u
    exact (kappaInverse_clock u).symm
  have hprod := hidentity.unique (hasDerivAt_id v)
  nlinarith [kappaDensity_pos (kappa.symm v)]

private theorem chosen_clock_half_bounds (v : ℝ) (hv : v ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    clockTime clockEpsilon (kappa.symm v) ∈ Icc (5 / 8 : ℝ) (51 / 8) := by
  have hs := kappaInverse_half_bounds v hv
  have hl := (clockTime_strictAnti clockEpsilon clockEpsilon_pos clockEpsilon_le).antitone hs.2
  have hr := (clockTime_strictAnti clockEpsilon clockEpsilon_pos clockEpsilon_le).antitone hs.1
  rw [(clockTime_anchors clockEpsilon).2] at hl
  rw [(clockTime_anchors clockEpsilon).1] at hr
  exact ⟨hl, hr⟩

/-- 실제 κ 역함수와 감소 clock의 두 부호가 합쳐져 normalized loop는 양의 polar determinant를 갖는다. -/
private theorem normalizedLoop_det_pos (v : ℝ) (hv : v ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    0 < det2 (normalizedLoop v) (deriv normalizedLoop v) := by
  let s := kappa.symm v
  let r := clockTime clockEpsilon s
  let Y : ℝ → Plane := fun z => normalizer.symm (afterRIII.curve (clockPoint z))
  have hY : ContDiff ℝ ∞ Y := normalizer.symm.contDiff.comp actual_clock_smooth
  have hr : r ∈ Icc (5 / 8 : ℝ) (51 / 8) := chosen_clock_half_bounds v hv
  have hdet : det2 (Y r) (deriv Y r) < 0 := normalizer_clock_det_neg r hr
  have hinv := kappaInverse_hasDerivAt v
  have hclock := (clockTime_hasDerivAt clockEpsilon s).comp v hinv
  have hchain := ((hY.differentiable (by simp) r).hasDerivAt).scomp v hclock
  have hvel : deriv normalizedLoop v =
      (-clockDensity clockEpsilon s * deriv (fun u : ℝ => kappa.symm u) v) • deriv Y r :=
    hchain.deriv
  have hscalar : -clockDensity clockEpsilon s * deriv (fun u : ℝ => kappa.symm u) v < 0 :=
    mul_neg_of_neg_of_pos (neg_neg_of_pos (clockDensity_pos clockEpsilon clockEpsilon_pos clockEpsilon_le s))
      (kappaInverse_deriv_pos v)
  rw [hvel]
  have hfactor : det2 (normalizedLoop v)
      ((-clockDensity clockEpsilon s * deriv (fun u : ℝ => kappa.symm u) v) • deriv Y r) =
      (-clockDensity clockEpsilon s * deriv (fun u : ℝ => kappa.symm u) v) * det2 (Y r) (deriv Y r) := by
    simp only [det2, Pi.smul_apply, smul_eq_mul]
    dsimp [normalizedLoop, Y, r, s]
    ring
  rw [hfactor]
  exact mul_pos_of_neg_of_neg hscalar hdet

private theorem normalizedLoop_ne_zero (v : ℝ) (hv : v ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    normalizedLoop v ≠ 0 := by
  intro hz
  have h := normalizedLoop_det_pos v hv
  rw [hz] at h
  simp [det2] at h

private theorem whole_clock_ne_zero (r : ℝ) : afterRIII.curve (clockPoint r) ≠ 0 := by
  intro hz
  have h := whole_curve_gauge_ge_one (clockPoint r)
  rw [hz, radialGauge_zero] at h
  norm_num at h

private def normalizationTotal : (ℝ × Plane) ≃ₜ (ℝ × Plane) :=
  jointNormalizerHomeomorph 1 normalizerTolerance (by norm_num)
    normalizerTolerance_pos normalizerTolerance_joint

private def normalizationFamily (t : ℝ) (p : Plane) : Plane :=
  (normalizationTotal.symm (t, p)).2

private theorem normalizationFamily_joint_smooth :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => normalizationFamily p.1 p.2) :=
  (jointNormalizerHomeomorphInverse_smooth 1 normalizerTolerance (by norm_num)
    normalizerTolerance_pos normalizerTolerance_joint).snd

private theorem normalizationTotal_apply (p : ℝ × Plane) :
    normalizationTotal p = (p.1, p.2 + Real.smoothTransition p.1 •
      normalizerSupportedError (smallNormalizerRadius 1 normalizerTolerance (by norm_num)
        normalizerTolerance_pos) p.2) := by
  apply Prod.ext
  · change p.1 + 0 = p.1
    exact add_zero _
  · rfl

private theorem normalizationFamily_fst (t : ℝ) (p : Plane) :
    (normalizationTotal.symm (t, p)).1 = t :=
  jointNormalizerInverse_fst 1 normalizerTolerance (by norm_num)
    normalizerTolerance_pos normalizerTolerance_joint (t, p)

private theorem normalizationFamily_equation (t : ℝ) (p : Plane) :
    normalizationFamily t p + Real.smoothTransition t •
      normalizerSupportedError (smallNormalizerRadius 1 normalizerTolerance (by norm_num)
        normalizerTolerance_pos) (normalizationFamily t p) = p := by
  have h := congrArg Prod.snd (normalizationTotal.apply_symm_apply (t, p))
  rw [normalizationTotal_apply, normalizationFamily_fst] at h
  exact h

private theorem normalizationFamily_left (t : ℝ) (ht : t ≤ 0) (p : Plane) :
    normalizationFamily t p = p := by
  have h := normalizationFamily_equation t p
  simpa only [Real.smoothTransition.zero_of_nonpos ht, zero_smul, add_zero] using h

private theorem normalizationFamily_right (t : ℝ) (ht : 1 ≤ t) (p : Plane) :
    normalizationFamily t p = normalizer.symm p := by
  apply normalizer.injective
  change normalizer (normalizationFamily t p) = normalizer (normalizer.symm p)
  rw [normalizer.apply_symm_apply, normalizer_apply]
  have h := normalizationFamily_equation t p
  simpa only [Real.smoothTransition.one_of_one_le ht, one_smul, smallNormalizerMap] using h

private theorem normalizationFamily_fixed (t : ℝ) (p : Plane) (hp : normalizer p = p) :
    normalizationFamily t p = p := by
  have he : normalizerSupportedError (smallNormalizerRadius 1 normalizerTolerance (by norm_num)
      normalizerTolerance_pos) p = 0 := by
    rw [normalizer_apply] at hp
    change p + _ = p at hp
    exact add_left_cancel (hp.trans (add_zero p).symm)
  have hm : normalizationTotal (t, p) = (t, p) := by
    rw [normalizationTotal_apply, he, smul_zero, add_zero]
  have h := congrArg Prod.snd (normalizationTotal.symm_apply_apply (t, p))
  rw [hm] at h
  exact h

private theorem normalizationFamily_origin (t : ℝ) : normalizationFamily t (0 : Plane) = 0 :=
  normalizationFamily_fixed t 0 normalizer_origin

private theorem normalizationFamily_center (t : ℝ) : normalizationFamily t crossingCenter = crossingCenter :=
  normalizationFamily_fixed t crossingCenter normalizer_center

private theorem normalizationFamily_nonzero (t : ℝ) (p : Plane) (hp : p ≠ 0) :
    normalizationFamily t p ≠ 0 := by
  intro hz
  have h := normalizationFamily_equation t p
  rw [hz] at h
  have he : normalizerSupportedError (smallNormalizerRadius 1 normalizerTolerance (by norm_num)
      normalizerTolerance_pos) 0 = 0 := by
    have hn := normalizer_origin
    rw [normalizer_apply] at hn
    simpa only [smallNormalizerMap, zero_add] using hn
  rw [he, smul_zero, zero_add] at h
  exact hp h.symm

private def normalizedLoopFamily (p : ℝ × ℝ) : Plane :=
  normalizationFamily p.1 (afterRIII.curve (clockPoint (clockTime clockEpsilon (kappa.symm p.2))))

private theorem normalizedLoopFamily_smooth : ContDiff ℝ ∞ normalizedLoopFamily :=
  normalizationFamily_joint_smooth.comp
    (contDiff_fst.prodMk ((actual_clock_smooth.comp
      (chosen_clockTime_smooth.comp kappa.symm.contDiff)).comp contDiff_snd))

private theorem normalizedLoopFamily_nonzero (p : ℝ × ℝ) : normalizedLoopFamily p ≠ 0 :=
  normalizationFamily_nonzero p.1 _ (whole_clock_ne_zero _)

private theorem normalizedLoopFamily_initial (v : ℝ) :
    normalizedLoopFamily (0, v) = afterRIII.curve (clockPoint (clockTime clockEpsilon (kappa.symm v))) :=
  normalizationFamily_left 0 le_rfl _

private theorem normalizedLoopFamily_final (v : ℝ) : normalizedLoopFamily (1, v) = normalizedLoop v :=
  normalizationFamily_right 1 le_rfl _

private theorem kappaInverse_minus_half : kappa.symm (-1 / 2) = -1 / 2 := by
  apply kappaClock_strictMono.injective
  rw [kappaInverse_clock, kappaClock_minus_half]

private theorem kappaInverse_plus_half : kappa.symm (1 / 2) = 1 / 2 := by
  apply kappaClock_strictMono.injective
  rw [kappaInverse_clock, kappaClock_half]

private theorem actual_clock_B1 : afterRIII.curve (clockPoint (5 / 8)) = crossingCenter := by
  have h := (normalizerAxisRadius_spec 0 (by simpa using normalizerAxisRadius_pos)).2
  simpa only [add_zero, mul_zero, sub_zero, affineModel_plus_anchor, normalizer_center] using h.symm

private theorem actual_clock_B2 : afterRIII.curve (clockPoint (51 / 8)) = crossingCenter := by
  have h := (normalizerAxisRadius_spec 0 (by simpa using normalizerAxisRadius_pos)).1
  simpa only [add_zero, mul_zero, sub_zero, affineModel_minus_anchor, normalizer_center] using h.symm

private theorem normalizedLoopFamily_minus_anchor (t : ℝ) : normalizedLoopFamily (t, -1 / 2) = crossingCenter := by
  simp only [normalizedLoopFamily, kappaInverse_minus_half, (clockTime_anchors clockEpsilon).1,
    actual_clock_B2, normalizationFamily_center]

private theorem normalizedLoopFamily_plus_anchor (t : ℝ) : normalizedLoopFamily (t, 1 / 2) = crossingCenter := by
  simp only [normalizedLoopFamily, kappaInverse_plus_half, (clockTime_anchors clockEpsilon).2,
    actual_clock_B1, normalizationFamily_center]

private theorem crossingCenter_direction : planeDirection crossingCenter = Circle.exp Real.pi := by
  simpa only [modelDirection, affineModel_minus_anchor] using modelDirection_minus_anchor

private theorem circle_exp_minus_pi : Circle.exp (-Real.pi) = Circle.exp Real.pi :=
  Circle.exp_eq_exp.mpr ⟨-1, by norm_num; ring⟩

private def normalizedDirectionFamily : ℝ × ℝ → Circle :=
  fun p => planeDirection (normalizedLoopFamily p)

private theorem normalizedDirectionFamily_continuous : Continuous normalizedDirectionFamily := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact (planeDirection_continuousAt _ (normalizedLoopFamily_nonzero p)).comp
    (f := normalizedLoopFamily) normalizedLoopFamily_smooth.continuous.continuousAt

/-- 실제 N 역운동과 원점을 피하는 실제 전체 곡선에서 covering lift를 선택한다. -/
private theorem exists_normalizedAngleFamily : ∃ A : C(ℝ × ℝ, ℝ),
    A (0, -1 / 2) = -Real.pi ∧ ∀ p, Circle.exp (A p) = normalizedDirectionFamily p := by
  let f : C(ℝ × ℝ, Circle) := ⟨normalizedDirectionFamily, normalizedDirectionFamily_continuous⟩
  have hbase : Circle.exp (-Real.pi) = f (0, -1 / 2) := by
    change Circle.exp (-Real.pi) = planeDirection (normalizedLoopFamily (0, -1 / 2))
    rw [normalizedLoopFamily_minus_anchor, crossingCenter_direction, circle_exp_minus_pi]
  obtain ⟨A, hA, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f
    (0, -1 / 2) (-Real.pi) hbase
  refine ⟨A, hA.1, ?_⟩
  intro p
  exact congr_fun hA.2 p

private def normalizedAngleFamily : C(ℝ × ℝ, ℝ) := exists_normalizedAngleFamily.choose

private theorem normalizedAngleFamily_base : normalizedAngleFamily (0, -1 / 2) = -Real.pi :=
  exists_normalizedAngleFamily.choose_spec.1

private theorem normalizedAngleFamily_exp (p : ℝ × ℝ) :
    Circle.exp (normalizedAngleFamily p) = normalizedDirectionFamily p :=
  exists_normalizedAngleFamily.choose_spec.2 p

private theorem normalizedAngleFamily_initial (v : ℝ) (hv : v ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    normalizedAngleFamily (0, v) = loopAngleClock (clockTime clockEpsilon (kappa.symm v)) := by
  let J := Icc (-1 / 2 : ℝ) (1 / 2)
  have : PreconnectedSpace J := Subtype.preconnectedSpace isPreconnected_Icc
  let A : J → ℝ := fun u => normalizedAngleFamily (0, u.val)
  let B : J → ℝ := fun u => loopAngleClock (clockTime clockEpsilon (kappa.symm u.val))
  have hA : Continuous A := normalizedAngleFamily.continuous.comp
    (continuous_const.prodMk continuous_subtype_val)
  have hB : Continuous B := by
    exact loopAngleClock_continuousOn.comp_continuous
      ((chosen_clockTime_smooth.continuous.comp kappa.symm.contDiff.continuous).comp
        continuous_subtype_val) (fun u => chosen_clock_half_bounds u.val u.property)
  have hexp : Circle.exp ∘ A = Circle.exp ∘ B := by
    funext u
    rw [Function.comp_apply, normalizedAngleFamily_exp]
    change planeDirection (normalizedLoopFamily (0, u.val)) =
      Circle.exp (loopAngleClock (clockTime clockEpsilon (kappa.symm u.val)))
    rw [normalizedLoopFamily_initial]
    exact actual_loop_direction ⟨_, chosen_clock_half_bounds u.val u.property⟩
  let a : J := ⟨-1 / 2, by constructor <;> norm_num⟩
  have hbase : A a = B a := by
    change normalizedAngleFamily (0, -1 / 2) = _
    rw [normalizedAngleFamily_base]
    change -Real.pi = loopAngleClock (clockTime clockEpsilon (kappa.symm (-1 / 2)))
    rw [kappaInverse_minus_half, (clockTime_anchors clockEpsilon).1, loopAngleClock_B2]
  have heq := Circle.isCoveringMap_exp.eq_of_comp_eq hA hB hexp a hbase
  exact congr_fun heq ⟨v, hv⟩

private theorem normalizedAngleFamily_minus_anchor (t : ℝ) : normalizedAngleFamily (t, -1 / 2) = -Real.pi := by
  let A : ℝ → ℝ := fun u => normalizedAngleFamily (u, -1 / 2)
  have hA : Continuous A := normalizedAngleFamily.continuous.comp (continuous_id.prodMk continuous_const)
  have hexp : Circle.exp ∘ A = Circle.exp ∘ (fun _ : ℝ => -Real.pi) := by
    funext u
    rw [Function.comp_apply, normalizedAngleFamily_exp]
    change planeDirection (normalizedLoopFamily (u, -1 / 2)) = Circle.exp (-Real.pi)
    rw [normalizedLoopFamily_minus_anchor, crossingCenter_direction, circle_exp_minus_pi]
  have heq := Circle.isCoveringMap_exp.eq_of_comp_eq hA continuous_const hexp 0 normalizedAngleFamily_base
  exact congr_fun heq t

private theorem normalizedAngleFamily_plus_anchor (t : ℝ) : normalizedAngleFamily (t, 1 / 2) = Real.pi := by
  let A : ℝ → ℝ := fun u => normalizedAngleFamily (u, 1 / 2)
  have hA : Continuous A := normalizedAngleFamily.continuous.comp (continuous_id.prodMk continuous_const)
  have hexp : Circle.exp ∘ A = Circle.exp ∘ (fun _ : ℝ => Real.pi) := by
    funext u
    rw [Function.comp_apply, normalizedAngleFamily_exp]
    change planeDirection (normalizedLoopFamily (u, 1 / 2)) = Circle.exp Real.pi
    rw [normalizedLoopFamily_plus_anchor, crossingCenter_direction]
  have hbase : A 0 = Real.pi := by
    rw [show A 0 = normalizedAngleFamily (0, 1 / 2) from rfl,
      normalizedAngleFamily_initial (1 / 2) (by constructor <;> norm_num),
      kappaInverse_plus_half, (clockTime_anchors clockEpsilon).2, loopAngleClock_B1]
  have heq := Circle.isCoveringMap_exp.eq_of_comp_eq hA continuous_const hexp 0 hbase
  exact congr_fun heq t

private def normalizedAngleClock (v : ℝ) : ℝ := normalizedAngleFamily (1, v)

private theorem normalizedAngleClock_continuous : Continuous normalizedAngleClock :=
  normalizedAngleFamily.continuous.comp (continuous_const.prodMk continuous_id)

private theorem normalizedAngleClock_exp (v : ℝ) :
    Circle.exp (normalizedAngleClock v) = planeDirection (normalizedLoop v) := by
  have h := normalizedAngleFamily_exp (1, v)
  simpa only [normalizedAngleClock, normalizedDirectionFamily, normalizedLoopFamily_final] using h

private theorem normalizedAngleClock_anchors :
    normalizedAngleClock (-1 / 2) = -Real.pi ∧ normalizedAngleClock (1 / 2) = Real.pi :=
  ⟨normalizedAngleFamily_minus_anchor 1, normalizedAngleFamily_plus_anchor 1⟩

private def angleRotation (a : ℝ) (p : Plane) : Plane :=
  ![Real.cos a * p 0 + Real.sin a * p 1, -Real.sin a * p 0 + Real.cos a * p 1]

private theorem angleRotation_smooth (a : ℝ) : ContDiff ℝ ∞ (angleRotation a) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun p : Plane => Real.cos a * p 0 + Real.sin a * p 1)
    fun_prop
  · change ContDiff ℝ ∞ (fun p : Plane => -Real.sin a * p 0 + Real.cos a * p 1)
    fun_prop

private theorem angleRotation_polar (a R θ : ℝ) :
    angleRotation a (polarPoint R θ) = polarPoint R (θ - a) := by
  ext i
  fin_cases i <;> simp [angleRotation, polarPoint, Real.cos_sub, Real.sin_sub] <;> ring

private theorem angleRotation_det (a : ℝ) (p v : Plane) :
    det2 (angleRotation a p) (angleRotation a v) = det2 p v := by
  calc
    _ = (Real.cos a ^ 2 + Real.sin a ^ 2) * det2 p v := by
      change (Real.cos a * p 0 + Real.sin a * p 1) * (-Real.sin a * v 0 + Real.cos a * v 1) -
        (-Real.sin a * p 0 + Real.cos a * p 1) * (Real.cos a * v 0 + Real.sin a * v 1) =
        (Real.cos a ^ 2 + Real.sin a ^ 2) * (p 0 * v 1 - p 1 * v 0)
      ring
    _ = _ := by rw [Real.cos_sq_add_sin_sq]; simp

private theorem angleRotation_square (a : ℝ) (p : Plane) :
    euclideanSquare (angleRotation a p) = euclideanSquare p := by
  calc
    _ = (Real.cos a ^ 2 + Real.sin a ^ 2) * euclideanSquare p := by
      change (Real.cos a * p 0 + Real.sin a * p 1) ^ 2 +
        (-Real.sin a * p 0 + Real.cos a * p 1) ^ 2 =
        (Real.cos a ^ 2 + Real.sin a ^ 2) * (p 0 ^ 2 + p 1 ^ 2)
      ring
    _ = _ := by rw [Real.cos_sq_add_sin_sq]; simp

private theorem plane_polar_lift (p : Plane) (θ : ℝ) (hθ : Circle.exp θ = planeDirection p) :
    p = polarPoint (planeLength p) θ :=
  (plane_polar_arg p).trans (polarPoint_eq_of_exp_eq _ _ _ hθ.symm)

private theorem angleRotation_lift_axis (p : Plane) (θ : ℝ)
    (hθ : Circle.exp θ = planeDirection p) : (angleRotation θ p) 0 = planeLength p := by
  conv_lhs => rw [plane_polar_lift p θ hθ, angleRotation_polar]
  simp [polarPoint]

private theorem angle_lift_arctan_formula (p : Plane) (θ a : ℝ)
    (hp : p ≠ 0) (hθ : Circle.exp θ = planeDirection p)
    (hl : -(Real.pi / 2) < θ - a) (hr : θ - a < Real.pi / 2) :
    θ = a + Real.arctan ((angleRotation a p) 1 / (angleRotation a p) 0) := by
  have hR := planeLength_pos p hp
  have hratio : (angleRotation a p) 1 / (angleRotation a p) 0 = Real.tan (θ - a) := by
    rw [plane_polar_lift p θ hθ, angleRotation_polar]
    change (planeLength p * Real.sin (θ - a)) / (planeLength p * Real.cos (θ - a)) = _
    rw [mul_div_mul_left _ _ hR.ne', Real.tan_eq_sin_div_cos]
  rw [hratio, Real.arctan_tan hl hr]
  ring

private theorem continuous_angle_local_formula (γ : ℝ → Plane) (θ : ℝ → ℝ)
    (hθ : Continuous θ) (hne : ∀ s, γ s ≠ 0)
    (hexp : ∀ s, Circle.exp (θ s) = planeDirection (γ s)) (s : ℝ) :
    θ =ᶠ[𝓝 s] (fun u => θ s + Real.arctan ((angleRotation (θ s) (γ u)) 1 /
      (angleRotation (θ s) (γ u)) 0)) := by
  have hc : ContinuousAt (fun u => θ u - θ s) s := hθ.continuousAt.sub continuousAt_const
  have hmem : Ioo (-(Real.pi / 2)) (Real.pi / 2) ∈ 𝓝 (θ s - θ s) := by
    rw [sub_self]
    exact Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  filter_upwards [hc.eventually hmem] with u hu
  exact angle_lift_arctan_formula (γ u) (θ u) (θ s) (hne u) (hexp u) hu.1 hu.2

/-- 연속 covering lift의 C∞는 실제 회전 좌표의 arctan 식으로 공급한다. -/
private theorem continuous_angle_lift_smooth (γ : ℝ → Plane) (θ : ℝ → ℝ)
    (hγ : ContDiff ℝ ∞ γ) (hθ : Continuous θ) (hne : ∀ s, γ s ≠ 0)
    (hexp : ∀ s, Circle.exp (θ s) = planeDirection (γ s)) : ContDiff ℝ ∞ θ := by
  apply contDiff_iff_contDiffAt.mpr
  intro s
  have hrot := (angleRotation_smooth (θ s)).comp hγ
  have hx : (angleRotation (θ s) (γ s)) 0 ≠ 0 := by
    rw [angleRotation_lift_axis _ _ (hexp s)]
    exact (planeLength_pos _ (hne s)).ne'
  have hratio := ((contDiff_pi.mp hrot 1).contDiffAt).div
    ((contDiff_pi.mp hrot 0).contDiffAt) hx
  have hformula : ContDiffAt ℝ ∞ (fun u => θ s + Real.arctan ((angleRotation (θ s) (γ u)) 1 /
      (angleRotation (θ s) (γ u)) 0)) s := contDiffAt_const.add hratio.arctan
  exact hformula.congr_of_eventuallyEq (continuous_angle_local_formula γ θ hθ hne hexp s)

private theorem angleRotation_hasDerivAt (a : ℝ) {γ : ℝ → Plane} {v : Plane} {s : ℝ}
    (hγ : HasDerivAt γ v s) : HasDerivAt (fun u => angleRotation a (γ u)) (angleRotation a v) s := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact ((hasDerivAt_pi.mp hγ 0).const_mul (Real.cos a)).add
      ((hasDerivAt_pi.mp hγ 1).const_mul (Real.sin a))
  · exact ((hasDerivAt_pi.mp hγ 0).const_mul (-Real.sin a)).add
      ((hasDerivAt_pi.mp hγ 1).const_mul (Real.cos a))

private theorem continuous_angle_lift_hasDerivAt {γ : ℝ → Plane} {θ : ℝ → ℝ} {v : Plane} {s : ℝ}
    (hγ : HasDerivAt γ v s) (hθ : Continuous θ) (hne : ∀ u, γ u ≠ 0)
    (hexp : ∀ u, Circle.exp (θ u) = planeDirection (γ u)) :
    HasDerivAt θ (det2 (γ s) v / euclideanSquare (γ s)) s := by
  have hx : (angleRotation (θ s) (γ s)) 0 ≠ 0 := by
    rw [angleRotation_lift_axis _ _ (hexp s)]
    exact (planeLength_pos _ (hne s)).ne'
  have hrot := angleRotation_hasDerivAt (θ s) hγ
  have hatan := (atan_yx_hasDerivAt hrot hx).const_add (θ s)
  have hlift := hatan.congr_of_eventuallyEq (continuous_angle_local_formula γ θ hθ hne hexp s)
  simpa only [angleRotation_det, angleRotation_square] using hlift

private theorem normalizedLoop_whole_nonzero (v : ℝ) : normalizedLoop v ≠ 0 := by
  rw [← normalizedLoopFamily_final]
  exact normalizedLoopFamily_nonzero _

private theorem normalizedAngleClock_smooth : ContDiff ℝ ∞ normalizedAngleClock :=
  continuous_angle_lift_smooth normalizedLoop normalizedAngleClock normalizedLoop_smooth
    normalizedAngleClock_continuous normalizedLoop_whole_nonzero normalizedAngleClock_exp

private theorem normalizedAngleClock_hasDerivAt (v : ℝ) :
    HasDerivAt normalizedAngleClock
      (det2 (normalizedLoop v) (deriv normalizedLoop v) / euclideanSquare (normalizedLoop v)) v :=
  continuous_angle_lift_hasDerivAt
    (normalizedLoop_smooth.differentiable (by simp) v).hasDerivAt normalizedAngleClock_continuous
    normalizedLoop_whole_nonzero normalizedAngleClock_exp

private theorem normalizedAngleClock_deriv_pos (v : ℝ) (hv : v ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    0 < deriv normalizedAngleClock v := by
  rw [(normalizedAngleClock_hasDerivAt v).deriv]
  exact div_pos (normalizedLoop_det_pos v hv) (euclideanSquare_pos _ (normalizedLoop_whole_nonzero v))

private theorem normalizedAngleClock_strictMonoOn : StrictMonoOn normalizedAngleClock (Icc (-1 / 2 : ℝ) (1 / 2)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) normalizedAngleClock_continuous.continuousOn
    (fun v hv => normalizedAngleClock_deriv_pos v (interior_subset hv))

private theorem normalizedAngleClock_image :
    normalizedAngleClock '' Icc (-1 / 2 : ℝ) (1 / 2) = Icc (-Real.pi) Real.pi := by
  have h := normalizedAngleClock_continuous.continuousOn.image_Icc_of_monotoneOn
    (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2) normalizedAngleClock_strictMonoOn.monotoneOn
  simpa only [normalizedAngleClock_anchors.1, normalizedAngleClock_anchors.2] using h

private theorem modelDirection_zero : modelDirection 0 = Circle.exp 0 := by
  have hp : affinePlane (riTemplate afterTime 0 0) = polarPoint (11 / 4) 0 := by
    rw [affineAfter_core_value 0 (by norm_num)]
    ext i
    fin_cases i <;> norm_num [polarPoint]
  rw [modelDirection, hp]
  exact planeDirection_polarPoint _ _ (by norm_num)

private theorem exists_modelAngleClock : ∃ A : C(ℝ, ℝ),
    A 0 = 0 ∧ ∀ v, Circle.exp (A v) = modelDirection v := by
  let f : C(ℝ, Circle) := ⟨modelDirection, modelDirection_continuous⟩
  obtain ⟨A, hA, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0 0 modelDirection_zero.symm
  exact ⟨A, hA.1, fun v => congr_fun hA.2 v⟩

private def modelAngleClock : C(ℝ, ℝ) := exists_modelAngleClock.choose

private theorem modelAngleClock_zero : modelAngleClock 0 = 0 := exists_modelAngleClock.choose_spec.1

private theorem modelAngleClock_exp (v : ℝ) : Circle.exp (modelAngleClock v) = modelDirection v :=
  exists_modelAngleClock.choose_spec.2 v

private theorem modelAngleClock_smooth : ContDiff ℝ ∞ (modelAngleClock : ℝ → ℝ) :=
  continuous_angle_lift_smooth _ _ affineAfter_smooth modelAngleClock.continuous
    affine_origin_not_after_graph modelAngleClock_exp

/-- 모델의 닫힌 half interval에서는 실제 열린 core germ으로 native derivative를 공급한다. -/
private theorem affineAfter_half_hasDerivAt (s : ℝ) (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    HasDerivAt (fun u : ℝ => affinePlane (riTemplate afterTime 0 u))
      (![-44 * s, -176 * Real.pi * (3 * s ^ 2 - 1 / 4)] : Plane) s := by
  let P : ℝ → Plane := fun u => ![11 / 4 - 22 * u ^ 2, -176 * Real.pi * (u ^ 3 - u / 4)]
  have hP : HasDerivAt P (![-44 * s, -176 * Real.pi * (3 * s ^ 2 - 1 / 4)] : Plane) s := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · change HasDerivAt (fun u : ℝ => 11 / 4 - 22 * u ^ 2) (-44 * s) s
      convert (hasDerivAt_const s (11 / 4 : ℝ)).sub (((hasDerivAt_id s).pow 2).const_mul 22) using 1
      · funext u
        simp only [Pi.sub_apply, Pi.pow_apply, id_eq]
      · norm_num [id_eq]
        ring
    · change HasDerivAt (fun u : ℝ => -176 * Real.pi * (u ^ 3 - u / 4))
        (-176 * Real.pi * (3 * s ^ 2 - 1 / 4)) s
      convert (((hasDerivAt_id s).pow 3).sub ((hasDerivAt_id s).div_const 4)).const_mul (-176 * Real.pi)
        using 1
      · funext u
        simp only [Pi.sub_apply, Pi.pow_apply, id_eq]
      · norm_num [id_eq]
  have hlocal : (fun u : ℝ => affinePlane (riTemplate afterTime 0 u)) =ᶠ[𝓝 s] P := by
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < s by linarith [hs.1])
      (show s < (1 : ℝ) by linarith [hs.2])] with u hu
    exact affineAfter_core_value u (by rw [abs_le]; constructor <;> linarith [hu.1, hu.2])
  exact hP.congr_of_eventuallyEq hlocal

private theorem affineAfter_half_det_pos (s : ℝ) (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    0 < det2 (affinePlane (riTemplate afterTime 0 s))
      (deriv (fun u : ℝ => affinePlane (riTemplate afterTime 0 u)) s) := by
  rw [(affineAfter_half_hasDerivAt s hs).deriv,
    affineAfter_core_value s (by rw [abs_le]; constructor <;> linarith [hs.1, hs.2])]
  have hformula : det2 (![11 / 4 - 22 * s ^ 2, -176 * Real.pi * (s ^ 3 - s / 4)] : Plane)
      (![-44 * s, -176 * Real.pi * (3 * s ^ 2 - 1 / 4)] : Plane) =
      176 * Real.pi * (22 * (s ^ 2 - 1 / 16) ^ 2 + 77 / 128) := by
    change (11 / 4 - 22 * s ^ 2) * (-176 * Real.pi * (3 * s ^ 2 - 1 / 4)) -
      (-176 * Real.pi * (s ^ 3 - s / 4)) * (-44 * s) = _
    ring
  rw [hformula]
  exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (by nlinarith [sq_nonneg (s ^ 2 - 1 / 16)])

private theorem modelAngleClock_hasDerivAt (s : ℝ) :
    HasDerivAt (modelAngleClock : ℝ → ℝ)
      (det2 (affinePlane (riTemplate afterTime 0 s))
        (deriv (fun u : ℝ => affinePlane (riTemplate afterTime 0 u)) s) /
        euclideanSquare (affinePlane (riTemplate afterTime 0 s))) s :=
  continuous_angle_lift_hasDerivAt (affineAfter_smooth.differentiable (by simp) s).hasDerivAt
    modelAngleClock.continuous affine_origin_not_after_graph modelAngleClock_exp

private theorem modelAngleClock_deriv_pos (s : ℝ) (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    0 < deriv (modelAngleClock : ℝ → ℝ) s := by
  rw [(modelAngleClock_hasDerivAt s).deriv]
  exact div_pos (affineAfter_half_det_pos s hs) (euclideanSquare_pos _ (affine_origin_not_after_graph s))

private theorem modelAngleClock_strictMonoOn :
    StrictMonoOn (modelAngleClock : ℝ → ℝ) (Icc (-1 / 2 : ℝ) (1 / 2)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) modelAngleClock.continuous.continuousOn
    (fun s hs => modelAngleClock_deriv_pos s (interior_subset hs))

private theorem modelAngleClock_minus_anchor : modelAngleClock (-1 / 2) = -Real.pi := by
  have hneg : modelAngleClock (-1 / 2) < 0 := by
    have h := modelAngleClock_strictMonoOn (by constructor <;> norm_num)
      (by constructor <;> norm_num) (by norm_num : (-1 / 2 : ℝ) < 0)
    simpa only [modelAngleClock_zero] using h
  have hlo : -Real.pi ≤ modelAngleClock (-1 / 2) := by
    by_contra hn
    have hl := lt_of_not_ge hn
    have him := intermediate_value_Icc (by norm_num : (-1 / 2 : ℝ) ≤ 0)
      modelAngleClock.continuous.continuousOn
    have hmem : -Real.pi ∈ Icc (modelAngleClock (-1 / 2)) (modelAngleClock 0) := by
      rw [modelAngleClock_zero]
      exact ⟨hl.le, (neg_neg_of_pos Real.pi_pos).le⟩
    obtain ⟨s, hs, hval⟩ := him hmem
    have hsfull : s ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨hs.1, hs.2.trans (by norm_num)⟩
    have hdir : modelDirection s = Circle.exp Real.pi := by
      rw [← modelAngleClock_exp s, hval, circle_exp_minus_pi]
    rcases modelDirection_negative_fibres s hsfull hdir with h | h
    · rw [h] at hval
      linarith
    · rw [h] at hs
      norm_num at hs
  by_contra hn
  have hlt : -Real.pi < modelAngleClock (-1 / 2) := lt_of_le_of_ne hlo (Ne.symm hn)
  have hexp : Circle.exp (modelAngleClock (-1 / 2)) = Circle.exp Real.pi :=
    (modelAngleClock_exp _).trans modelDirection_minus_anchor
  have ha := congrArg (fun z : Circle => Complex.arg (z : ℂ)) hexp
  rw [Circle.arg_exp hlt (hneg.le.trans Real.pi_pos.le),
    Circle.arg_exp (by linarith [Real.pi_pos]) le_rfl] at ha
  linarith [Real.pi_pos]

private theorem modelAngleClock_plus_anchor : modelAngleClock (1 / 2) = Real.pi := by
  have hpos : 0 < modelAngleClock (1 / 2) := by
    have h := modelAngleClock_strictMonoOn (by constructor <;> norm_num)
      (by constructor <;> norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
    simpa only [modelAngleClock_zero] using h
  have hhi : modelAngleClock (1 / 2) ≤ Real.pi := by
    by_contra hn
    have hh := lt_of_not_ge hn
    have him := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
      modelAngleClock.continuous.continuousOn
    have hmem : Real.pi ∈ Icc (modelAngleClock 0) (modelAngleClock (1 / 2)) := by
      rw [modelAngleClock_zero]
      exact ⟨Real.pi_pos.le, hh.le⟩
    obtain ⟨s, hs, hval⟩ := him hmem
    have hsfull : s ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨(by norm_num : (-1 / 2 : ℝ) ≤ 0).trans hs.1, hs.2⟩
    have hdir : modelDirection s = Circle.exp Real.pi := by rw [← modelAngleClock_exp s, hval]
    rcases modelDirection_negative_fibres s hsfull hdir with h | h
    · rw [h] at hs
      norm_num at hs
    · rw [h] at hval
      linarith
  have hexp : Circle.exp (modelAngleClock (1 / 2)) = Circle.exp Real.pi :=
    (modelAngleClock_exp _).trans modelDirection_plus_anchor
  have ha := congrArg (fun z : Circle => Complex.arg (z : ℂ)) hexp
  rw [Circle.arg_exp (by linarith [Real.pi_pos]) hhi,
    Circle.arg_exp (by linarith [Real.pi_pos]) le_rfl] at ha
  exact ha

private theorem modelAngleClock_image :
    modelAngleClock '' Icc (-1 / 2 : ℝ) (1 / 2) = Icc (-Real.pi) Real.pi := by
  have h := modelAngleClock.continuous.continuousOn.image_Icc_of_monotoneOn
    (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2) modelAngleClock_strictMonoOn.monotoneOn
  simpa only [modelAngleClock_minus_anchor, modelAngleClock_plus_anchor] using h

private theorem modelDirection_surjective_half (z : Circle) :
    ∃ s ∈ Icc (-1 / 2 : ℝ) (1 / 2), modelDirection s = z := by
  obtain ⟨θ, hθ, he⟩ := Circle.surjOn_exp_neg_pi_pi (Set.mem_univ z)
  have hmem : θ ∈ modelAngleClock '' Icc (-1 / 2 : ℝ) (1 / 2) := by
    rw [modelAngleClock_image]
    exact ⟨hθ.1.le, hθ.2⟩
  obtain ⟨s, hs, hval⟩ := hmem
  refine ⟨s, hs, ?_⟩
  rw [← modelAngleClock_exp s, hval, he]

private def polarSourceRadius : ℝ := min (normalizerSectorRadius / 2) ((19 / 44) * clockEpsilon)

private theorem polarSourceRadius_pos : 0 < polarSourceRadius :=
  lt_min (div_pos normalizerSectorRadius_pos (by norm_num))
    (mul_pos (by norm_num) clockEpsilon_pos)

private theorem polarSourceRadius_le_inner : polarSourceRadius ≤ normalizerSectorRadius / 2 := min_le_left _ _
private theorem polarSourceRadius_le_outer : polarSourceRadius ≤ (19 / 44) * clockEpsilon := min_le_right _ _

private theorem normalizedLoop_model_right_near (v : ℝ) (hv : |v - 1 / 2| < polarSourceRadius) :
    normalizedLoop v = affinePlane (riTemplate afterTime 0 v) := by
  have hb := abs_lt.mp hv
  by_cases hhalf : v ≤ 1 / 2
  · have hinner : 1 / 2 - normalizerSectorRadius < v := by
      linarith [polarSourceRadius_le_inner, normalizerSectorRadius_pos]
    rw [normalizedLoop, ← normalizer_kappa_right_inner v hinner hhalf, normalizer.symm_apply_apply]
  · have hslo : 1 / 2 ≤ kappa.symm v := by
      by_contra hn
      have hm := kappaClock_strictMono (lt_of_not_ge hn)
      rw [kappaInverse_clock, kappaClock_half] at hm
      exact hhalf hm.le
    have hs10 : kappa.symm v ≤ 10 := by
      by_contra hn
      have hm := kappaClock_strictMono (lt_of_not_ge hn)
      rw [kappaInverse_clock, kappaClock_right_collar 10 (by norm_num) le_rfl] at hm
      nlinarith [polarSourceRadius_le_outer, clockEpsilon_pos]
    have hN := normalizer_kappa_right_collar (kappa.symm v) hslo hs10
    rw [kappaInverse_clock] at hN
    rw [normalizedLoop, ← hN, normalizer.symm_apply_apply]

private theorem normalizedLoop_model_left_near (v : ℝ) (hv : |v + 1 / 2| < polarSourceRadius) :
    normalizedLoop v = affinePlane (riTemplate afterTime 0 v) := by
  have hb := abs_lt.mp hv
  by_cases hhalf : -1 / 2 ≤ v
  · have hinner : v < -1 / 2 + normalizerSectorRadius := by
      linarith [polarSourceRadius_le_inner, normalizerSectorRadius_pos]
    rw [normalizedLoop, ← normalizer_kappa_left_inner v hhalf hinner, normalizer.symm_apply_apply]
  · have hshi : kappa.symm v ≤ -1 / 2 := by
      by_contra hn
      have hm := kappaClock_strictMono (lt_of_not_ge hn)
      rw [kappaInverse_clock, kappaClock_minus_half] at hm
      exact hhalf hm.le
    have hs10 : -10 ≤ kappa.symm v := by
      by_contra hn
      have hm := kappaClock_strictMono (lt_of_not_ge hn)
      rw [kappaInverse_clock, kappaClock_left_collar (-10) (by norm_num) le_rfl] at hm
      nlinarith [polarSourceRadius_le_outer, clockEpsilon_pos]
    have hN := normalizer_kappa_left_collar (kappa.symm v) hshi hs10
    rw [kappaInverse_clock] at hN
    rw [normalizedLoop, ← hN, normalizer.symm_apply_apply]

private theorem normalizedLoop_model_right_germ :
    normalizedLoop =ᶠ[𝓝 (1 / 2 : ℝ)] (fun v => affinePlane (riTemplate afterTime 0 v)) := by
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨polarSourceRadius, polarSourceRadius_pos, ?_⟩
  intro v hv
  exact normalizedLoop_model_right_near v (by simpa only [Real.dist_eq] using hv)

private theorem normalizedLoop_model_left_germ :
    normalizedLoop =ᶠ[𝓝 (-1 / 2 : ℝ)] (fun v => affinePlane (riTemplate afterTime 0 v)) := by
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨polarSourceRadius, polarSourceRadius_pos, ?_⟩
  intro v hv
  apply normalizedLoop_model_left_near v
  simpa only [Real.dist_eq, neg_div, sub_neg_eq_add] using hv

/-- 같은 실제 곡선 germ과 같은 anchor를 가진 두 continuous covering lifts의 실제 germ동치. -/
private theorem angle_lifts_same_germ (γ δ : ℝ → Plane) (A B : ℝ → ℝ) (a : ℝ)
    (hA : Continuous A) (hB : Continuous B) (hγδ : γ =ᶠ[𝓝 a] δ)
    (hAe : ∀ u, Circle.exp (A u) = planeDirection (γ u))
    (hBe : ∀ u, Circle.exp (B u) = planeDirection (δ u)) (hab : A a = B a) : A =ᶠ[𝓝 a] B := by
  obtain ⟨r, hr, hlocal⟩ := Metric.eventually_nhds_iff.mp hγδ
  let J := Ioo (a - r) (a + r)
  have : PreconnectedSpace J := Subtype.preconnectedSpace isPreconnected_Ioo
  let f : J → ℝ := fun u => A u.val
  let g : J → ℝ := fun u => B u.val
  have hf : Continuous f := hA.comp continuous_subtype_val
  have hg : Continuous g := hB.comp continuous_subtype_val
  have hexp : Circle.exp ∘ f = Circle.exp ∘ g := by
    funext u
    change Circle.exp (A u.val) = Circle.exp (B u.val)
    have hd : dist u.val a < r := by
      rw [Real.dist_eq]
      apply abs_lt.mpr
      constructor <;> linarith [u.property.1, u.property.2]
    rw [hAe, hBe, hlocal hd]
  let a₀ : J := ⟨a, by constructor <;> linarith⟩
  have heq := Circle.isCoveringMap_exp.eq_of_comp_eq hf hg hexp a₀ hab
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨r, hr, ?_⟩
  intro u hu
  have hb := abs_lt.mp (show |u - a| < r by simpa only [Real.dist_eq] using hu)
  exact congr_fun heq ⟨u, by constructor <;> linarith⟩

private theorem normalizedAngle_model_right_germ :
    normalizedAngleClock =ᶠ[𝓝 (1 / 2 : ℝ)] (modelAngleClock : ℝ → ℝ) :=
  angle_lifts_same_germ normalizedLoop (fun v => affinePlane (riTemplate afterTime 0 v))
    normalizedAngleClock modelAngleClock (1 / 2) normalizedAngleClock_continuous
    modelAngleClock.continuous normalizedLoop_model_right_germ normalizedAngleClock_exp modelAngleClock_exp
    (normalizedAngleClock_anchors.2.trans modelAngleClock_plus_anchor.symm)

private theorem normalizedAngle_model_left_germ :
    normalizedAngleClock =ᶠ[𝓝 (-1 / 2 : ℝ)] (modelAngleClock : ℝ → ℝ) :=
  angle_lifts_same_germ normalizedLoop (fun v => affinePlane (riTemplate afterTime 0 v))
    normalizedAngleClock modelAngleClock (-1 / 2) normalizedAngleClock_continuous
    modelAngleClock.continuous normalizedLoop_model_left_germ normalizedAngleClock_exp modelAngleClock_exp
    (normalizedAngleClock_anchors.1.trans modelAngleClock_minus_anchor.symm)

private theorem euclideanSquare_smooth : ContDiff ℝ ∞ euclideanSquare := by
  unfold euclideanSquare
  fun_prop

private theorem planeLengthAlong_smooth {γ : ℝ → Plane} (hγ : ContDiff ℝ ∞ γ) (hne : ∀ s, γ s ≠ 0) :
    ContDiff ℝ ∞ (fun s => planeLength (γ s)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro s
  exact ((euclideanSquare_smooth.comp hγ).contDiffAt).sqrt (euclideanSquare_pos _ (hne s)).ne'

private def polarAngleDifference (s : ℝ) : ℝ := normalizedAngleClock s - modelAngleClock s
private def polarLogRadiusDifference (s : ℝ) : ℝ :=
  Real.log (planeLength (normalizedLoop s)) - Real.log (planeLength (affinePlane (riTemplate afterTime 0 s)))

private theorem polarAngleDifference_smooth : ContDiff ℝ ∞ polarAngleDifference :=
  normalizedAngleClock_smooth.sub modelAngleClock_smooth

private theorem polarLogRadiusDifference_smooth : ContDiff ℝ ∞ polarLogRadiusDifference :=
  ((planeLengthAlong_smooth normalizedLoop_smooth normalizedLoop_whole_nonzero).log
    (fun s => (planeLength_pos _ (normalizedLoop_whole_nonzero s)).ne')).sub
  ((planeLengthAlong_smooth affineAfter_smooth affine_origin_not_after_graph).log
    (fun s => (planeLength_pos _ (affine_origin_not_after_graph s)).ne'))

private theorem polarAngleDifference_right_zero_germ : polarAngleDifference =ᶠ[𝓝 (1 / 2 : ℝ)] 0 := by
  filter_upwards [normalizedAngle_model_right_germ] with s hs
  simp only [polarAngleDifference, hs, sub_self, Pi.zero_apply]

private theorem polarAngleDifference_left_zero_germ : polarAngleDifference =ᶠ[𝓝 (-1 / 2 : ℝ)] 0 := by
  filter_upwards [normalizedAngle_model_left_germ] with s hs
  simp only [polarAngleDifference, hs, sub_self, Pi.zero_apply]

private theorem polarLogRadiusDifference_right_zero_germ : polarLogRadiusDifference =ᶠ[𝓝 (1 / 2 : ℝ)] 0 := by
  filter_upwards [normalizedLoop_model_right_germ] with s hs
  simp only [polarLogRadiusDifference, hs, sub_self, Pi.zero_apply]

private theorem polarLogRadiusDifference_left_zero_germ : polarLogRadiusDifference =ᶠ[𝓝 (-1 / 2 : ℝ)] 0 := by
  filter_upwards [normalizedLoop_model_left_germ] with s hs
  simp only [polarLogRadiusDifference, hs, sub_self, Pi.zero_apply]

private abbrev AngularSource := Icc (-1 / 2 : ℝ) (1 / 2)
private abbrev AngularTarget := Icc (-Real.pi) Real.pi

private def closedAngularMap (f : ℝ → ℝ) (him : f '' Icc (-1 / 2 : ℝ) (1 / 2) = Icc (-Real.pi) Real.pi)
    (s : AngularSource) : AngularTarget :=
  ⟨f s.val, by change f s.val ∈ Icc (-Real.pi) Real.pi; rw [← him]; exact mem_image_of_mem f s.property⟩

private theorem closedAngularMap_bijective (f : ℝ → ℝ)
    (hmono : StrictMonoOn f (Icc (-1 / 2 : ℝ) (1 / 2)))
    (him : f '' Icc (-1 / 2 : ℝ) (1 / 2) = Icc (-Real.pi) Real.pi) :
    Bijective (closedAngularMap f him) := by
  constructor
  · intro s t he
    apply Subtype.ext
    exact hmono.injOn s.property t.property (congrArg Subtype.val he)
  · intro θ
    have hmem : θ.val ∈ f '' Icc (-1 / 2 : ℝ) (1 / 2) := by rw [him]; exact θ.property
    obtain ⟨s, hs, he⟩ := hmem
    exact ⟨⟨s, hs⟩, Subtype.ext he⟩

private theorem closedAngularMap_continuous (f : ℝ → ℝ) (hf : Continuous f)
    (him : f '' Icc (-1 / 2 : ℝ) (1 / 2) = Icc (-Real.pi) Real.pi) :
    Continuous (closedAngularMap f him) :=
  (hf.comp continuous_subtype_val).subtype_mk _

/-- 실제 각도 image와 monotonicity에서 양방향 연속 역함수를 구성한다. -/
private def closedAngularHomeomorph (f : ℝ → ℝ) (hf : Continuous f)
    (hmono : StrictMonoOn f (Icc (-1 / 2 : ℝ) (1 / 2)))
    (him : f '' Icc (-1 / 2 : ℝ) (1 / 2) = Icc (-Real.pi) Real.pi) : AngularSource ≃ₜ AngularTarget := by
  letI : CompactSpace AngularSource := isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact AngularSource)
  exact (Equiv.ofBijective (closedAngularMap f him) (closedAngularMap_bijective f hmono him)).toHomeomorphOfContinuousClosed
    (closedAngularMap_continuous f hf him) (closedAngularMap_continuous f hf him).isClosedMap

private def modelAngularHomeomorph : AngularSource ≃ₜ AngularTarget :=
  closedAngularHomeomorph modelAngleClock modelAngleClock.continuous modelAngleClock_strictMonoOn modelAngleClock_image

private def normalizedAngularHomeomorph : AngularSource ≃ₜ AngularTarget :=
  closedAngularHomeomorph normalizedAngleClock normalizedAngleClock_continuous
    normalizedAngleClock_strictMonoOn normalizedAngleClock_image

private theorem modelAngularHomeomorph_apply (s : AngularSource) :
    (modelAngularHomeomorph s).val = modelAngleClock s.val := rfl

private theorem normalizedAngularHomeomorph_apply (s : AngularSource) :
    (normalizedAngularHomeomorph s).val = normalizedAngleClock s.val := rfl

private def angularBlend (t s : ℝ) : ℝ :=
  (1 - Real.smoothTransition t) * modelAngleClock s + Real.smoothTransition t * normalizedAngleClock s

private theorem angularBlend_joint_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => angularBlend p.1 p.2) :=
  ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
    (modelAngleClock_smooth.comp contDiff_snd)).add
  ((Real.smoothTransition.contDiff.comp contDiff_fst).mul (normalizedAngleClock_smooth.comp contDiff_snd))

private theorem angularBlend_smooth (t : ℝ) : ContDiff ℝ ∞ (angularBlend t) :=
  angularBlend_joint_smooth.comp (contDiff_const.prodMk contDiff_id)

private def angularBlendDensity (t s : ℝ) : ℝ :=
  (1 - Real.smoothTransition t) * deriv (modelAngleClock : ℝ → ℝ) s +
    Real.smoothTransition t * deriv normalizedAngleClock s

private theorem angularBlendDensity_joint_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => angularBlendDensity p.1 p.2) :=
  ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
    ((contDiff_infty_iff_deriv.mp modelAngleClock_smooth).2.comp contDiff_snd)).add
  ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
    ((contDiff_infty_iff_deriv.mp normalizedAngleClock_smooth).2.comp contDiff_snd))

private theorem angularBlend_hasDerivAt (t s : ℝ) : HasDerivAt (angularBlend t) (angularBlendDensity t s) s :=
  (((modelAngleClock_smooth.differentiable (by simp) s).hasDerivAt).const_mul (1 - Real.smoothTransition t)).add
    (((normalizedAngleClock_smooth.differentiable (by simp) s).hasDerivAt).const_mul (Real.smoothTransition t))

private theorem angularBlendDensity_pos (t s : ℝ) (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    0 < angularBlendDensity t s := by
  have h0 := modelAngleClock_deriv_pos s hs
  have h1 := normalizedAngleClock_deriv_pos s hs
  have ht0 := Real.smoothTransition.nonneg t
  have ht1 := Real.smoothTransition.le_one t
  by_cases hzero : Real.smoothTransition t = 0
  · simpa only [angularBlendDensity, hzero, sub_zero, one_mul, zero_mul, add_zero] using h0
  · have htpos : 0 < Real.smoothTransition t := lt_of_le_of_ne ht0 (Ne.symm hzero)
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1) h0.le) (mul_pos htpos h1)

private theorem angularBlend_anchors (t : ℝ) :
    angularBlend t (-1 / 2) = -Real.pi ∧ angularBlend t (1 / 2) = Real.pi := by
  constructor <;> simp only [angularBlend, modelAngleClock_minus_anchor, modelAngleClock_plus_anchor,
    normalizedAngleClock_anchors.1, normalizedAngleClock_anchors.2] <;> ring

private theorem angularBlend_strictMonoOn (t : ℝ) : StrictMonoOn (angularBlend t) (Icc (-1 / 2 : ℝ) (1 / 2)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (angularBlend_smooth t).continuous.continuousOn
    (fun s hs => by rw [(angularBlend_hasDerivAt t s).deriv]; exact angularBlendDensity_pos t s (interior_subset hs))

private theorem angularBlend_image (t : ℝ) :
    angularBlend t '' Icc (-1 / 2 : ℝ) (1 / 2) = Icc (-Real.pi) Real.pi := by
  have h := (angularBlend_smooth t).continuous.continuousOn.image_Icc_of_monotoneOn
    (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2) (angularBlend_strictMonoOn t).monotoneOn
  simpa only [(angularBlend_anchors t).1, (angularBlend_anchors t).2] using h

private def angularBlendHomeomorph (t : ℝ) : AngularSource ≃ₜ AngularTarget :=
  closedAngularHomeomorph (angularBlend t)
    (angularBlend_smooth t).continuous
    (angularBlend_strictMonoOn t) (angularBlend_image t)

private theorem angularBlendHomeomorph_apply (t : ℝ) (s : AngularSource) :
    (angularBlendHomeomorph t s).val = angularBlend t s.val := rfl

private theorem angularBlendHomeomorph_inverse (t : ℝ) (θ : AngularTarget) :
    angularBlend t ((angularBlendHomeomorph t).symm θ).val = θ.val :=
  congrArg Subtype.val ((angularBlendHomeomorph t).apply_symm_apply θ)

private theorem angularBlend_right_uniform_germ :
    ∀ᶠ s : ℝ in 𝓝 (1 / 2 : ℝ), ∀ t : ℝ, angularBlend t s = modelAngleClock s := by
  filter_upwards [normalizedAngle_model_right_germ] with s hs
  intro t
  simp only [angularBlend, hs]
  ring

private theorem angularBlend_left_uniform_germ :
    ∀ᶠ s : ℝ in 𝓝 (-1 / 2 : ℝ), ∀ t : ℝ, angularBlend t s = modelAngleClock s := by
  filter_upwards [normalizedAngle_model_left_germ] with s hs
  intro t
  simp only [angularBlend, hs]
  ring

private def angularJointClosedMap (p : ℝ × AngularSource) : ℝ × AngularTarget :=
  (p.1, angularBlendHomeomorph p.1 p.2)

private theorem angularJointClosedMap_continuous : Continuous angularJointClosedMap := by
  have hc : Continuous (fun p : ℝ × AngularSource => angularBlend p.1 p.2.val) :=
    angularBlend_joint_smooth.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hs : Continuous (fun p : ℝ × AngularSource => angularBlendHomeomorph p.1 p.2) := by
    exact hc.subtype_mk (fun p => by
      rw [← angularBlendHomeomorph_apply p.1 p.2]
      exact (angularBlendHomeomorph p.1 p.2).property)
  exact continuous_fst.prodMk hs

private theorem angularJointClosedMap_bijective : Bijective angularJointClosedMap := by
  constructor
  · intro p q he
    have ht := congrArg Prod.fst he
    change p.1 = q.1 at ht
    have hs := congrArg Prod.snd he
    change angularBlendHomeomorph p.1 p.2 = angularBlendHomeomorph q.1 q.2 at hs
    rw [← ht] at hs
    exact Prod.ext ht ((angularBlendHomeomorph p.1).injective hs)
  · intro p
    exact ⟨(p.1, (angularBlendHomeomorph p.1).symm p.2),
      Prod.ext rfl ((angularBlendHomeomorph p.1).apply_symm_apply p.2)⟩

/-- 실제 closed source의 compactness와 시간좌표 보존으로 joint map의 properness를 공급한다. -/
private theorem angularJointClosedMap_proper : IsProperMap angularJointClosedMap := by
  have : CompactSpace AngularSource := isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact AngularSource)
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨angularJointClosedMap_continuous, ?_⟩
  intro K hK
  have hrect : IsCompact ((Prod.fst '' K) ×ˢ (univ : Set AngularSource)) :=
    (hK.image continuous_fst).prod isCompact_univ
  have hclosed : IsClosed (angularJointClosedMap ⁻¹' K) :=
    hK.isClosed.preimage angularJointClosedMap_continuous
  have hsub : angularJointClosedMap ⁻¹' K ⊆ (Prod.fst '' K) ×ˢ (univ : Set AngularSource) := by
    intro p hp
    exact ⟨⟨angularJointClosedMap p, hp, rfl⟩, mem_univ _⟩
  exact hrect.of_isClosed_subset hclosed hsub

private def angularJointClosedHomeomorph : (ℝ × AngularSource) ≃ₜ (ℝ × AngularTarget) :=
  (Equiv.ofBijective angularJointClosedMap angularJointClosedMap_bijective).toHomeomorphOfContinuousClosed
    angularJointClosedMap_continuous angularJointClosedMap_proper.isClosedMap

private theorem angularJointClosedHomeomorph_apply (p : ℝ × AngularSource) :
    angularJointClosedHomeomorph p = angularJointClosedMap p := rfl

private theorem angularJointClosedInverse_fst (p : ℝ × AngularTarget) :
    (angularJointClosedHomeomorph.symm p).1 = p.1 :=
  congrArg Prod.fst (angularJointClosedHomeomorph.apply_symm_apply p)

private theorem angularJointClosedInverse_snd (p : ℝ × AngularTarget) :
    (angularJointClosedHomeomorph.symm p).2 = (angularBlendHomeomorph p.1).symm p.2 := by
  have hs := congrArg Prod.snd (angularJointClosedHomeomorph.apply_symm_apply p)
  change angularBlendHomeomorph (angularJointClosedHomeomorph.symm p).1
    (angularJointClosedHomeomorph.symm p).2 = p.2 at hs
  rw [angularJointClosedInverse_fst] at hs
  apply (angularBlendHomeomorph p.1).injective
  rw [(angularBlendHomeomorph p.1).apply_symm_apply]
  exact hs

private def angularInverse (t : ℝ) (θ : AngularTarget) : ℝ :=
  ((angularBlendHomeomorph t).symm θ).val

private theorem angularInverse_joint_continuous :
    Continuous (fun p : ℝ × AngularTarget => angularInverse p.1 p.2) := by
  have hc : Continuous (fun p : ℝ × AngularTarget => (angularJointClosedHomeomorph.symm p).2.val) :=
    continuous_subtype_val.comp angularJointClosedHomeomorph.continuous_symm.snd
  simpa only [angularJointClosedInverse_snd, angularInverse] using hc

private theorem angularInverse_bounds (t : ℝ) (θ : AngularTarget) :
    angularInverse t θ ∈ Icc (-1 / 2 : ℝ) (1 / 2) :=
  ((angularBlendHomeomorph t).symm θ).property

private theorem angularInverse_equation (t : ℝ) (θ : AngularTarget) :
    angularBlend t (angularInverse t θ) = θ.val := angularBlendHomeomorph_inverse t θ

private def jointAngularMap (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, angularBlend p.1 p.2)

private theorem jointAngularMap_smooth : ContDiff ℝ ∞ jointAngularMap :=
  contDiff_fst.prodMk angularBlend_joint_smooth

private def angularJointDerivative (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (fderiv ℝ (fun q : ℝ × ℝ => angularBlend q.1 q.2) p)

private theorem angularJointDerivative_hasFDerivAt (p : ℝ × ℝ) :
    HasFDerivAt jointAngularMap (angularJointDerivative p) p :=
  hasFDerivAt_fst.prodMk (angularBlend_joint_smooth.differentiable (by simp) p).hasFDerivAt

private theorem angularSourceDerivative_column (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => angularBlend q.1 q.2) p (0, 1) =
      angularBlendDensity p.1 p.2 := by
  have hc : HasDerivAt (fun s : ℝ => (p.1, s)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have ha : HasFDerivAt (fun q : ℝ × ℝ => angularBlend q.1 q.2)
      (fderiv ℝ (fun q : ℝ × ℝ => angularBlend q.1 q.2) p) p :=
    (angularBlend_joint_smooth.differentiable (by simp) p).hasFDerivAt
  have hd : HasDerivAt (angularBlend p.1)
      (fderiv ℝ (fun q : ℝ × ℝ => angularBlend q.1 q.2) p (0, 1)) p.2 :=
    HasFDerivAt.comp_hasDerivAt
      (l := fun q : ℝ × ℝ => angularBlend q.1 q.2)
      (l' := fderiv ℝ (fun q : ℝ × ℝ => angularBlend q.1 q.2) p) p.2 ha hc
  exact hd.unique (angularBlend_hasDerivAt p.1 p.2)

private theorem angularJointDerivative_apply (p h : ℝ × ℝ) :
    angularJointDerivative p h =
      (h.1, (angularJointDerivative p (1, 0)).2 * h.1 + angularBlendDensity p.1 p.2 * h.2) := by
  have hsplit : h = h.1 • ((1, 0) : ℝ × ℝ) + h.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  have h0 : angularJointDerivative p (0, 1) = (0, angularBlendDensity p.1 p.2) := by
    apply Prod.ext
    · rfl
    · exact angularSourceDerivative_column p
  have h1 : (angularJointDerivative p (1, 0)).1 = 1 := rfl
  conv_lhs => rw [hsplit, map_add, map_smul, map_smul, h0]
  apply Prod.ext
  · change h.1 * (angularJointDerivative p (1, 0)).1 + h.2 * 0 = h.1
    rw [h1]
    ring
  · change h.1 * (angularJointDerivative p (1, 0)).2 + h.2 * angularBlendDensity p.1 p.2 =
      (angularJointDerivative p (1, 0)).2 * h.1 + angularBlendDensity p.1 p.2 * h.2
    ring

/-- 실제 양의 source 밀도에서 triangular 미분의 bijectivity를 증명한다. -/
private theorem angularJointDerivative_bijective (p : ℝ × ℝ)
    (hp : p.2 ∈ Icc (-1 / 2 : ℝ) (1 / 2)) : Bijective (angularJointDerivative p) := by
  have hb : angularBlendDensity p.1 p.2 ≠ 0 := (angularBlendDensity_pos p.1 p.2 hp).ne'
  constructor
  · intro x y he
    rw [angularJointDerivative_apply p x, angularJointDerivative_apply p y] at he
    have hfirst := congrArg Prod.fst he
    have hsecond := congrArg Prod.snd he
    change x.1 = y.1 at hfirst
    change (angularJointDerivative p (1, 0)).2 * x.1 + angularBlendDensity p.1 p.2 * x.2 =
      (angularJointDerivative p (1, 0)).2 * y.1 + angularBlendDensity p.1 p.2 * y.2 at hsecond
    rw [hfirst] at hsecond
    exact Prod.ext hfirst (mul_left_cancel₀ hb (add_left_cancel hsecond))
  · intro y
    let a := (angularJointDerivative p (1, 0)).2
    let b := angularBlendDensity p.1 p.2
    refine ⟨(y.1, (y.2 - a * y.1) / b), ?_⟩
    rw [angularJointDerivative_apply]
    apply Prod.ext
    · rfl
    · change a * y.1 + b * ((y.2 - a * y.1) / b) = y.2
      rw [mul_comm b, div_mul_cancel₀ _ hb]
      ring

private def angularJointDerivativeEquiv (p : ℝ × ℝ)
    (hp : p.2 ∈ Icc (-1 / 2 : ℝ) (1 / 2)) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.ofBijective (angularJointDerivative p)
    (LinearMap.ker_eq_bot.mpr (angularJointDerivative_bijective p hp).1)
    (LinearMap.range_eq_top.mpr (angularJointDerivative_bijective p hp).2)

private theorem angularJointDerivativeEquiv_hasFDerivAt (p : ℝ × ℝ)
    (hp : p.2 ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    HasFDerivAt jointAngularMap (angularJointDerivativeEquiv p hp : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p :=
  angularJointDerivative_hasFDerivAt p

private theorem angularInterval_order : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]

private def angularProjection (θ : ℝ) : AngularTarget :=
  projIcc (-Real.pi) Real.pi angularInterval_order θ

private theorem angularProjection_continuous : Continuous angularProjection :=
  continuous_projIcc (h := angularInterval_order)

private theorem angularProjection_of_mem (θ : ℝ) (hθ : θ ∈ Icc (-Real.pi) Real.pi) :
    angularProjection θ = ⟨θ, hθ⟩ := projIcc_of_mem _ hθ

private def angularInverseReal (t θ : ℝ) : ℝ := angularInverse t (angularProjection θ)

private theorem angularInverseReal_joint_continuous :
    Continuous (fun p : ℝ × ℝ => angularInverseReal p.1 p.2) := by
  have he : (fun p : ℝ × ℝ => angularInverseReal p.1 p.2) =
      (fun p : ℝ × AngularTarget => angularInverse p.1 p.2) ∘
        (fun p : ℝ × ℝ => (p.1, angularProjection p.2)) := rfl
  rw [he]
  exact angularInverse_joint_continuous.comp
    (continuous_fst.prodMk (angularProjection_continuous.comp continuous_snd))

private theorem angularInverseReal_bounds (t θ : ℝ) :
    angularInverseReal t θ ∈ Icc (-1 / 2 : ℝ) (1 / 2) := angularInverse_bounds t (angularProjection θ)

private theorem angularInverseReal_equation (t θ : ℝ) (hθ : θ ∈ Icc (-Real.pi) Real.pi) :
    angularBlend t (angularInverseReal t θ) = θ := by
  change angularBlend t (angularInverse t (angularProjection θ)) = θ
  have h := angularInverse_equation t (angularProjection θ)
  simpa only [angularProjection_of_mem θ hθ] using h

private theorem angularInverseReal_at_blend (t s : ℝ) (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    angularInverseReal t (angularBlend t s) = s := by
  have hθ : angularBlend t s ∈ Icc (-Real.pi) Real.pi := by
    rw [← angularBlend_image t]
    exact mem_image_of_mem (angularBlend t) hs
  change ((angularBlendHomeomorph t).symm (angularProjection (angularBlend t s))).val = s
  rw [angularProjection_of_mem _ hθ]
  have he : (⟨angularBlend t s, hθ⟩ : AngularTarget) = angularBlendHomeomorph t ⟨s, hs⟩ :=
    Subtype.ext rfl
  rw [he]
  exact congrArg Subtype.val ((angularBlendHomeomorph t).symm_apply_apply ⟨s, hs⟩)

private theorem angularInverseReal_interior (t θ : ℝ) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    angularInverseReal t θ ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
  have hb := angularInverseReal_bounds t θ
  have he := angularInverseReal_equation t θ ⟨hθ.1.le, hθ.2.le⟩
  constructor
  · by_contra hn
    have ha : angularInverseReal t θ = -1 / 2 := by linarith [hb.1]
    rw [ha, (angularBlend_anchors t).1] at he
    linarith [hθ.1]
  · by_contra hn
    have ha : angularInverseReal t θ = 1 / 2 := by linarith [hb.2]
    rw [ha, (angularBlend_anchors t).2] at he
    linarith [hθ.2]

private def jointAngularInverseReal (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1, angularInverseReal q.1 q.2)

private theorem jointAngularInverseReal_continuous : Continuous jointAngularInverseReal :=
  continuous_fst.prodMk angularInverseReal_joint_continuous

private theorem jointAngularInverseReal_left (p : ℝ × ℝ)
    (hp : p.2 ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    jointAngularInverseReal (jointAngularMap p) = p :=
  Prod.ext rfl (angularInverseReal_at_blend p.1 p.2 hp)

private theorem jointAngularInverseReal_right (q : ℝ × ℝ)
    (hq : q.2 ∈ Icc (-Real.pi) Real.pi) :
    jointAngularMap (jointAngularInverseReal q) = q :=
  Prod.ext rfl (angularInverseReal_equation q.1 q.2 hq)

/-- 실제 closed inverse의 국소 왼쪽 역함수 성질과 actual CLE에서 열린 각도 strip의 joint C∞를 얻는다. -/
private theorem jointAngularInverseReal_smoothAt (q : ℝ × ℝ)
    (hq : q.2 ∈ Ioo (-Real.pi) Real.pi) :
    ContDiffAt ℝ ∞ jointAngularInverseReal q := by
  let p := jointAngularInverseReal q
  have hp : p.2 ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := angularInverseReal_interior q.1 q.2 hq
  have hpc : p.2 ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨hp.1.le, hp.2.le⟩
  have hF : ContDiffAt ℝ ∞ jointAngularMap p := jointAngularMap_smooth.contDiffAt
  have hD := angularJointDerivativeEquiv_hasFDerivAt p hpc
  have hstrict := hF.hasStrictFDerivAt' hD (by simp)
  have hsource : ∀ᶠ x : ℝ × ℝ in 𝓝 p, x.2 ∈ Ioo (-1 / 2 : ℝ) (1 / 2) :=
    continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds hp)
  have hleft : ∀ᶠ x in 𝓝 p, jointAngularInverseReal (jointAngularMap x) = x :=
    hsource.mono (fun x hx => jointAngularInverseReal_left x ⟨hx.1.le, hx.2.le⟩)
  have heq : jointAngularMap p = q := jointAngularInverseReal_right q ⟨hq.1.le, hq.2.le⟩
  have hlocal := hF.to_localInverse hD (by simp)
  have hunique := hstrict.localInverse_unique hleft
  have hresult : ContDiffAt ℝ ∞ jointAngularInverseReal (jointAngularMap p) :=
    hlocal.congr_of_eventuallyEq hunique
  rwa [heq] at hresult

private theorem angularInverseReal_joint_smoothAt (q : ℝ × ℝ)
    (hq : q.2 ∈ Ioo (-Real.pi) Real.pi) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => angularInverseReal p.1 p.2) q :=
  contDiffAt_snd.comp q (jointAngularInverseReal_smoothAt q hq)

private theorem angularInverseReal_left_anchor (t : ℝ) : angularInverseReal t (-Real.pi) = -1 / 2 := by
  rw [← (angularBlend_anchors t).1]
  exact angularInverseReal_at_blend t (-1 / 2) (by norm_num)

private theorem angularInverseReal_right_anchor (t : ℝ) : angularInverseReal t Real.pi = 1 / 2 := by
  rw [← (angularBlend_anchors t).2]
  exact angularInverseReal_at_blend t (1 / 2) (by norm_num)

private theorem angularInverseReal_below (t θ : ℝ) (hθ : θ ≤ -Real.pi) :
    angularInverseReal t θ = -1 / 2 := by
  have he : angularProjection θ = angularProjection (-Real.pi) := by
    change projIcc (-Real.pi) Real.pi _ θ = projIcc (-Real.pi) Real.pi _ (-Real.pi)
    rw [projIcc_of_le_left _ hθ, projIcc_of_le_left _ le_rfl]
  change angularInverse t (angularProjection θ) = -1 / 2
  rw [he]
  exact angularInverseReal_left_anchor t

private theorem angularInverseReal_above (t θ : ℝ) (hθ : Real.pi ≤ θ) :
    angularInverseReal t θ = 1 / 2 := by
  have he : angularProjection θ = angularProjection Real.pi := by
    change projIcc (-Real.pi) Real.pi _ θ = projIcc (-Real.pi) Real.pi _ Real.pi
    rw [projIcc_of_right_le _ hθ, projIcc_of_right_le _ le_rfl]
  change angularInverse t (angularProjection θ) = 1 / 2
  rw [he]
  exact angularInverseReal_right_anchor t

private def angularCoefficient (f : ℝ → ℝ) (q : ℝ × ℝ) : ℝ := f (angularInverseReal q.1 q.2)

private theorem angularCoefficient_left_germ (f : ℝ → ℝ)
    (hf : f =ᶠ[𝓝 (-1 / 2 : ℝ)] 0) (q : ℝ × ℝ) (hq : q.2 ≤ -Real.pi) :
    angularCoefficient f =ᶠ[𝓝 q] 0 := by
  have hanchor := angularInverseReal_below q.1 q.2 hq
  have hc : Tendsto (fun p : ℝ × ℝ => angularInverseReal p.1 p.2) (𝓝 q) (𝓝 (-1 / 2 : ℝ)) := by
    have hc0 : Tendsto (fun p : ℝ × ℝ => angularInverseReal p.1 p.2)
        (𝓝 q) (𝓝 (angularInverseReal q.1 q.2)) := angularInverseReal_joint_continuous.continuousAt
    rwa [hanchor] at hc0
  exact hc.eventually hf

private theorem angularCoefficient_right_germ (f : ℝ → ℝ)
    (hf : f =ᶠ[𝓝 (1 / 2 : ℝ)] 0) (q : ℝ × ℝ) (hq : Real.pi ≤ q.2) :
    angularCoefficient f =ᶠ[𝓝 q] 0 := by
  have hanchor := angularInverseReal_above q.1 q.2 hq
  have hc : Tendsto (fun p : ℝ × ℝ => angularInverseReal p.1 p.2) (𝓝 q) (𝓝 (1 / 2 : ℝ)) := by
    have hc0 : Tendsto (fun p : ℝ × ℝ => angularInverseReal p.1 p.2)
        (𝓝 q) (𝓝 (angularInverseReal q.1 q.2)) := angularInverseReal_joint_continuous.continuousAt
    rwa [hanchor] at hc0
  exact hc.eventually hf

private theorem angularCoefficient_smooth (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hl : f =ᶠ[𝓝 (-1 / 2 : ℝ)] 0) (hr : f =ᶠ[𝓝 (1 / 2 : ℝ)] 0) :
    ContDiff ℝ ∞ (angularCoefficient f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hq : q.2 ∈ Ioo (-Real.pi) Real.pi
  · exact hf.contDiffAt.comp q (angularInverseReal_joint_smoothAt q hq)
  · have hout : q.2 ≤ -Real.pi ∨ Real.pi ≤ q.2 := by
      change ¬(-Real.pi < q.2 ∧ q.2 < Real.pi) at hq
      rcases le_or_gt q.2 (-Real.pi) with h | h
      · exact Or.inl h
      · exact Or.inr (le_of_not_gt (fun hh => hq ⟨h, hh⟩))
    rcases hout with h | h
    · exact contDiffAt_const.congr_of_eventuallyEq (angularCoefficient_left_germ f hl q h)
    · exact contDiffAt_const.congr_of_eventuallyEq (angularCoefficient_right_germ f hr q h)

private def angleVelocityBase := angularCoefficient polarAngleDifference
private def radiusVelocityBase := angularCoefficient polarLogRadiusDifference

private theorem angleVelocityBase_smooth : ContDiff ℝ ∞ angleVelocityBase :=
  angularCoefficient_smooth polarAngleDifference polarAngleDifference_smooth
    polarAngleDifference_left_zero_germ polarAngleDifference_right_zero_germ

private theorem radiusVelocityBase_smooth : ContDiff ℝ ∞ radiusVelocityBase :=
  angularCoefficient_smooth polarLogRadiusDifference polarLogRadiusDifference_smooth
    polarLogRadiusDifference_left_zero_germ polarLogRadiusDifference_right_zero_germ


private theorem angularCoefficient_zero_outside (f : ℝ → ℝ)
    (hl : f =ᶠ[𝓝 (-1 / 2 : ℝ)] 0) (hr : f =ᶠ[𝓝 (1 / 2 : ℝ)] 0)
    (q : ℝ × ℝ) (hq : q.2 ≤ -Real.pi ∨ Real.pi ≤ q.2) : angularCoefficient f q = 0 := by
  rcases hq with h | h
  · exact (angularCoefficient_left_germ f hl q h).self_of_nhds
  · exact (angularCoefficient_right_germ f hr q h).self_of_nhds

private def angularPeriod : ℝ := 2 * Real.pi
private theorem angularPeriod_pos : 0 < angularPeriod := mul_pos (by norm_num) Real.pi_pos

private def periodizedFrom (a : ℝ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  f (q.1, toIcoMod angularPeriod_pos a q.2)

private def shiftedDoubleCoefficient (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  f q + f (q.1, q.2 - angularPeriod)

private theorem shiftedDoubleCoefficient_smooth (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (shiftedDoubleCoefficient f) :=
  hf.add (hf.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)))

/-- 서로 다른 두 이음 위치에서 같은 주기 함수의 실제 좌표식을 공급한다. -/
private theorem periodizedFrom_shiftedDouble (f : ℝ × ℝ → ℝ)
    (hz : ∀ q : ℝ × ℝ, q.2 ≤ -Real.pi ∨ Real.pi ≤ q.2 → f q = 0) :
    periodizedFrom (-Real.pi) f = periodizedFrom 0 (shiftedDoubleCoefficient f) := by
  funext q
  let r := toIcoMod angularPeriod_pos 0 q.2
  have hr : 0 ≤ r ∧ r < angularPeriod := toIcoMod_mem_Ico' angularPeriod_pos q.2
  have hreduce : toIcoMod angularPeriod_pos (-Real.pi) q.2 =
      toIcoMod angularPeriod_pos (-Real.pi) r := by
    conv_lhs => rw [← toIcoMod_add_toIcoDiv_zsmul angularPeriod_pos 0 q.2]
    exact toIcoMod_add_zsmul angularPeriod_pos (-Real.pi) r (toIcoDiv angularPeriod_pos 0 q.2)
  change f (q.1, toIcoMod angularPeriod_pos (-Real.pi) q.2) = f (q.1, r) + f (q.1, r - angularPeriod)
  by_cases hlt : r < Real.pi
  · have hm : r ∈ Ico (-Real.pi) (-Real.pi + angularPeriod) := by
      constructor
      · linarith [Real.pi_pos, hr.1]
      · dsimp only [angularPeriod]
        linarith
    rw [hreduce, (toIcoMod_eq_self angularPeriod_pos).mpr hm]
    rw [hz (q.1, r - angularPeriod) (Or.inl (by dsimp only [angularPeriod]; linarith))]
    exact (add_zero _).symm
  · have hge : Real.pi ≤ r := le_of_not_gt hlt
    have hm : r - angularPeriod ∈ Ico (-Real.pi) (-Real.pi + angularPeriod) := by
      constructor <;> dsimp only [angularPeriod] at * <;> linarith [hr.2]
    have he : toIcoMod angularPeriod_pos (-Real.pi) r = r - angularPeriod := by
      apply (toIcoMod_eq_iff angularPeriod_pos).mpr
      refine ⟨hm, 1, ?_⟩
      simp
    rw [hreduce, he, hz (q.1, r) (Or.inr hge), zero_add]

private theorem angularPeriod_cut_separate : ¬(-Real.pi : ℝ) ≡ 0 [PMOD angularPeriod] := by
  intro h
  have he := (AddCommGroup.modEq_iff_toIcoMod_eq_left angularPeriod_pos).mp h
  have hm : (0 : ℝ) ∈ Ico (-Real.pi) (-Real.pi + angularPeriod) := by
    constructor
    · linarith [Real.pi_pos]
    · change (0 : ℝ) < -Real.pi + 2 * Real.pi
      linarith [Real.pi_pos]
  rw [(toIcoMod_eq_self angularPeriod_pos).mpr hm] at he
  linarith [Real.pi_pos]

private theorem periodizedFrom_smoothAt (a : ℝ) (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (q : ℝ × ℝ) (hq : ¬q.2 ≡ a [PMOD angularPeriod]) :
    ContDiffAt ℝ ∞ (periodizedFrom a f) q := by
  let n := toIcoDiv angularPeriod_pos a q.2
  have hdiv : ∀ᶠ θ : ℝ in 𝓝 q.2, toIcoDiv angularPeriod_pos a θ = n :=
    eventuallyEq_toIcoDiv_nhds angularPeriod_pos a hq
  have hpull : ∀ᶠ p : ℝ × ℝ in 𝓝 q, toIcoDiv angularPeriod_pos a p.2 = n :=
    continuous_snd.continuousAt.eventually hdiv
  have hs : ContDiff ℝ ∞ (fun p : ℝ × ℝ => f (p.1, p.2 - n • angularPeriod)) :=
    hf.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))
  apply hs.contDiffAt.congr_of_eventuallyEq
  filter_upwards [hpull] with p hp
  change f (p.1, p.2 - toIcoDiv angularPeriod_pos a p.2 • angularPeriod) = f (p.1, p.2 - n • angularPeriod)
  rw [hp]

private theorem periodizedCoefficient_smooth (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ q : ℝ × ℝ, q.2 ≤ -Real.pi ∨ Real.pi ≤ q.2 → f q = 0) :
    ContDiff ℝ ∞ (periodizedFrom (-Real.pi) f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hcut : q.2 ≡ -Real.pi [PMOD angularPeriod]
  · have hother : ¬q.2 ≡ 0 [PMOD angularPeriod] := by
      intro h
      exact angularPeriod_cut_separate (hcut.symm.trans h)
    rw [periodizedFrom_shiftedDouble f hz]
    exact periodizedFrom_smoothAt 0 (shiftedDoubleCoefficient f) (shiftedDoubleCoefficient_smooth f hf) q hother
  · exact periodizedFrom_smoothAt (-Real.pi) f hf q hcut

private def polarAngleVelocity := periodizedFrom (-Real.pi) angleVelocityBase
private def polarRadiusVelocity := periodizedFrom (-Real.pi) radiusVelocityBase

private theorem polarAngleVelocity_smooth : ContDiff ℝ ∞ polarAngleVelocity :=
  periodizedCoefficient_smooth angleVelocityBase angleVelocityBase_smooth
    (angularCoefficient_zero_outside polarAngleDifference
      polarAngleDifference_left_zero_germ polarAngleDifference_right_zero_germ)

private theorem polarRadiusVelocity_smooth : ContDiff ℝ ∞ polarRadiusVelocity :=
  periodizedCoefficient_smooth radiusVelocityBase radiusVelocityBase_smooth
    (angularCoefficient_zero_outside polarLogRadiusDifference
      polarLogRadiusDifference_left_zero_germ polarLogRadiusDifference_right_zero_germ)


private theorem periodizedFrom_periodic (a : ℝ) (f : ℝ × ℝ → ℝ) (t : ℝ) :
    Function.Periodic (fun θ : ℝ => periodizedFrom a f (t, θ)) angularPeriod := by
  intro θ
  change f (t, toIcoMod angularPeriod_pos a (θ + angularPeriod)) = f (t, toIcoMod angularPeriod_pos a θ)
  have he : θ + angularPeriod = θ + (1 : ℤ) • angularPeriod := by simp
  rw [he, toIcoMod_add_zsmul]

private theorem polarAngleVelocity_periodic (t : ℝ) :
    Function.Periodic (fun θ : ℝ => polarAngleVelocity (t, θ)) angularPeriod :=
  periodizedFrom_periodic (-Real.pi) angleVelocityBase t

private theorem polarRadiusVelocity_periodic (t : ℝ) :
    Function.Periodic (fun θ : ℝ => polarRadiusVelocity (t, θ)) angularPeriod :=
  periodizedFrom_periodic (-Real.pi) radiusVelocityBase t

private theorem periodicCoefficient_exp_congr (f : ℝ × ℝ → ℝ)
    (hf : ∀ t, Function.Periodic (fun θ => f (t, θ)) angularPeriod)
    (t θ ψ : ℝ) (he : Circle.exp θ = Circle.exp ψ) : f (t, θ) = f (t, ψ) := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp he
  have heq : θ = ψ + (k : ℝ) * angularPeriod := by
    simpa only [angularPeriod, mul_assoc] using hk
  rw [heq]
  exact (hf t).int_mul k ψ

private theorem periodizedFrom_eq_on_closed (f : ℝ × ℝ → ℝ)
    (hz : ∀ q : ℝ × ℝ, q.2 ≤ -Real.pi ∨ Real.pi ≤ q.2 → f q = 0)
    (q : ℝ × ℝ) (hq : q.2 ∈ Icc (-Real.pi) Real.pi) :
    periodizedFrom (-Real.pi) f q = f q := by
  change f (q.1, toIcoMod angularPeriod_pos (-Real.pi) q.2) = f (q.1, q.2)
  by_cases hlt : q.2 < Real.pi
  · have hm : q.2 ∈ Ico (-Real.pi) (-Real.pi + angularPeriod) :=
      ⟨hq.1, by change q.2 < -Real.pi + 2 * Real.pi; linarith⟩
    rw [(toIcoMod_eq_self angularPeriod_pos).mpr hm]
  · have he : q.2 = Real.pi := le_antisymm hq.2 (le_of_not_gt hlt)
    have hm : toIcoMod angularPeriod_pos (-Real.pi) Real.pi = -Real.pi := by
      apply (toIcoMod_eq_iff angularPeriod_pos).mpr
      refine ⟨⟨le_rfl, ?_⟩, 1, ?_⟩
      · change -Real.pi < -Real.pi + 2 * Real.pi
        linarith [Real.pi_pos]
      · simp only [one_zsmul, angularPeriod]
        ring
    rw [he, hm, hz (q.1, -Real.pi) (Or.inl le_rfl), hz (q.1, Real.pi) (Or.inr le_rfl)]

private theorem polarAngleVelocity_tracking (t s : ℝ) (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    polarAngleVelocity (t, angularBlend t s) = polarAngleDifference s := by
  have hθ : angularBlend t s ∈ Icc (-Real.pi) Real.pi := by
    rw [← angularBlend_image t]
    exact mem_image_of_mem (angularBlend t) hs
  change periodizedFrom (-Real.pi) angleVelocityBase (t, angularBlend t s) = polarAngleDifference s
  rw [periodizedFrom_eq_on_closed angleVelocityBase
    (angularCoefficient_zero_outside polarAngleDifference
      polarAngleDifference_left_zero_germ polarAngleDifference_right_zero_germ) (t, angularBlend t s) hθ]
  change polarAngleDifference (angularInverseReal t (angularBlend t s)) = polarAngleDifference s
  rw [angularInverseReal_at_blend t s hs]

private theorem polarRadiusVelocity_tracking (t s : ℝ) (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    polarRadiusVelocity (t, angularBlend t s) = polarLogRadiusDifference s := by
  have hθ : angularBlend t s ∈ Icc (-Real.pi) Real.pi := by
    rw [← angularBlend_image t]
    exact mem_image_of_mem (angularBlend t) hs
  change periodizedFrom (-Real.pi) radiusVelocityBase (t, angularBlend t s) = polarLogRadiusDifference s
  rw [periodizedFrom_eq_on_closed radiusVelocityBase
    (angularCoefficient_zero_outside polarLogRadiusDifference
      polarLogRadiusDifference_left_zero_germ polarLogRadiusDifference_right_zero_germ) (t, angularBlend t s) hθ]
  change polarLogRadiusDifference (angularInverseReal t (angularBlend t s)) = polarLogRadiusDifference s
  rw [angularInverseReal_at_blend t s hs]

private theorem polarAngleVelocity_model_tracking (s : ℝ) (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    polarAngleVelocity (0, modelAngleClock s) = polarAngleDifference s := by
  simpa only [angularBlend, Real.smoothTransition.zero, sub_zero, one_mul, zero_mul, add_zero]
    using polarAngleVelocity_tracking 0 s hs

private def polarAngularMotion (t θ : ℝ) : ℝ :=
  θ + Real.smoothTransition t * polarAngleVelocity (0, θ)

private theorem polarAngularMotion_joint_smooth :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => polarAngularMotion p.1 p.2) :=
  contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
    (polarAngleVelocity_smooth.comp (contDiff_const.prodMk contDiff_snd)))

private theorem polarAngularMotion_tracking (t s : ℝ) (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    polarAngularMotion t (modelAngleClock s) = angularBlend t s := by
  rw [polarAngularMotion, polarAngleVelocity_model_tracking s hs]
  dsimp only [polarAngleDifference, angularBlend]
  ring

private theorem polarAngularMotion_degree_one (t θ : ℝ) :
    polarAngularMotion t (θ + angularPeriod) = polarAngularMotion t θ + angularPeriod := by
  simp only [polarAngularMotion, polarAngleVelocity_periodic 0 θ]
  ring

private def polarAngleCorrection (θ : ℝ) : ℝ := polarAngleVelocity (0, θ)

private theorem polarAngleCorrection_smooth : ContDiff ℝ ∞ polarAngleCorrection :=
  polarAngleVelocity_smooth.comp (contDiff_const.prodMk contDiff_id)

private theorem polarAngleCorrection_periodic : Function.Periodic polarAngleCorrection angularPeriod :=
  polarAngleVelocity_periodic 0

private theorem polarAngleCorrection_deriv_periodic :
    Function.Periodic (deriv polarAngleCorrection) angularPeriod := by
  intro θ
  have he : (fun x : ℝ => polarAngleCorrection (x + angularPeriod)) = polarAngleCorrection :=
    polarAngleCorrection_periodic.funext
  calc
    deriv polarAngleCorrection (θ + angularPeriod) =
        deriv (fun x : ℝ => polarAngleCorrection (x + angularPeriod)) θ :=
      (deriv_comp_add_const polarAngleCorrection angularPeriod θ).symm
    _ = deriv polarAngleCorrection θ := by rw [he]

private def polarAngularDensity (t θ : ℝ) : ℝ :=
  1 + Real.smoothTransition t * deriv polarAngleCorrection θ

private theorem polarAngularDensity_joint_smooth :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => polarAngularDensity p.1 p.2) :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
    ((contDiff_infty_iff_deriv.mp polarAngleCorrection_smooth).2.comp contDiff_snd))

private theorem polarAngularMotion_smooth (t : ℝ) : ContDiff ℝ ∞ (polarAngularMotion t) :=
  polarAngularMotion_joint_smooth.comp (contDiff_const.prodMk contDiff_id)

private theorem polarAngularMotion_hasDerivAt (t θ : ℝ) :
    HasDerivAt (polarAngularMotion t) (polarAngularDensity t θ) θ :=
  (hasDerivAt_id θ).add
    (((polarAngleCorrection_smooth.differentiable (by simp) θ).hasDerivAt).const_mul (Real.smoothTransition t))

private theorem polarAngularDensity_periodic (t : ℝ) :
    Function.Periodic (polarAngularDensity t) angularPeriod := by
  intro θ
  simp only [polarAngularDensity, polarAngleCorrection_deriv_periodic θ]

/-- 닫힌 loop 양끝에서도 genuine one-sided 미분 유일성으로 실제 clock 미분을 전달한다. -/
private theorem polarAngularDensity_model_identity (t s : ℝ)
    (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    polarAngularDensity t (modelAngleClock s) * deriv (modelAngleClock : ℝ → ℝ) s =
      angularBlendDensity t s := by
  have hm : HasDerivAt (modelAngleClock : ℝ → ℝ) (deriv (modelAngleClock : ℝ → ℝ) s) s :=
    (modelAngleClock_smooth.differentiable (by simp) s).hasDerivAt
  have hp : HasDerivAt (fun v : ℝ => polarAngularMotion t (modelAngleClock v))
      (polarAngularDensity t (modelAngleClock s) * deriv (modelAngleClock : ℝ → ℝ) s) s :=
    HasDerivAt.comp (h₂ := polarAngularMotion t) (h := (modelAngleClock : ℝ → ℝ)) s
      (polarAngularMotion_hasDerivAt t (modelAngleClock s)) hm
  have hw : HasDerivWithinAt (angularBlend t)
      (polarAngularDensity t (modelAngleClock s) * deriv (modelAngleClock : ℝ → ℝ) s)
      (Icc (-1 / 2 : ℝ) (1 / 2)) s :=
    hp.hasDerivWithinAt.congr (fun v hv => (polarAngularMotion_tracking t v hv).symm)
      (polarAngularMotion_tracking t s hs).symm
  have hu : UniqueDiffWithinAt ℝ (Icc (-1 / 2 : ℝ) (1 / 2)) s :=
    (uniqueDiffOn_Icc (by norm_num : (-1 / 2 : ℝ) < 1 / 2)) s hs
  exact UniqueDiffWithinAt.eq_deriv (Icc (-1 / 2 : ℝ) (1 / 2)) hu hw
    (angularBlend_hasDerivAt t s).hasDerivWithinAt

private theorem polarAngularDensity_model_pos (t s : ℝ)
    (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) : 0 < polarAngularDensity t (modelAngleClock s) := by
  have hm := modelAngleClock_deriv_pos s hs
  have hb := angularBlendDensity_pos t s hs
  have he := polarAngularDensity_model_identity t s hs
  by_contra hn
  have hnon : polarAngularDensity t (modelAngleClock s) * deriv (modelAngleClock : ℝ → ℝ) s ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hm.le
  rw [he] at hnon
  exact (not_le_of_gt hb) hnon

private theorem polarAngularDensity_closed_pos (t θ : ℝ) (hθ : θ ∈ Icc (-Real.pi) Real.pi) :
    0 < polarAngularDensity t θ := by
  have him : θ ∈ modelAngleClock '' Icc (-1 / 2 : ℝ) (1 / 2) := by
    rw [modelAngleClock_image]
    exact hθ
  obtain ⟨s, hs, he⟩ := him
  rw [← he]
  exact polarAngularDensity_model_pos t s hs

private theorem polarAngularDensity_pos (t θ : ℝ) : 0 < polarAngularDensity t θ := by
  let r := toIcoMod angularPeriod_pos (-Real.pi) θ
  let n := toIcoDiv angularPeriod_pos (-Real.pi) θ
  have hr0 := toIcoMod_mem_Ico angularPeriod_pos (-Real.pi) θ
  change r ∈ Ico (-Real.pi) (-Real.pi + angularPeriod) at hr0
  have hr : r ∈ Icc (-Real.pi) Real.pi :=
    ⟨hr0.1, by change r ≤ Real.pi; dsimp only [angularPeriod] at hr0; linarith [hr0.2]⟩
  have he : θ = r + n • angularPeriod := (toIcoMod_add_toIcoDiv_zsmul angularPeriod_pos (-Real.pi) θ).symm
  have hp : polarAngularDensity t θ = polarAngularDensity t r := by
    rw [he]
    exact (polarAngularDensity_periodic t).zsmul n r
  rw [hp]
  exact polarAngularDensity_closed_pos t r hr


private theorem polarAngularMotion_strictMono (t : ℝ) : StrictMono (polarAngularMotion t) :=
  strictMono_of_deriv_pos (fun θ => by
    rw [(polarAngularMotion_hasDerivAt t θ).deriv]
    exact polarAngularDensity_pos t θ)

private theorem polarAngularMotion_int_translation (t θ : ℝ) (n : ℤ) :
    polarAngularMotion t (θ + n • angularPeriod) = polarAngularMotion t θ + n • angularPeriod := by
  change θ + n • angularPeriod + Real.smoothTransition t * polarAngleCorrection (θ + n • angularPeriod) =
    θ + Real.smoothTransition t * polarAngleCorrection θ + n • angularPeriod
  rw [polarAngleCorrection_periodic.zsmul n θ]
  ring

private theorem polarAngularMotion_int_anchor (t : ℝ) (n : ℤ) :
    polarAngularMotion t ((n : ℝ) * angularPeriod) = polarAngularMotion t 0 + (n : ℝ) * angularPeriod := by
  simpa only [zero_add, zsmul_eq_mul] using polarAngularMotion_int_translation t 0 n

/-- 실제 degree-one 성장으로 임의의 실수 목표를 사이에 끼우고 IVT로 전사를 증명한다. -/
private theorem polarAngularMotion_surjective (t : ℝ) : Surjective (polarAngularMotion t) := by
  intro y
  obtain ⟨m, hm⟩ := exists_int_lt ((y - polarAngularMotion t 0) / angularPeriod)
  obtain ⟨n, hn⟩ := exists_int_gt ((y - polarAngularMotion t 0) / angularPeriod)
  have hlow0 : (m : ℝ) * angularPeriod < y - polarAngularMotion t 0 :=
    (lt_div_iff₀ angularPeriod_pos).mp hm
  have hhigh0 : y - polarAngularMotion t 0 < (n : ℝ) * angularPeriod :=
    (div_lt_iff₀ angularPeriod_pos).mp hn
  have hlow : polarAngularMotion t ((m : ℝ) * angularPeriod) < y := by
    rw [polarAngularMotion_int_anchor]
    linarith
  have hhigh : y < polarAngularMotion t ((n : ℝ) * angularPeriod) := by
    rw [polarAngularMotion_int_anchor]
    linarith
  have hab : (m : ℝ) * angularPeriod ≤ (n : ℝ) * angularPeriod :=
    (mul_lt_mul_of_pos_right (hm.trans hn) angularPeriod_pos).le
  obtain ⟨s, _, he⟩ := intermediate_value_Icc hab (polarAngularMotion_smooth t).continuous.continuousOn
    ⟨hlow.le, hhigh.le⟩
  exact ⟨s, he⟩

private def polarAngularOrderIso (t : ℝ) : ℝ ≃o ℝ :=
  { Equiv.ofBijective (polarAngularMotion t)
      ⟨(polarAngularMotion_strictMono t).injective, polarAngularMotion_surjective t⟩ with
    map_rel_iff' := (polarAngularMotion_strictMono t).le_iff_le }

private def polarAngularHomeomorph (t : ℝ) : ℝ ≃ₜ ℝ := (polarAngularOrderIso t).toHomeomorph

private theorem polarAngularHomeomorph_apply (t θ : ℝ) :
    polarAngularHomeomorph t θ = polarAngularMotion t θ := rfl

private theorem polarAngularInverse_smooth (t : ℝ) :
    ContDiff ℝ ∞ ((polarAngularHomeomorph t).symm : ℝ → ℝ) :=
  (polarAngularHomeomorph t).contDiff_symm_deriv
    (fun θ => (polarAngularDensity_pos t θ).ne') (polarAngularMotion_hasDerivAt t) (polarAngularMotion_smooth t)

private def polarAngularDiffeomorph (t : ℝ) : ℝ ≃ₘ[ℝ] ℝ where
  toEquiv := (polarAngularHomeomorph t).toEquiv
  contMDiff_toFun := (polarAngularMotion_smooth t).contMDiff
  contMDiff_invFun := (polarAngularInverse_smooth t).contMDiff

private def polarEta : ℝ ≃ₘ[ℝ] ℝ := polarAngularDiffeomorph 1

private def jointPolarAngularMap (p : ℝ × ℝ) : ℝ × ℝ := (p.1, polarAngularMotion p.1 p.2)

private theorem jointPolarAngularMap_smooth : ContDiff ℝ ∞ jointPolarAngularMap :=
  contDiff_fst.prodMk polarAngularMotion_joint_smooth

private def jointPolarAngularDerivative (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (fderiv ℝ (fun q : ℝ × ℝ => polarAngularMotion q.1 q.2) p)

private theorem jointPolarAngularDerivative_hasFDerivAt (p : ℝ × ℝ) :
    HasFDerivAt jointPolarAngularMap (jointPolarAngularDerivative p) p :=
  hasFDerivAt_fst.prodMk (polarAngularMotion_joint_smooth.differentiable (by simp) p).hasFDerivAt

private theorem jointPolarAngularDerivative_column (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => polarAngularMotion q.1 q.2) p (0, 1) = polarAngularDensity p.1 p.2 := by
  have hc : HasDerivAt (fun s : ℝ => (p.1, s)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have ha : HasFDerivAt (fun q : ℝ × ℝ => polarAngularMotion q.1 q.2)
      (fderiv ℝ (fun q : ℝ × ℝ => polarAngularMotion q.1 q.2) p) p :=
    (polarAngularMotion_joint_smooth.differentiable (by simp) p).hasFDerivAt
  have hd : HasDerivAt (polarAngularMotion p.1)
      (fderiv ℝ (fun q : ℝ × ℝ => polarAngularMotion q.1 q.2) p (0, 1)) p.2 :=
    HasFDerivAt.comp_hasDerivAt
      (l := fun q : ℝ × ℝ => polarAngularMotion q.1 q.2)
      (l' := fderiv ℝ (fun q : ℝ × ℝ => polarAngularMotion q.1 q.2) p) p.2 ha hc
  exact hd.unique (polarAngularMotion_hasDerivAt p.1 p.2)

private theorem jointPolarAngularDerivative_apply (p h : ℝ × ℝ) :
    jointPolarAngularDerivative p h =
      (h.1, (jointPolarAngularDerivative p (1, 0)).2 * h.1 + polarAngularDensity p.1 p.2 * h.2) := by
  have hsplit : h = h.1 • ((1, 0) : ℝ × ℝ) + h.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  have h0 : jointPolarAngularDerivative p (0, 1) = (0, polarAngularDensity p.1 p.2) :=
    Prod.ext rfl (jointPolarAngularDerivative_column p)
  have h1 : (jointPolarAngularDerivative p (1, 0)).1 = 1 := rfl
  conv_lhs => rw [hsplit, map_add, map_smul, map_smul, h0]
  apply Prod.ext
  · change h.1 * (jointPolarAngularDerivative p (1, 0)).1 + h.2 * 0 = h.1
    rw [h1]
    ring
  · change h.1 * (jointPolarAngularDerivative p (1, 0)).2 + h.2 * polarAngularDensity p.1 p.2 =
      (jointPolarAngularDerivative p (1, 0)).2 * h.1 + polarAngularDensity p.1 p.2 * h.2
    ring

private theorem triangularDerivative_bijective (D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (a b : ℝ) (hb : b ≠ 0)
    (hD : ∀ h : ℝ × ℝ, D h = (h.1, a * h.1 + b * h.2)) : Bijective D := by
  constructor
  · intro x y he
    rw [hD x, hD y] at he
    have hfirst := congrArg Prod.fst he
    have hsecond := congrArg Prod.snd he
    change x.1 = y.1 at hfirst
    change a * x.1 + b * x.2 = a * y.1 + b * y.2 at hsecond
    rw [hfirst] at hsecond
    exact Prod.ext hfirst (mul_left_cancel₀ hb (add_left_cancel hsecond))
  · intro y
    refine ⟨(y.1, (y.2 - a * y.1) / b), ?_⟩
    rw [hD]
    apply Prod.ext
    · rfl
    · change a * y.1 + b * ((y.2 - a * y.1) / b) = y.2
      rw [mul_comm b, div_mul_cancel₀ _ hb]
      ring

private theorem jointPolarAngularDerivative_bijective (p : ℝ × ℝ) : Bijective (jointPolarAngularDerivative p) :=
  triangularDerivative_bijective (jointPolarAngularDerivative p) (jointPolarAngularDerivative p (1, 0)).2
    (polarAngularDensity p.1 p.2) (polarAngularDensity_pos p.1 p.2).ne' (jointPolarAngularDerivative_apply p)

private def jointPolarAngularDerivativeEquiv (p : ℝ × ℝ) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.ofBijective (jointPolarAngularDerivative p)
    (LinearMap.ker_eq_bot.mpr (jointPolarAngularDerivative_bijective p).1)
    (LinearMap.range_eq_top.mpr (jointPolarAngularDerivative_bijective p).2)

private theorem jointPolarAngularDerivativeEquiv_hasFDerivAt (p : ℝ × ℝ) :
    HasFDerivAt jointPolarAngularMap (jointPolarAngularDerivativeEquiv p : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p :=
  jointPolarAngularDerivative_hasFDerivAt p

private theorem jointPolarAngularMap_bijective : Bijective jointPolarAngularMap := by
  constructor
  · intro p q he
    have ht := congrArg Prod.fst he
    change p.1 = q.1 at ht
    have hs := congrArg Prod.snd he
    change polarAngularMotion p.1 p.2 = polarAngularMotion q.1 q.2 at hs
    rw [← ht] at hs
    exact Prod.ext ht ((polarAngularMotion_strictMono p.1).injective hs)
  · intro q
    obtain ⟨s, hs⟩ := polarAngularMotion_surjective q.1 q.2
    exact ⟨(q.1, s), Prod.ext rfl hs⟩

private def jointPolarAngularHomeomorph : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  (Equiv.ofBijective jointPolarAngularMap jointPolarAngularMap_bijective).toHomeomorphOfContinuousOpen
    jointPolarAngularMap_smooth.continuous
    (isOpenMap_of_hasStrictFDerivAt_equiv (fun p =>
      jointPolarAngularMap_smooth.contDiffAt.hasStrictFDerivAt' (jointPolarAngularDerivativeEquiv_hasFDerivAt p) (by simp)))

private theorem jointPolarAngularInverse_smooth :
    ContDiff ℝ ∞ (jointPolarAngularHomeomorph.symm : (ℝ × ℝ) → (ℝ × ℝ)) :=
  jointPolarAngularHomeomorph.contDiff_symm jointPolarAngularDerivativeEquiv_hasFDerivAt jointPolarAngularMap_smooth

private def jointPolarAngularDiffeomorph : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ) where
  toEquiv := jointPolarAngularHomeomorph.toEquiv
  contMDiff_toFun := jointPolarAngularMap_smooth.contMDiff
  contMDiff_invFun := jointPolarAngularInverse_smooth.contMDiff

private theorem jointPolarAngularInverse_time (q : ℝ × ℝ) :
    (jointPolarAngularHomeomorph.symm q).1 = q.1 := by
  have h := congrArg Prod.fst (jointPolarAngularHomeomorph.apply_symm_apply q)
  change (jointPolarAngularHomeomorph.symm q).1 = q.1 at h
  exact h

private theorem jointPolarAngularInverse_angle (q : ℝ × ℝ) :
    (jointPolarAngularHomeomorph.symm q).2 = (polarAngularHomeomorph q.1).symm q.2 := by
  have hs := congrArg Prod.snd (jointPolarAngularHomeomorph.apply_symm_apply q)
  change polarAngularMotion (jointPolarAngularHomeomorph.symm q).1 (jointPolarAngularHomeomorph.symm q).2 = q.2 at hs
  rw [jointPolarAngularInverse_time] at hs
  apply (polarAngularHomeomorph q.1).injective
  rw [(polarAngularHomeomorph q.1).apply_symm_apply]
  exact hs

private theorem polarPair_native_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => polarPoint p.1 p.2) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.1 * Real.cos p.2)
    fun_prop
  · change ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.1 * Real.sin p.2)
    fun_prop

private def polarInterpolatedRadius (t s : ℝ) : ℝ :=
  planeLength (affinePlane (riTemplate afterTime 0 s)) *
    Real.exp (Real.smoothTransition t * polarLogRadiusDifference s)

private theorem polarInterpolatedRadius_joint_smooth :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => polarInterpolatedRadius p.1 p.2) :=
  ((planeLengthAlong_smooth affineAfter_smooth affine_origin_not_after_graph).comp contDiff_snd).mul
    (Real.contDiff_exp.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (polarLogRadiusDifference_smooth.comp contDiff_snd)))

private theorem polarInterpolatedRadius_pos (t s : ℝ) : 0 < polarInterpolatedRadius t s :=
  mul_pos (planeLength_pos _ (affine_origin_not_after_graph s)) (Real.exp_pos _)

private theorem polarInterpolatedRadius_zero (s : ℝ) :
    polarInterpolatedRadius 0 s = planeLength (affinePlane (riTemplate afterTime 0 s)) := by
  simp only [polarInterpolatedRadius, Real.smoothTransition.zero, zero_mul, Real.exp_zero, mul_one]

private theorem polarInterpolatedRadius_one (s : ℝ) :
    polarInterpolatedRadius 1 s = planeLength (normalizedLoop s) := by
  have h0 := planeLength_pos _ (affine_origin_not_after_graph s)
  have h1 := planeLength_pos _ (normalizedLoop_whole_nonzero s)
  simp only [polarInterpolatedRadius, Real.smoothTransition.one, one_mul, polarLogRadiusDifference,
    Real.exp_sub, Real.exp_log h0, Real.exp_log h1]
  rw [mul_comm, div_mul_cancel₀ _ h0.ne']

private def actualPolarTrack (t s : ℝ) : Plane :=
  polarPoint (polarInterpolatedRadius t s) (angularBlend t s)

private theorem actualPolarTrack_joint_smooth :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => actualPolarTrack p.1 p.2) :=
  polarPair_native_smooth.comp (polarInterpolatedRadius_joint_smooth.prodMk angularBlend_joint_smooth)

private theorem actualPolarTrack_zero (s : ℝ) :
    actualPolarTrack 0 s = affinePlane (riTemplate afterTime 0 s) := by
  change polarPoint (polarInterpolatedRadius 0 s) (angularBlend 0 s) = _
  rw [polarInterpolatedRadius_zero]
  have ha : angularBlend 0 s = modelAngleClock s := by
    simp only [angularBlend, Real.smoothTransition.zero, sub_zero, one_mul, zero_mul, add_zero]
  rw [ha]
  exact (plane_polar_lift _ _ (modelAngleClock_exp s)).symm

private theorem actualPolarTrack_one (s : ℝ) : actualPolarTrack 1 s = normalizedLoop s := by
  change polarPoint (polarInterpolatedRadius 1 s) (angularBlend 1 s) = _
  rw [polarInterpolatedRadius_one]
  have ha : angularBlend 1 s = normalizedAngleClock s := by
    simp only [angularBlend, Real.smoothTransition.one, sub_self, zero_mul, one_mul, zero_add]
  rw [ha]
  exact (plane_polar_lift _ _ (normalizedAngleClock_exp s)).symm

private theorem actualPolarTrack_length (t s : ℝ) :
    planeLength (actualPolarTrack t s) = polarInterpolatedRadius t s := by
  rw [actualPolarTrack, planeLength_polarPoint, abs_of_pos (polarInterpolatedRadius_pos t s)]

private theorem actualPolarTrack_nonzero (t s : ℝ) : actualPolarTrack t s ≠ 0 := by
  intro he
  have hr := polarInterpolatedRadius_pos t s
  have hl := actualPolarTrack_length t s
  rw [he, planeLength_zero] at hl
  linarith

private def polarTrackRectangle : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)

private theorem polarTrackRectangle_compact : IsCompact polarTrackRectangle := isCompact_Icc.prod isCompact_Icc

private theorem polarTrackRectangle_nonempty : polarTrackRectangle.Nonempty :=
  ⟨(0, 0), by constructor <;> norm_num⟩

private theorem exists_polarRadialBounds : ∃ m M : ℝ, 0 < m ∧ 1 ≤ M ∧
    ∀ p ∈ polarTrackRectangle, m ≤ polarInterpolatedRadius p.1 p.2 ∧ polarInterpolatedRadius p.1 p.2 ≤ M := by
  obtain ⟨pmin, _, hmin⟩ := polarTrackRectangle_compact.exists_isMinOn polarTrackRectangle_nonempty
    polarInterpolatedRadius_joint_smooth.continuous.continuousOn
  obtain ⟨pmax, _, hmax⟩ := polarTrackRectangle_compact.exists_isMaxOn polarTrackRectangle_nonempty
    polarInterpolatedRadius_joint_smooth.continuous.continuousOn
  refine ⟨polarInterpolatedRadius pmin.1 pmin.2, max 1 (polarInterpolatedRadius pmax.1 pmax.2),
    polarInterpolatedRadius_pos _ _, le_max_left _ _, ?_⟩
  intro p hp
  exact ⟨hmin hp, (hmax hp).trans (le_max_right _ _)⟩


-- 미검사 초안. m/M은 actualPolarTrack compact rectangle의 실제 최소·최대 출력으로 공급한다.
private theorem euclideanSquare_native_smooth : ContDiff ℝ ∞ euclideanSquare := euclideanSquare_smooth

private def polarAnnularCut (m M : ℝ) (p : Plane) : ℝ :=
  Real.smoothTransition ((euclideanSquare p - m ^ 2 / 4) / (m ^ 2 / 4)) *
    Real.smoothTransition ((4 * M ^ 2 - euclideanSquare p) / (2 * M ^ 2))

private theorem polarAnnularCut_smooth (m M : ℝ) : ContDiff ℝ ∞ (polarAnnularCut m M) :=
  (Real.smoothTransition.contDiff.comp ((euclideanSquare_native_smooth.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub euclideanSquare_native_smooth).div_const _))

private theorem polarAnnularCut_inner_zero (m M : ℝ) (hm : 0 < m) (p : Plane)
    (hp : euclideanSquare p ≤ m ^ 2 / 4) : polarAnnularCut m M p = 0 := by
  have hd : 0 < m ^ 2 / 4 := div_pos (sq_pos_of_pos hm) (by norm_num)
  have ha : (euclideanSquare p - m ^ 2 / 4) / (m ^ 2 / 4) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp) hd.le
  rw [polarAnnularCut, Real.smoothTransition.zero_of_nonpos ha, zero_mul]

private theorem polarAnnularCut_outer_zero (m M : ℝ) (hM : 0 < M) (p : Plane)
    (hp : 4 * M ^ 2 ≤ euclideanSquare p) : polarAnnularCut m M p = 0 := by
  have hd : 0 < 2 * M ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hM)
  have ha : (4 * M ^ 2 - euclideanSquare p) / (2 * M ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp) hd.le
  rw [polarAnnularCut, Real.smoothTransition.zero_of_nonpos ha, mul_zero]

private theorem polarAnnularCut_one (m M : ℝ) (hm : 0 < m) (hM : 0 < M) (p : Plane)
    (hlo : m ^ 2 / 2 ≤ euclideanSquare p) (hhi : euclideanSquare p ≤ 2 * M ^ 2) :
    polarAnnularCut m M p = 1 := by
  have hdm : 0 < m ^ 2 / 4 := div_pos (sq_pos_of_pos hm) (by norm_num)
  have hdM : 0 < 2 * M ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hM)
  have ha : 1 ≤ (euclideanSquare p - m ^ 2 / 4) / (m ^ 2 / 4) := by
    apply (le_div_iff₀ hdm).mpr
    linarith
  have hb : 1 ≤ (4 * M ^ 2 - euclideanSquare p) / (2 * M ^ 2) := by
    apply (le_div_iff₀ hdM).mpr
    linarith
  rw [polarAnnularCut, Real.smoothTransition.one_of_one_le ha, Real.smoothTransition.one_of_one_le hb, mul_one]

private theorem polarAnnularCut_origin_germ (m M : ℝ) (hm : 0 < m) : polarAnnularCut m M =ᶠ[𝓝 (0 : Plane)] 0 := by
  have hd : 0 < m ^ 2 / 4 := div_pos (sq_pos_of_pos hm) (by norm_num)
  have h0 : euclideanSquare (0 : Plane) = 0 := by simp [euclideanSquare]
  have hnear : ∀ᶠ p : Plane in 𝓝 0, euclideanSquare p < m ^ 2 / 4 :=
    euclideanSquare_native_smooth.continuous.continuousAt.eventually
      (isOpen_Iio.mem_nhds (by rwa [h0]))
  exact hnear.mono (fun p hp => polarAnnularCut_inner_zero m M hm p hp.le)


-- 미검사 초안. source에 삽입할 때 Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv import가 필요하다.
private theorem planeComplex_native_smooth : ContDiff ℝ ∞ planeComplex := by
  have he : planeComplex = (fun p : Plane => (p 0 : ℂ) + (p 1 : ℂ) * Complex.I) := by
    funext p
    apply Complex.ext <;> simp [planeComplex]
  rw [he]
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ (0 : Fin 2))).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ (1 : Fin 2))).mul contDiff_const)

private theorem planeComplex_nonzero (p : Plane) (hp : p ≠ 0) : planeComplex p ≠ 0 := by
  have h0 : planeComplex (0 : Plane) = 0 := rfl
  exact fun he => hp (planeComplex_injective (he.trans h0.symm))

private theorem planeComplex_negative (p : Plane) : planeComplex (-p) = -planeComplex p := rfl

private theorem complexArg_native_smoothAt (z : ℂ) (hz : z ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ Complex.arg z := by
  have hl : ContDiffAt ℝ ∞ Complex.log z :=
    (Complex.contDiffAt_log hz : ContDiffAt ℂ ∞ Complex.log z).restrict_scalars ℝ
  have hi : ContDiffAt ℝ ∞ (fun w : ℂ => (Complex.log w).im) z :=
    Complex.imCLM.contDiff.contDiffAt.comp z hl
  simpa only [Complex.log_im] using hi

private theorem planeArg_shift_exp (p : Plane) (hp : p ≠ 0) :
    Circle.exp (planeComplex p).arg = Circle.exp (Real.pi + (planeComplex (-p)).arg) := by
  rw [Circle.exp_add]
  apply Subtype.ext
  change (planeDirection p : ℂ) = (Circle.exp Real.pi : ℂ) * (planeDirection (-p) : ℂ)
  have hpi : (Circle.exp Real.pi : ℂ) = -1 := by
    rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  rw [hpi, planeDirection_normalized p hp, planeDirection_normalized (-p) (neg_ne_zero.mpr hp),
    planeLength_neg, planeComplex_negative]
  ring

private def planePeriodicCoefficient (f : ℝ × ℝ → ℝ) (q : ℝ × Plane) : ℝ :=
  f (q.1, (planeComplex q.2).arg)

/-- 원점 밖에서는 두 실제 log/arg 좌표와 주기성에서 native joint C∞를 공급한다. -/
private theorem planePeriodicCoefficient_smoothAt (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hperiod : ∀ t, Function.Periodic (fun θ => f (t, θ)) angularPeriod)
    (q : ℝ × Plane) (hq : q.2 ≠ 0) : ContDiffAt ℝ ∞ (planePeriodicCoefficient f) q := by
  have hz : planeComplex q.2 ≠ 0 := planeComplex_nonzero q.2 hq
  rcases Complex.mem_slitPlane_or_neg_mem_slitPlane hz with h | h
  · have ha : ContDiffAt ℝ ∞ (fun r : ℝ × Plane => (planeComplex r.2).arg) q :=
      ContDiffAt.comp (g := Complex.arg) (f := fun r : ℝ × Plane => planeComplex r.2) q
        (complexArg_native_smoothAt (planeComplex q.2) h)
        (planeComplex_native_smooth.comp contDiff_snd).contDiffAt
    exact hf.contDiffAt.comp q (contDiffAt_fst.prodMk ha)
  · change planeComplex (-q.2) ∈ Complex.slitPlane at h
    have hzsm : ContDiff ℝ ∞ (fun r : ℝ × Plane => planeComplex (-r.2)) :=
      planeComplex_native_smooth.comp contDiff_snd.neg
    have ha : ContDiffAt ℝ ∞ (fun r : ℝ × Plane => (planeComplex (-r.2)).arg) q :=
      ContDiffAt.comp (g := Complex.arg) (f := fun r : ℝ × Plane => planeComplex (-r.2)) q
        (complexArg_native_smoothAt (planeComplex (-q.2)) h) hzsm.contDiffAt
    have hs : ContDiffAt ℝ ∞ (fun r : ℝ × Plane => f (r.1, Real.pi + (planeComplex (-r.2)).arg)) q :=
      hf.contDiffAt.comp q (contDiffAt_fst.prodMk (contDiffAt_const.add ha))
    apply hs.congr_of_eventuallyEq
    have hne : ∀ᶠ r : ℝ × Plane in 𝓝 q, r.2 ≠ 0 :=
      continuous_snd.continuousAt.eventually (isOpen_compl_singleton.mem_nhds hq)
    filter_upwards [hne] with r hr
    exact periodicCoefficient_exp_congr f hperiod r.1 _ _ (planeArg_shift_exp r.2 hr)

private def polarPlaneAngleVelocity (t : ℝ) (p : Plane) : ℝ := planePeriodicCoefficient polarAngleVelocity (t, p)
private def polarPlaneRadiusVelocity (t : ℝ) (p : Plane) : ℝ := planePeriodicCoefficient polarRadiusVelocity (t, p)

private theorem polarPlaneAngleVelocity_smoothAt (q : ℝ × Plane) (hq : q.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun r : ℝ × Plane => polarPlaneAngleVelocity r.1 r.2) q :=
  planePeriodicCoefficient_smoothAt polarAngleVelocity polarAngleVelocity_smooth polarAngleVelocity_periodic q hq

private theorem polarPlaneRadiusVelocity_smoothAt (q : ℝ × Plane) (hq : q.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun r : ℝ × Plane => polarPlaneRadiusVelocity r.1 r.2) q :=
  planePeriodicCoefficient_smoothAt polarRadiusVelocity polarRadiusVelocity_smooth polarRadiusVelocity_periodic q hq


-- 미검사 초안. fixedBsector는 기존 open Set Circle 그대로이며 연결된 angular interval로 가정하지 않는다.
private theorem normalizedAngle_fixedBsector (v : ℝ) (hv : v ∈ Icc (-1 / 2 : ℝ) (1 / 2))
    (hsector : modelDirection v ∈ fixedBsector) : normalizedAngleClock v = modelAngleClock v := by
  by_cases hm : v = -1 / 2
  · rw [hm, normalizedAngleClock_anchors.1, modelAngleClock_minus_anchor]
  by_cases hp : v = 1 / 2
  · rw [hp, normalizedAngleClock_anchors.2, modelAngleClock_plus_anchor]
  have hlo : (-1 / 2 : ℝ) < v := lt_of_le_of_ne hv.1 (Ne.symm hm)
  have hnlo : -Real.pi < normalizedAngleClock v := by
    rw [← normalizedAngleClock_anchors.1]
    exact normalizedAngleClock_strictMonoOn (by norm_num) hv hlo
  have hmlo : -Real.pi < modelAngleClock v := by
    rw [← modelAngleClock_minus_anchor]
    exact modelAngleClock_strictMonoOn (by norm_num) hv hlo
  have hnmem : normalizedAngleClock v ∈ Icc (-Real.pi) Real.pi := by
    rw [← normalizedAngleClock_image]
    exact mem_image_of_mem _ hv
  have hmmem : modelAngleClock v ∈ Icc (-Real.pi) Real.pi := by
    rw [← modelAngleClock_image]
    exact mem_image_of_mem _ hv
  have he : Circle.exp (normalizedAngleClock v) = Circle.exp (modelAngleClock v) := by
    rw [normalizedAngleClock_exp, modelAngleClock_exp, normalizedLoop_fixedBsector v hv hsector]
    rfl
  have ha := congrArg (fun z : Circle => Complex.arg (z : ℂ)) he
  simpa only [Circle.arg_exp hnlo hnmem.2, Circle.arg_exp hmlo hmmem.2] using ha

private theorem polarDifference_fixedBsector (v : ℝ) (hv : v ∈ Icc (-1 / 2 : ℝ) (1 / 2))
    (hsector : modelDirection v ∈ fixedBsector) : polarAngleDifference v = 0 ∧ polarLogRadiusDifference v = 0 := by
  constructor
  · simp only [polarAngleDifference, normalizedAngle_fixedBsector v hv hsector, sub_self]
  · simp only [polarLogRadiusDifference, normalizedLoop_fixedBsector v hv hsector, sub_self]

private theorem polarVelocity_fixedBsector_closed (t θ : ℝ) (hθ : θ ∈ Icc (-Real.pi) Real.pi)
    (hsector : Circle.exp θ ∈ fixedBsector) : polarAngleVelocity (t, θ) = 0 ∧ polarRadiusVelocity (t, θ) = 0 := by
  let v := angularInverseReal 0 θ
  have hv : v ∈ Icc (-1 / 2 : ℝ) (1 / 2) := angularInverseReal_bounds 0 θ
  have hclock : modelAngleClock v = θ := by
    have he := angularInverseReal_equation 0 θ hθ
    simpa only [angularBlend, Real.smoothTransition.zero, sub_zero, one_mul, zero_mul, add_zero] using he
  have hdir : modelDirection v = Circle.exp θ :=
    (modelAngleClock_exp v).symm.trans (congrArg Circle.exp hclock)
  have hsectorv : modelDirection v ∈ fixedBsector := by rw [hdir]; exact hsector
  have hdiff := polarDifference_fixedBsector v hv hsectorv
  have hangle := normalizedAngle_fixedBsector v hv hsectorv
  have hblend : angularBlend t v = θ := by
    simp only [angularBlend, hangle, hclock]
    ring
  constructor
  · rw [← hblend, polarAngleVelocity_tracking t v hv]
    exact hdiff.1
  · rw [← hblend, polarRadiusVelocity_tracking t v hv]
    exact hdiff.2

private theorem polarVelocity_fixedBsector (t ψ : ℝ) (hsector : Circle.exp ψ ∈ fixedBsector) :
    polarAngleVelocity (t, ψ) = 0 ∧ polarRadiusVelocity (t, ψ) = 0 := by
  let θ := toIcoMod angularPeriod_pos (-Real.pi) ψ
  let n := toIcoDiv angularPeriod_pos (-Real.pi) ψ
  have hmem := toIcoMod_mem_Ico angularPeriod_pos (-Real.pi) ψ
  change θ ∈ Ico (-Real.pi) (-Real.pi + angularPeriod) at hmem
  have hθ : θ ∈ Icc (-Real.pi) Real.pi :=
    ⟨hmem.1, by dsimp only [angularPeriod] at hmem; linarith [hmem.2]⟩
  have he : ψ = θ + n • angularPeriod := (toIcoMod_add_toIcoDiv_zsmul angularPeriod_pos (-Real.pi) ψ).symm
  have hexp : Circle.exp ψ = Circle.exp θ := by
    apply Circle.exp_eq_exp.mpr
    refine ⟨n, ?_⟩
    simpa only [angularPeriod, zsmul_eq_mul, mul_assoc] using he
  have hs : Circle.exp θ ∈ fixedBsector := by rw [← hexp]; exact hsector
  have hzero := polarVelocity_fixedBsector_closed t θ hθ hs
  constructor
  · have ha : polarAngleVelocity (t, ψ) = polarAngleVelocity (t, θ) := by
      rw [he]
      exact (polarAngleVelocity_periodic t).zsmul n θ
    exact ha.trans hzero.1
  · have ha : polarRadiusVelocity (t, ψ) = polarRadiusVelocity (t, θ) := by
      rw [he]
      exact (polarRadiusVelocity_periodic t).zsmul n θ
    exact ha.trans hzero.2


private def polarInnerRadius : ℝ := exists_polarRadialBounds.choose
private def polarOuterRadius : ℝ := exists_polarRadialBounds.choose_spec.choose

private theorem polarRadialBounds : 0 < polarInnerRadius ∧ 1 ≤ polarOuterRadius ∧
    ∀ p ∈ polarTrackRectangle, polarInnerRadius ≤ polarInterpolatedRadius p.1 p.2 ∧
      polarInterpolatedRadius p.1 p.2 ≤ polarOuterRadius :=
  exists_polarRadialBounds.choose_spec.choose_spec

private theorem polarOuterRadius_pos : 0 < polarOuterRadius := lt_of_lt_of_le (by norm_num) polarRadialBounds.2.1

private def polarCut : Plane → ℝ := polarAnnularCut polarInnerRadius polarOuterRadius
private theorem polarCut_smooth : ContDiff ℝ ∞ polarCut := polarAnnularCut_smooth _ _
private theorem polarCut_origin_germ : polarCut =ᶠ[𝓝 (0 : Plane)] 0 :=
  polarAnnularCut_origin_germ _ _ polarRadialBounds.1

private theorem polarTrack_square (t s : ℝ) :
    euclideanSquare (actualPolarTrack t s) = (polarInterpolatedRadius t s) ^ 2 := by
  have he : (planeLength (actualPolarTrack t s)) ^ 2 = euclideanSquare (actualPolarTrack t s) :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [actualPolarTrack_length] at he
  exact he.symm

private theorem polarCut_one_on_track (t s : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) : polarCut (actualPolarTrack t s) = 1 := by
  have hbounds := polarRadialBounds.2.2 (t, s) ⟨ht, hs⟩
  have hR := polarInterpolatedRadius_pos t s
  apply polarAnnularCut_one _ _ polarRadialBounds.1 polarOuterRadius_pos
  · rw [polarTrack_square]
    nlinarith [mul_nonneg (sub_nonneg.mpr hbounds.1) (add_nonneg hR.le polarRadialBounds.1.le)]
  · rw [polarTrack_square]
    nlinarith [mul_nonneg (sub_nonneg.mpr hbounds.2) (add_nonneg polarOuterRadius_pos.le hR.le)]

private def polarQuarterTurn (p : Plane) : Plane := ![-p 1, p 0]
private theorem polarQuarterTurn_smooth : ContDiff ℝ ∞ polarQuarterTurn := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun p : Plane => -p 1)
    fun_prop
  · change ContDiff ℝ ∞ (fun p : Plane => p 0)
    fun_prop

private theorem polarTimeDerivative_smooth : ContDiff ℝ ∞ (deriv Real.smoothTransition) :=
  (Real.smoothTransition.contDiff : ContDiff ℝ (∞ + 1) Real.smoothTransition).deriv'

private def polarPlaneField (q : ℝ × Plane) : Plane :=
  (deriv Real.smoothTransition q.1 * polarCut q.2) •
    (polarPlaneRadiusVelocity q.1 q.2 • q.2 + polarPlaneAngleVelocity q.1 q.2 • polarQuarterTurn q.2)

private theorem polarPlaneField_joint_smooth : ContDiff ℝ ∞ polarPlaneField := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hq : q.2 = 0
  · have hg : polarCut =ᶠ[𝓝 q.2] 0 := by rw [hq]; exact polarCut_origin_germ
    have hnear : ∀ᶠ r : ℝ × Plane in 𝓝 q, polarCut r.2 = 0 :=
      continuous_snd.continuousAt.eventually hg
    have he : polarPlaneField =ᶠ[𝓝 q] (fun _ => (0 : Plane)) := by
      filter_upwards [hnear] with r hr
      simp only [polarPlaneField, hr, mul_zero, zero_smul]
    exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ × Plane => (0 : Plane)) q).congr_of_eventuallyEq he
  · exact ((polarTimeDerivative_smooth.comp contDiff_fst).contDiffAt.mul
      (polarCut_smooth.comp contDiff_snd).contDiffAt).smul
      (((polarPlaneRadiusVelocity_smoothAt q hq).smul contDiffAt_snd).add
        ((polarPlaneAngleVelocity_smoothAt q hq).smul
          (polarQuarterTurn_smooth.comp contDiff_snd).contDiffAt))

private def polarFieldBox : Set Plane :=
  Icc (fun _ => -2 * polarOuterRadius) (fun _ => 2 * polarOuterRadius)

private theorem polarFieldBox_compact : IsCompact polarFieldBox := isCompact_Icc

private theorem polarCut_ne_zero_bounds (p : Plane) (hp : polarCut p ≠ 0) : p ∈ polarFieldBox := by
  have hsq : euclideanSquare p < 4 * polarOuterRadius ^ 2 := by
    by_contra hn
    exact hp (polarAnnularCut_outer_zero _ _ polarOuterRadius_pos p (le_of_not_gt hn))
  have hi : ∀ i : Fin 2, |p i| ≤ 2 * polarOuterRadius := by
    intro i
    have hsqi : (p i) ^ 2 ≤ (2 * polarOuterRadius) ^ 2 := by
      fin_cases i
      · change (p 0) ^ 2 ≤ (2 * polarOuterRadius) ^ 2
        dsimp only [euclideanSquare] at hsq
        nlinarith [sq_nonneg (p 1)]
      · change (p 1) ^ 2 ≤ (2 * polarOuterRadius) ^ 2
        dsimp only [euclideanSquare] at hsq
        nlinarith [sq_nonneg (p 0)]
    apply (sq_le_sq₀ (abs_nonneg (p i)) (mul_nonneg (by norm_num) polarOuterRadius_pos.le)).mp
    simpa only [sq_abs] using hsqi
  exact ⟨fun i => by simpa only [neg_mul] using (abs_le.mp (hi i)).1,
    fun i => (abs_le.mp (hi i)).2⟩

private theorem polarPlaneField_joint_compact : HasCompactSupport polarPlaneField := by
  let K := tsupport (deriv Real.smoothTransition) ×ˢ polarFieldBox
  have hK : IsCompact K := transition_deriv_compact.prod polarFieldBox_compact
  have hs : Function.support polarPlaneField ⊆ K := by
    intro q hq
    have ht : deriv Real.smoothTransition q.1 ≠ 0 := by
      intro he
      exact hq (by simp only [polarPlaneField, he, zero_mul, zero_smul])
    have hc : polarCut q.2 ≠ 0 := by
      intro he
      exact hq (by simp only [polarPlaneField, he, mul_zero, zero_smul])
    exact ⟨subset_tsupport _ ht, polarCut_ne_zero_bounds q.2 hc⟩
  have hts : tsupport polarPlaneField ⊆ K := closure_minimal hs hK.isClosed
  exact hK.of_isClosed_subset (isClosed_tsupport polarPlaneField) hts

private theorem polarPlaneField_origin (t : ℝ) : polarPlaneField (t, (0 : Plane)) = 0 := by
  have hc : polarCut (0 : Plane) = 0 := polarCut_origin_germ.self_of_nhds
  simp only [polarPlaneField, hc, mul_zero, zero_smul]

private theorem polarPlaneField_fixedBsector (t : ℝ) (p : Plane) (hp : planeDirection p ∈ fixedBsector) :
    polarPlaneField (t, p) = 0 := by
  have he := polarVelocity_fixedBsector t (planeComplex p).arg hp
  simp only [polarPlaneField, polarPlaneRadiusVelocity, polarPlaneAngleVelocity, planePeriodicCoefficient,
    he.1, he.2, zero_smul, add_zero, smul_zero]

private def polarPlaneFlow (t : ℝ) : Plane ≃ₘ[ℝ] Plane :=
  ParametricLocalMotion.flowDiffeomorph polarPlaneField polarPlaneField_joint_smooth polarPlaneField_joint_compact t

private theorem polarPlaneFlow_joint_smooth : ContDiff ℝ ∞ (fun q : ℝ × Plane => polarPlaneFlow q.1 q.2) :=
  ParametricLocalMotion.flowDiffeomorph_contDiff polarPlaneField polarPlaneField_joint_smooth polarPlaneField_joint_compact

private theorem polarPlaneFlow_joint_inverse_smooth :
    ContDiff ℝ ∞ (fun q : ℝ × Plane => (polarPlaneFlow q.1).symm q.2) :=
  ParametricLocalMotion.flowDiffeomorph_inverse_contDiff polarPlaneField polarPlaneField_joint_smooth polarPlaneField_joint_compact

private theorem polarPlaneFlow_zero : polarPlaneFlow 0 = Diffeomorph.refl 𝓘(ℝ, Plane) Plane ∞ :=
  ParametricLocalMotion.flowDiffeomorph_zero polarPlaneField polarPlaneField_joint_smooth polarPlaneField_joint_compact

private theorem polarPlaneFlow_stationary (p : Plane) (hp : ∀ t, polarPlaneField (t, p) = 0) (t : ℝ) :
    polarPlaneFlow t p = p := by
  have hzero : (0 : ℝ) ∈ Ioo (-|t| - 1) (|t| + 1) := by
    constructor <;> linarith [abs_nonneg t]
  have ht : t ∈ Icc (-|t| - 1) (|t| + 1) := by
    constructor <;> linarith [neg_abs_le t, le_abs_self t]
  exact ParametricLocalMotion.normedFlow_eq_solution_on_interval polarPlaneField
    polarPlaneField_joint_smooth polarPlaneField_joint_compact hzero (γ := fun _ => p)
    (fun u _ => by simpa only [hp u] using hasDerivAt_const u p) ht

private theorem polarPlaneFlow_origin (t : ℝ) : polarPlaneFlow t (0 : Plane) = 0 :=
  polarPlaneFlow_stationary 0 polarPlaneField_origin t

private theorem polarPlaneFlow_fixedBsector (t : ℝ) (p : Plane) (hp : planeDirection p ∈ fixedBsector) :
    polarPlaneFlow t p = p := polarPlaneFlow_stationary p (fun u => polarPlaneField_fixedBsector u p hp) t
-- 미검사 새 강화 출력. 기존83 chosen motion을 수정하거나 이 새 흐름과 같다고 가정하지 않는다.
private theorem exists_kappaEulerianField : ∃ Z : ℝ × Plane → Plane,
    ContDiff ℝ ∞ Z ∧ HasCompactSupport Z ∧ tsupport Z ⊆ (univ : Set ℝ) ×ˢ ({0} : Set Plane)ᶜ ∧
      ∀ t s, HasDerivAt (fun u => kappaTrack (u, s)) (Z (t, kappaTrack (t, s))) t :=
  exists_supported_affine12_velocity kappaTrack_smooth kappaTrack_tail kappaTrack_RegularFamily
    kappaTrack_fixed_fibres kappaTrack_left kappaTrack_right 12 ({0} : Set Plane)ᶜ isOpen_compl_singleton
    kappaTrack_fixed (fun t _ s _ => kappaTrack_avoids_origin t s)

private def kappaEulerianField : ℝ × Plane → Plane := exists_kappaEulerianField.choose
private theorem kappaEulerianField_smooth : ContDiff ℝ ∞ kappaEulerianField := exists_kappaEulerianField.choose_spec.1
private theorem kappaEulerianField_compact : HasCompactSupport kappaEulerianField := exists_kappaEulerianField.choose_spec.2.1
private theorem kappaEulerianField_support : tsupport kappaEulerianField ⊆ (univ : Set ℝ) ×ˢ ({0} : Set Plane)ᶜ :=
  exists_kappaEulerianField.choose_spec.2.2.1
private theorem kappaEulerianField_tracks (t s : ℝ) :
    HasDerivAt (fun u => kappaTrack (u, s)) (kappaEulerianField (t, kappaTrack (t, s))) t :=
  exists_kappaEulerianField.choose_spec.2.2.2 t s

private def kappaExplicitFlow (t : ℝ) : Plane ≃ₘ[ℝ] Plane :=
  ParametricLocalMotion.flowDiffeomorph kappaEulerianField kappaEulerianField_smooth kappaEulerianField_compact t

private theorem kappaExplicitFlow_joint_smooth :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => kappaExplicitFlow p.1 p.2) :=
  ParametricLocalMotion.flowDiffeomorph_contDiff kappaEulerianField kappaEulerianField_smooth kappaEulerianField_compact

private theorem kappaExplicitFlow_joint_inverse_smooth :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => (kappaExplicitFlow p.1).symm p.2) :=
  ParametricLocalMotion.flowDiffeomorph_inverse_contDiff kappaEulerianField kappaEulerianField_smooth kappaEulerianField_compact

private theorem kappaExplicitFlow_zero : kappaExplicitFlow 0 = Diffeomorph.refl 𝓘(ℝ, Plane) Plane ∞ :=
  ParametricLocalMotion.flowDiffeomorph_zero kappaEulerianField kappaEulerianField_smooth kappaEulerianField_compact

private theorem kappaExplicitFlow_tracking (t s : ℝ) :
    kappaExplicitFlow t (kappaTrack (0, s)) = kappaTrack (t, s) := by
  have hzero : (0 : ℝ) ∈ Ioo (-|t| - 1) (|t| + 1) := by
    constructor <;> linarith [abs_nonneg t]
  have ht : t ∈ Icc (-|t| - 1) (|t| + 1) := by
    constructor <;> linarith [neg_abs_le t, le_abs_self t]
  exact ParametricLocalMotion.normedFlow_eq_solution_on_interval kappaEulerianField
    kappaEulerianField_smooth kappaEulerianField_compact hzero
    (fun u _ => kappaEulerianField_tracks u s) ht

private def kappaExplicitSupport : Set Plane := normedTimeFlowSupport kappaEulerianField
private theorem kappaExplicitSupport_compact : IsCompact kappaExplicitSupport :=
  normedTimeFlowSupport_isCompact kappaEulerianField kappaEulerianField_compact

private theorem kappaExplicitSupport_excludes_origin : (0 : Plane) ∉ kappaExplicitSupport := by
  rintro ⟨p, hp, he⟩
  have hmem := (kappaEulerianField_support hp).2
  exact hmem he

private theorem kappaExplicitFlow_origin (t : ℝ) : kappaExplicitFlow t (0 : Plane) = 0 :=
  normedTimeDependentFlow_eq_self kappaEulerianField kappaEulerianField_smooth kappaEulerianField_compact
    kappaExplicitSupport_excludes_origin t

private theorem kappaExplicitFlow_outside (t : ℝ) (p : Plane) (hp : p ∉ kappaExplicitSupport) :
    kappaExplicitFlow t p = p :=
  normedTimeDependentFlow_eq_self kappaEulerianField kappaEulerianField_smooth kappaEulerianField_compact hp t


private theorem actualPolarTrack_left (t s : ℝ) (ht : t ≤ 0) : actualPolarTrack t s = actualPolarTrack 0 s := by
  simp only [actualPolarTrack, polarInterpolatedRadius, angularBlend, Real.smoothTransition.zero_of_nonpos ht,
    Real.smoothTransition.zero]

private theorem actualPolarTrack_right (t s : ℝ) (ht : 1 ≤ t) : actualPolarTrack t s = actualPolarTrack 1 s := by
  simp only [actualPolarTrack, polarInterpolatedRadius, angularBlend, Real.smoothTransition.one_of_one_le ht,
    Real.smoothTransition.one]

private theorem polarCut_one_on_whole_track (t s : ℝ) (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    polarCut (actualPolarTrack t s) = 1 := by
  by_cases ht0 : t ≤ 0
  · rw [actualPolarTrack_left t s ht0]
    exact polarCut_one_on_track 0 s (by norm_num) hs
  by_cases ht1 : 1 ≤ t
  · rw [actualPolarTrack_right t s ht1]
    exact polarCut_one_on_track 1 s (by norm_num) hs
  exact polarCut_one_on_track t s ⟨(le_of_not_ge ht0), (le_of_not_ge ht1)⟩ hs

private theorem polarInterpolatedRadius_hasDerivAt (t s : ℝ) :
    HasDerivAt (fun u => polarInterpolatedRadius u s)
      (deriv Real.smoothTransition t * polarLogRadiusDifference s * polarInterpolatedRadius t s) t := by
  have ht : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
    ((Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).differentiable (by simp) t).hasDerivAt
  have he := ((ht.mul_const (polarLogRadiusDifference s)).exp).const_mul
    (planeLength (affinePlane (riTemplate afterTime 0 s)))
  convert he using 1
  · rfl
  · dsimp only [polarInterpolatedRadius]
    ring

private theorem angularBlend_time_hasDerivAt (t s : ℝ) :
    HasDerivAt (fun u => angularBlend u s) (deriv Real.smoothTransition t * polarAngleDifference s) t := by
  have ht : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
    ((Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).differentiable (by simp) t).hasDerivAt
  have he := (((hasDerivAt_const t (1 : ℝ)).sub ht).mul_const (modelAngleClock s)).add
    (ht.mul_const (normalizedAngleClock s))
  change HasDerivAt (fun u => angularBlend u s)
    ((0 - deriv Real.smoothTransition t) * modelAngleClock s +
      deriv Real.smoothTransition t * normalizedAngleClock s) t at he
  convert he using 1
  dsimp only [polarAngleDifference]
  ring

private theorem actualPolarTrack_hasDerivAt (t s : ℝ) :
    HasDerivAt (fun u => actualPolarTrack u s)
      (deriv Real.smoothTransition t •
        (polarLogRadiusDifference s • actualPolarTrack t s +
          polarAngleDifference s • polarQuarterTurn (actualPolarTrack t s))) t := by
  have hr := polarInterpolatedRadius_hasDerivAt t s
  have ha := angularBlend_time_hasDerivAt t s
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt (fun u => polarInterpolatedRadius u s * Real.cos (angularBlend u s))
      (deriv Real.smoothTransition t *
        (polarLogRadiusDifference s * (polarInterpolatedRadius t s * Real.cos (angularBlend t s)) +
          polarAngleDifference s * (-(polarInterpolatedRadius t s * Real.sin (angularBlend t s))))) t
    have he := hr.mul ((Real.hasDerivAt_cos (angularBlend t s)).comp t ha)
    change HasDerivAt (fun u => polarInterpolatedRadius u s * Real.cos (angularBlend u s))
      (deriv Real.smoothTransition t * polarLogRadiusDifference s * polarInterpolatedRadius t s *
        Real.cos (angularBlend t s) + polarInterpolatedRadius t s *
        (-Real.sin (angularBlend t s) * (deriv Real.smoothTransition t * polarAngleDifference s))) t at he
    convert he using 1
    ring
  · change HasDerivAt (fun u => polarInterpolatedRadius u s * Real.sin (angularBlend u s))
      (deriv Real.smoothTransition t *
        (polarLogRadiusDifference s * (polarInterpolatedRadius t s * Real.sin (angularBlend t s)) +
          polarAngleDifference s * (polarInterpolatedRadius t s * Real.cos (angularBlend t s)))) t
    have he := hr.mul ((Real.hasDerivAt_sin (angularBlend t s)).comp t ha)
    change HasDerivAt (fun u => polarInterpolatedRadius u s * Real.sin (angularBlend u s))
      (deriv Real.smoothTransition t * polarLogRadiusDifference s * polarInterpolatedRadius t s *
        Real.sin (angularBlend t s) + polarInterpolatedRadius t s *
        (Real.cos (angularBlend t s) * (deriv Real.smoothTransition t * polarAngleDifference s))) t at he
    convert he using 1
    ring

private theorem actualPolarTrack_direction (t s : ℝ) :
    planeDirection (actualPolarTrack t s) = Circle.exp (angularBlend t s) :=
  planeDirection_polarPoint _ _ (polarInterpolatedRadius_pos t s)

private theorem polarPlaneVelocity_on_track (t s : ℝ) (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    polarPlaneAngleVelocity t (actualPolarTrack t s) = polarAngleDifference s ∧
      polarPlaneRadiusVelocity t (actualPolarTrack t s) = polarLogRadiusDifference s := by
  have he : Circle.exp (planeComplex (actualPolarTrack t s)).arg = Circle.exp (angularBlend t s) :=
    actualPolarTrack_direction t s
  constructor
  · exact (periodicCoefficient_exp_congr polarAngleVelocity polarAngleVelocity_periodic t _ _ he).trans
      (polarAngleVelocity_tracking t s hs)
  · exact (periodicCoefficient_exp_congr polarRadiusVelocity polarRadiusVelocity_periodic t _ _ he).trans
      (polarRadiusVelocity_tracking t s hs)

private theorem actualPolarTrack_field_hasDerivAt (t s : ℝ) (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    HasDerivAt (fun u => actualPolarTrack u s) (polarPlaneField (t, actualPolarTrack t s)) t := by
  have he := polarPlaneVelocity_on_track t s hs
  rw [polarPlaneField, polarCut_one_on_whole_track t s hs, mul_one, he.1, he.2]
  exact actualPolarTrack_hasDerivAt t s

private theorem polarPlaneFlow_tracking (t s : ℝ) (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    polarPlaneFlow t (affinePlane (riTemplate afterTime 0 s)) = actualPolarTrack t s := by
  have hzero : (0 : ℝ) ∈ Ioo (-|t| - 1) (|t| + 1) := by
    constructor <;> linarith [abs_nonneg t]
  have ht : t ∈ Icc (-|t| - 1) (|t| + 1) := by
    constructor <;> linarith [neg_abs_le t, le_abs_self t]
  have he := ParametricLocalMotion.normedFlow_eq_solution_on_interval polarPlaneField
    polarPlaneField_joint_smooth polarPlaneField_joint_compact hzero (γ := fun u => actualPolarTrack u s)
    (fun u _ => actualPolarTrack_field_hasDerivAt u s hs) ht
  rwa [actualPolarTrack_zero] at he

private theorem polarPlaneFlow_final_matching (s : ℝ) (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    polarPlaneFlow 1 (affinePlane (riTemplate afterTime 0 s)) = normalizedLoop s := by
  rw [polarPlaneFlow_tracking 1 s hs, actualPolarTrack_one]

private theorem planeLinearMap_columns (D : Plane →L[ℝ] Plane) (h : Plane) :
    D h = h 0 • D ![(1 : ℝ), 0] + h 1 • D ![0, (1 : ℝ)] := by
  have hs : h = h 0 • ![(1 : ℝ), 0] + h 1 • ![0, (1 : ℝ)] := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hs, map_add, map_smul, map_smul]

private theorem planeLinearMap_det_ne_zero (D : Plane →L[ℝ] Plane) (hD : Injective D) :
    det2 (D ![(1 : ℝ), 0]) (D ![0, (1 : ℝ)]) ≠ 0 := by
  intro hd
  let v := D ![(1 : ℝ), 0]
  let w := D ![0, (1 : ℝ)]
  change det2 v w = 0 at hd
  have hk : D ![w 0, -v 0] = 0 := by
    rw [planeLinearMap_columns]
    ext i
    fin_cases i
    · change w 0 * v 0 + (-v 0) * w 0 = 0
      ring
    · change w 0 * v 1 + (-v 0) * w 1 = 0
      dsimp only [det2] at hd
      nlinarith [hd]
  have hz : (![w 0, -v 0] : Plane) = 0 := hD (hk.trans (map_zero D).symm)
  have hw0 : w 0 = 0 := by
    have h := congrArg (fun p : Plane => p 0) hz
    exact h
  have hv0 : v 0 = 0 := by
    have h := congrArg (fun p : Plane => p 1) hz
    change -v 0 = 0 at h
    exact neg_eq_zero.mp h
  have hk' : D ![w 1, -v 1] = 0 := by
    rw [planeLinearMap_columns]
    ext i
    fin_cases i
    · change w 1 * v 0 + (-v 1) * w 0 = 0
      rw [hw0, hv0]
      ring
    · change w 1 * v 1 + (-v 1) * w 1 = 0
      ring
  have hz' : (![w 1, -v 1] : Plane) = 0 := hD (hk'.trans (map_zero D).symm)
  have hv1 : v 1 = 0 := by
    have h := congrArg (fun p : Plane => p 1) hz'
    change -v 1 = 0 at h
    exact neg_eq_zero.mp h
  have hv : D ![(1 : ℝ), 0] = 0 := by
    change v = 0
    ext i
    fin_cases i
    · exact hv0
    · exact hv1
  have hb : (![(1 : ℝ), 0] : Plane) = 0 := hD (hv.trans (map_zero D).symm)
  have hc := congrArg (fun p : Plane => p 0) hb
  norm_num at hc

private theorem nativePlaneDiffeomorph_derivative_injective (F : Plane ≃ₘ[ℝ] Plane)
    (hf : ContDiff ℝ ∞ (F : Plane → Plane)) (hg : ContDiff ℝ ∞ (F.symm : Plane → Plane)) (p : Plane) :
    Injective (fderiv ℝ (F : Plane → Plane) p) := by
  have hforward := (hf.differentiable (by simp) p).hasFDerivAt
  have hinverse := (hg.differentiable (by simp) (F p)).hasFDerivAt
  have hcomp := hinverse.comp p hforward
  have hfun : (F.symm : Plane → Plane) ∘ (F : Plane → Plane) = id := by
    funext q
    exact F.symm_apply_apply q
  rw [hfun] at hcomp
  have he := hcomp.unique (hasFDerivAt_id p)
  have hleft : ∀ v : Plane,
      fderiv ℝ (F.symm : Plane → Plane) (F p) (fderiv ℝ (F : Plane → Plane) p v) = v := by
    intro v
    have h := congrArg (fun D : Plane →L[ℝ] Plane => D v) he
    exact h
  intro x y hxy
  have h := congrArg (fun v : Plane => fderiv ℝ (F.symm : Plane → Plane) (F p) v) hxy
  rwa [hleft, hleft] at h

private def nativePlaneJacobian (F : ℝ → Plane ≃ₘ[ℝ] Plane) (t : ℝ) (p : Plane) : ℝ :=
  det2 (fderiv ℝ (fun q : Plane => F t q) p ![(1 : ℝ), 0])
    (fderiv ℝ (fun q : Plane => F t q) p ![0, (1 : ℝ)])

private theorem nativePlaneFamily_fderiv_column (F : ℝ → Plane ≃ₘ[ℝ] Plane)
    (hf : ContDiff ℝ ∞ (fun q : ℝ × Plane => F q.1 q.2)) (t : ℝ) (p v : Plane) :
    fderiv ℝ (fun q : Plane => F t q) p v =
      fderiv ℝ (fun q : ℝ × Plane => F q.1 q.2) (t, p) (0, v) := by
  have hforward := (hf.differentiable (by simp) (t, p)).hasFDerivAt
  have hinner : HasFDerivAt (fun q : Plane => (t, q))
      ((0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane)) p :=
    (hasFDerivAt_const t p).prodMk (hasFDerivAt_id p)
  have hc := hforward.comp p hinner
  change HasFDerivAt (fun q : Plane => F t q) _ p at hc
  rw [hc.fderiv]
  rfl

private theorem nativePlaneJacobian_joint_continuous (F : ℝ → Plane ≃ₘ[ℝ] Plane)
    (hf : ContDiff ℝ ∞ (fun q : ℝ × Plane => F q.1 q.2)) :
    Continuous (fun q : ℝ × Plane => nativePlaneJacobian F q.1 q.2) := by
  have hc0 : Continuous (fun q : ℝ × Plane =>
      fderiv ℝ (fun r : ℝ × Plane => F r.1 r.2) q (0, (![(1 : ℝ), 0] : Plane))) :=
    (hf.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)
  have hc1 : Continuous (fun q : ℝ × Plane =>
      fderiv ℝ (fun r : ℝ × Plane => F r.1 r.2) q (0, (![0, (1 : ℝ)] : Plane))) :=
    (hf.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)
  have he : (fun q : ℝ × Plane => nativePlaneJacobian F q.1 q.2) =
      (fun q : ℝ × Plane => det2
        (fderiv ℝ (fun r : ℝ × Plane => F r.1 r.2) q (0, (![(1 : ℝ), 0] : Plane)))
        (fderiv ℝ (fun r : ℝ × Plane => F r.1 r.2) q (0, (![0, (1 : ℝ)] : Plane)))) := by
    funext q
    dsimp only [nativePlaneJacobian]
    rw [nativePlaneFamily_fderiv_column F hf, nativePlaneFamily_fderiv_column F hf]
  rw [he]
  exact (((continuous_apply (0 : Fin 2)).comp hc0).mul ((continuous_apply (1 : Fin 2)).comp hc1)).sub
    (((continuous_apply (1 : Fin 2)).comp hc0).mul ((continuous_apply (0 : Fin 2)).comp hc1))

private theorem nativePlaneJacobian_ne_zero (F : ℝ → Plane ≃ₘ[ℝ] Plane)
    (hf : ContDiff ℝ ∞ (fun q : ℝ × Plane => F q.1 q.2))
    (hg : ContDiff ℝ ∞ (fun q : ℝ × Plane => (F q.1).symm q.2)) (t : ℝ) (p : Plane) :
    nativePlaneJacobian F t p ≠ 0 :=
  planeLinearMap_det_ne_zero _ (nativePlaneDiffeomorph_derivative_injective (F t)
    (hf.comp (contDiff_const.prodMk contDiff_id)) (hg.comp (contDiff_const.prodMk contDiff_id)) p)

private theorem nativePlaneJacobian_zero (F : ℝ → Plane ≃ₘ[ℝ] Plane)
    (hzero : F 0 = Diffeomorph.refl 𝓘(ℝ, Plane) Plane ∞) (p : Plane) : nativePlaneJacobian F 0 p = 1 := by
  dsimp only [nativePlaneJacobian]
  rw [hzero]
  change det2 (fderiv ℝ (id : Plane → Plane) p ![(1 : ℝ), 0])
    (fderiv ℝ (id : Plane → Plane) p ![0, (1 : ℝ)]) = 1
  rw [fderiv_id]
  norm_num [det2]

/-- 양의Jacobian을가정하지않고nativeinverse·jointcontinuity·시간0의id에서실제부호를출력한다. -/
private theorem nativePlaneJacobian_pos (F : ℝ → Plane ≃ₘ[ℝ] Plane)
    (hf : ContDiff ℝ ∞ (fun q : ℝ × Plane => F q.1 q.2))
    (hg : ContDiff ℝ ∞ (fun q : ℝ × Plane => (F q.1).symm q.2))
    (hzero : F 0 = Diffeomorph.refl 𝓘(ℝ, Plane) Plane ∞) (t : ℝ) (p : Plane) :
    0 < nativePlaneJacobian F t p := by
  by_contra hn
  have hcont : Continuous (fun u : ℝ => nativePlaneJacobian F u p) :=
    (nativePlaneJacobian_joint_continuous F hf).comp (continuous_id.prodMk continuous_const)
  obtain ⟨u, hu⟩ := intermediate_value_univ₂ (a := t) (b := 0) hcont
    (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ))) (le_of_not_gt hn)
    (by rw [nativePlaneJacobian_zero F hzero p]; norm_num)
  exact nativePlaneJacobian_ne_zero F hf hg u p hu

private theorem kappaExplicitFlow_jacobian_pos (t : ℝ) (p : Plane) :
    0 < nativePlaneJacobian kappaExplicitFlow t p :=
  nativePlaneJacobian_pos kappaExplicitFlow kappaExplicitFlow_joint_smooth
    kappaExplicitFlow_joint_inverse_smooth kappaExplicitFlow_zero t p

private theorem polarPlaneFlow_jacobian_pos (t : ℝ) (p : Plane) :
    0 < nativePlaneJacobian polarPlaneFlow t p :=
  nativePlaneJacobian_pos polarPlaneFlow polarPlaneFlow_joint_smooth
    polarPlaneFlow_joint_inverse_smooth polarPlaneFlow_zero t p


private def modelRightSpeed (x : ℝ) : ℝ := Real.sqrt x * (x - (1 / 4) * cutoff (Real.sqrt x))

private theorem modelRightSpeed_smoothAt (x : ℝ) (hx : 0 < x) : ContDiffAt ℝ ∞ modelRightSpeed x := by
  have hs : ContDiffAt ℝ ∞ Real.sqrt x := Real.contDiffAt_sqrt hx.ne'
  exact hs.mul (contDiffAt_id.sub (contDiffAt_const.mul (cutoff_smooth.contDiffAt.comp x hs)))

private theorem modelRightSpeed_deriv_smoothAt (x : ℝ) (hx : 0 < x) :
    ContDiffAt ℝ ∞ (deriv modelRightSpeed) x := by
  have hs : ContDiffOn ℝ ∞ modelRightSpeed (Ioi (0 : ℝ)) :=
    fun y hy => (modelRightSpeed_smoothAt y hy).contDiffWithinAt
  exact (hs.deriv_of_isOpen isOpen_Ioi (m := ∞) (by simp)).contDiffAt (isOpen_Ioi.mem_nhds hx)

private theorem modelRightSpeed_pos (x : ℝ) (hx : 1 / 4 < x) : 0 < modelRightSpeed x := by
  have hx0 : 0 < x := by linarith
  apply mul_pos (Real.sqrt_pos.mpr hx0)
  linarith [cutoff_le_one (Real.sqrt x)]

private theorem modelRightSpeed_square (x : ℝ) (hx : 0 ≤ x) : modelQ x = modelRightSpeed x ^ 2 := by
  rw [modelQ, ite_eq_right (not_lt_of_ge hx)]
  dsimp only [modelRightSpeed]
  rw [mul_pow, Real.sq_sqrt hx]

private theorem modelQ_deriv_speed (x : ℝ) (hx : 0 < x) :
    deriv modelQ x = 2 * modelRightSpeed x * deriv modelRightSpeed x := by
  have hs := ((modelRightSpeed_smoothAt x hx).differentiableAt (by simp)).hasDerivAt.pow 2
  have hnear : ∀ᶠ y : ℝ in 𝓝 x, 0 < y := isOpen_Ioi.mem_nhds hx
  have he : modelQ =ᶠ[𝓝 x] (fun y => modelRightSpeed y ^ 2) :=
    hnear.mono (fun y hy => modelRightSpeed_square y hy.le)
  simpa using (hs.congr_of_eventuallyEq he).deriv

private def rightCompressionField (p : Plane) : Plane :=
  (-expNegInvGlue (p 0 - 1 / 4) * expNegInvGlue (-modelLevel p)) •
    ![modelRightSpeed (p 0), p 1 * deriv modelRightSpeed (p 0)]

private theorem rightCompressionField_zero_left (p : Plane) (hp : p 0 ≤ 1 / 4) : rightCompressionField p = 0 := by
  rw [rightCompressionField, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hp)]
  simp

private theorem rightCompressionField_zero_level (p : Plane) (hp : 0 ≤ modelLevel p) : rightCompressionField p = 0 := by
  rw [rightCompressionField, expNegInvGlue.zero_of_nonpos (neg_nonpos.mpr hp)]
  simp

private theorem rightCompressionField_smooth : ContDiff ℝ ∞ rightCompressionField := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : 0 < p 0
  · have hx : ContDiffAt ℝ ∞ (fun q : Plane => q 0) p := (contDiff_apply ℝ ℝ (0 : Fin 2)).contDiffAt
    have hy : ContDiffAt ℝ ∞ (fun q : Plane => q 1) p := (contDiff_apply ℝ ℝ (1 : Fin 2)).contDiffAt
    have hspeed : ContDiffAt ℝ ∞ (fun q : Plane => modelRightSpeed (q 0)) p :=
      ContDiffAt.comp (g := modelRightSpeed) (f := fun q : Plane => q 0) p
        (modelRightSpeed_smoothAt (p 0) hp) hx
    have hdspeed : ContDiffAt ℝ ∞ (fun q : Plane => deriv modelRightSpeed (q 0)) p :=
      ContDiffAt.comp (g := deriv modelRightSpeed) (f := fun q : Plane => q 0) p
        (modelRightSpeed_deriv_smoothAt (p 0) hp) hx
    have hpair : ContDiffAt ℝ ∞ (fun q : Plane =>
        (![modelRightSpeed (q 0), q 1 * deriv modelRightSpeed (q 0)] : Plane)) p := by
      apply contDiffAt_pi.mpr
      intro i
      fin_cases i
      · exact hspeed
      · exact hy.mul hdspeed
    exact (((expNegInvGlue.contDiff.contDiffAt.comp p (hx.sub contDiffAt_const)).neg).mul
      (expNegInvGlue.contDiff.contDiffAt.comp p modelLevel_smooth.contDiffAt.neg)).smul hpair
  · have hquarter : p 0 < 1 / 4 := by linarith [le_of_not_gt hp]
    have hc : ContinuousAt (fun q : Plane => q 0) p := (continuous_apply (0 : Fin 2)).continuousAt
    have hnear : ∀ᶠ q : Plane in 𝓝 p, q 0 < 1 / 4 := hc.eventually (isOpen_Iio.mem_nhds hquarter)
    have he : rightCompressionField =ᶠ[𝓝 p] (fun _ => (0 : Plane)) :=
      hnear.mono (fun q hq => rightCompressionField_zero_left q hq.le)
    exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Plane => (0 : Plane)) p).congr_of_eventuallyEq he

private def modelSpatialCut (p : Plane) : ℝ :=
  (Real.smoothTransition (p 0 + 7) * Real.smoothTransition (7 - p 0)) *
    (Real.smoothTransition (p 1 + 14) * Real.smoothTransition (14 - p 1))

private theorem modelSpatialCut_smooth : ContDiff ℝ ∞ modelSpatialCut := by
  have h0 : ContDiff ℝ ∞ (fun p : Plane => Real.smoothTransition (p 0 + 7)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_apply ℝ ℝ (0 : Fin 2)).add contDiff_const)
  have h1 : ContDiff ℝ ∞ (fun p : Plane => Real.smoothTransition (7 - p 0)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_apply ℝ ℝ (0 : Fin 2)))
  have h2 : ContDiff ℝ ∞ (fun p : Plane => Real.smoothTransition (p 1 + 14)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_apply ℝ ℝ (1 : Fin 2)).add contDiff_const)
  have h3 : ContDiff ℝ ∞ (fun p : Plane => Real.smoothTransition (14 - p 1)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_apply ℝ ℝ (1 : Fin 2)))
  exact (h0.mul h1).mul (h2.mul h3)

private theorem modelSpatialCut_one (p : Plane) (hx : p 0 ∈ Icc (-6 : ℝ) 6) (hy : p 1 ∈ Icc (-13 : ℝ) 13) :
    modelSpatialCut p = 1 := by
  have h0 : Real.smoothTransition (p 0 + 7) = 1 := Real.smoothTransition.one_of_one_le (by linarith [hx.1])
  have h1 : Real.smoothTransition (7 - p 0) = 1 := Real.smoothTransition.one_of_one_le (by linarith [hx.2])
  have h2 : Real.smoothTransition (p 1 + 14) = 1 := Real.smoothTransition.one_of_one_le (by linarith [hy.1])
  have h3 : Real.smoothTransition (14 - p 1) = 1 := Real.smoothTransition.one_of_one_le (by linarith [hy.2])
  simp only [modelSpatialCut, h0, h1, h2, h3, mul_one]

private theorem modelSpatialCut_nonzero_bounds (p : Plane) (hp : modelSpatialCut p ≠ 0) :
    p ∈ Icc (![-7, -14] : Plane) ![7, 14] := by
  change (Real.smoothTransition (p 0 + 7) * Real.smoothTransition (7 - p 0)) *
    (Real.smoothTransition (p 1 + 14) * Real.smoothTransition (14 - p 1)) ≠ 0 at hp
  have hpair := mul_ne_zero_iff.mp hp
  have hx := mul_ne_zero_iff.mp hpair.1
  have hy := mul_ne_zero_iff.mp hpair.2
  have hx0 : 0 < p 0 + 7 := lt_of_not_ge (fun h => hx.1 (Real.smoothTransition.zero_of_nonpos h))
  have hx1 : 0 < 7 - p 0 := lt_of_not_ge (fun h => hx.2 (Real.smoothTransition.zero_of_nonpos h))
  have hy0 : 0 < p 1 + 14 := lt_of_not_ge (fun h => hy.1 (Real.smoothTransition.zero_of_nonpos h))
  have hy1 : 0 < 14 - p 1 := lt_of_not_ge (fun h => hy.2 (Real.smoothTransition.zero_of_nonpos h))
  constructor <;> intro i <;> fin_cases i
  · change -7 ≤ p 0; linarith
  · change -14 ≤ p 1; linarith
  · change p 0 ≤ 7; linarith
  · change p 1 ≤ 14; linarith

private def modelSpatialField (p : Plane) : Plane := modelSpatialCut p • (leftCompressionField p + rightCompressionField p)
private theorem modelSpatialField_smooth : ContDiff ℝ ∞ modelSpatialField :=
  modelSpatialCut_smooth.smul (leftCompressionField_smooth.add rightCompressionField_smooth)

private theorem modelSpatialField_compact : HasCompactSupport modelSpatialField := by
  let K := Icc (![-7, -14] : Plane) ![7, 14]
  have hK : IsCompact K := isCompact_Icc
  have hs : Function.support modelSpatialField ⊆ K := by
    intro p hp
    apply modelSpatialCut_nonzero_bounds
    intro he
    exact hp (by simp only [modelSpatialField, he, zero_smul])
  exact hK.of_isClosed_subset (isClosed_tsupport modelSpatialField) (closure_minimal hs hK.isClosed)

private theorem modelSpatialField_graph_zero (s : ℝ) : modelSpatialField (riTemplate afterTime 0 s) = 0 := by
  have hlevel : modelLevel (riTemplate afterTime 0 s) = 0 := by
    have hm : riTemplate afterTime 0 s ∈ {p : Plane | modelLevel p = 0} := by
      rw [modelLevel_zero]
      exact ⟨s, rfl⟩
    exact hm
  simp only [modelSpatialField, leftCompressionField_zero _ hlevel.le,
    rightCompressionField_zero_level _ hlevel.ge, add_zero, smul_zero]

private theorem modelSpatialField_monogon_zero (p : Plane) (hp : p ∈ closedModelMonogon) : modelSpatialField p = 0 := by
  have hx : p 0 ≤ 1 := by linarith [hp.2.1]
  have hlevel : modelLevel p ≤ 0 := by
    rw [modelLevel, modelQ_eq_polynomial hx]
    exact sub_nonpos.mpr hp.2.2
  simp only [modelSpatialField, leftCompressionField_zero _ hlevel,
    rightCompressionField_zero_left _ hp.2.1, add_zero, smul_zero]

private def modelCompressionTimeField (T : ℝ) (q : ℝ × Plane) : Plane :=
  (T * deriv Real.smoothTransition q.1) • modelSpatialField q.2

private theorem modelCompressionTimeField_smooth (T : ℝ) : ContDiff ℝ ∞ (modelCompressionTimeField T) :=
  (contDiff_const.mul (polarTimeDerivative_smooth.comp contDiff_fst)).smul (modelSpatialField_smooth.comp contDiff_snd)

private theorem modelCompressionTimeField_compact (T : ℝ) : HasCompactSupport (modelCompressionTimeField T) := by
  let K := tsupport (deriv Real.smoothTransition) ×ˢ tsupport modelSpatialField
  have hK : IsCompact K := transition_deriv_compact.prod modelSpatialField_compact
  have hs : Function.support (modelCompressionTimeField T) ⊆ K := by
    intro q hq
    have ht : deriv Real.smoothTransition q.1 ≠ 0 := by
      intro he
      exact hq (by simp only [modelCompressionTimeField, he, mul_zero, zero_smul])
    have hz : modelSpatialField q.2 ≠ 0 := by
      intro he
      exact hq (by simp only [modelCompressionTimeField, he, smul_zero])
    exact ⟨subset_tsupport _ ht, subset_tsupport _ hz⟩
  exact hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal hs hK.isClosed)

private def modelCompressionFlow (T t : ℝ) : Plane ≃ₘ[ℝ] Plane :=
  ParametricLocalMotion.flowDiffeomorph (modelCompressionTimeField T)
    (modelCompressionTimeField_smooth T) (modelCompressionTimeField_compact T) t

private theorem modelCompressionFlow_joint_smooth (T : ℝ) :
    ContDiff ℝ ∞ (fun q : ℝ × Plane => modelCompressionFlow T q.1 q.2) :=
  ParametricLocalMotion.flowDiffeomorph_contDiff _ (modelCompressionTimeField_smooth T) (modelCompressionTimeField_compact T)

private theorem modelCompressionFlow_joint_inverse_smooth (T : ℝ) :
    ContDiff ℝ ∞ (fun q : ℝ × Plane => (modelCompressionFlow T q.1).symm q.2) :=
  ParametricLocalMotion.flowDiffeomorph_inverse_contDiff _ (modelCompressionTimeField_smooth T) (modelCompressionTimeField_compact T)

private theorem modelCompressionFlow_zero (T : ℝ) : modelCompressionFlow T 0 = Diffeomorph.refl 𝓘(ℝ, Plane) Plane ∞ :=
  ParametricLocalMotion.flowDiffeomorph_zero _ (modelCompressionTimeField_smooth T) (modelCompressionTimeField_compact T)

private theorem modelCompressionFlow_stationary (T : ℝ) (p : Plane) (hp : modelSpatialField p = 0) (t : ℝ) :
    modelCompressionFlow T t p = p := by
  have hzero : (0 : ℝ) ∈ Ioo (-|t| - 1) (|t| + 1) := by constructor <;> linarith [abs_nonneg t]
  have ht : t ∈ Icc (-|t| - 1) (|t| + 1) := by constructor <;> linarith [neg_abs_le t, le_abs_self t]
  exact ParametricLocalMotion.normedFlow_eq_solution_on_interval (modelCompressionTimeField T)
    (modelCompressionTimeField_smooth T) (modelCompressionTimeField_compact T) hzero (γ := fun _ => p)
    (fun u _ => by simpa only [modelCompressionTimeField, hp, smul_zero] using hasDerivAt_const u p) ht

private theorem modelCompressionFlow_graph_fixed (T t s : ℝ) :
    modelCompressionFlow T t (riTemplate afterTime 0 s) = riTemplate afterTime 0 s :=
  modelCompressionFlow_stationary T _ (modelSpatialField_graph_zero s) t

private theorem modelCompressionFlow_monogon_fixed (T t : ℝ) (p : Plane) (hp : p ∈ closedModelMonogon) :
    modelCompressionFlow T t p = p := modelCompressionFlow_stationary T p (modelSpatialField_monogon_zero p hp) t

private theorem modelCompressionFlow_jacobian_pos (T t : ℝ) (p : Plane) :
    0 < nativePlaneJacobian (modelCompressionFlow T) t p :=
  nativePlaneJacobian_pos _ (modelCompressionFlow_joint_smooth T) (modelCompressionFlow_joint_inverse_smooth T)
    (modelCompressionFlow_zero T) t p


private theorem transition_deriv_integral_one : ∫ t in (0 : ℝ)..1, deriv Real.smoothTransition t = 1 := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
    fun t _ => ((Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).differentiable (by simp) t).hasDerivAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (polarTimeDerivative_smooth.continuous.intervalIntegrable 0 1),
    Real.smoothTransition.one, Real.smoothTransition.zero, sub_zero]

private theorem modelSpatialCut_nonneg (p : Plane) : 0 ≤ modelSpatialCut p :=
  mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
    (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))

private theorem modelSpatialCut_le_one (p : Plane) : modelSpatialCut p ≤ 1 := by
  have hx : Real.smoothTransition (p 0 + 7) * Real.smoothTransition (7 - p 0) ≤ 1 := by
    calc
      _ ≤ Real.smoothTransition (p 0 + 7) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (Real.smoothTransition.le_one (7 - p 0)) (Real.smoothTransition.nonneg (p 0 + 7))
      _ ≤ 1 := Real.smoothTransition.le_one _
  have hy : Real.smoothTransition (p 1 + 14) * Real.smoothTransition (14 - p 1) ≤ 1 := by
    calc
      _ ≤ Real.smoothTransition (p 1 + 14) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (Real.smoothTransition.le_one (14 - p 1)) (Real.smoothTransition.nonneg (p 1 + 14))
      _ ≤ 1 := Real.smoothTransition.le_one _
  have hz : (Real.smoothTransition (p 0 + 7) * Real.smoothTransition (7 - p 0)) *
      (Real.smoothTransition (p 1 + 14) * Real.smoothTransition (14 - p 1)) ≤
      Real.smoothTransition (p 0 + 7) * Real.smoothTransition (7 - p 0) := by
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left hy
      (mul_nonneg (Real.smoothTransition.nonneg (p 0 + 7)) (Real.smoothTransition.nonneg (7 - p 0))))
  exact hz.trans hx

private def modelCompressionTrajectory (T : ℝ) (p : Plane) (t : ℝ) : Plane := modelCompressionFlow T t p

private theorem modelCompressionTrajectory_smooth (T : ℝ) (p : Plane) :
    ContDiff ℝ ∞ (modelCompressionTrajectory T p) := by
  have he : modelCompressionTrajectory T p =
      (fun q : ℝ × Plane => modelCompressionFlow T q.1 q.2) ∘ (fun u : ℝ => (u, p)) := rfl
  rw [he]
  exact (modelCompressionFlow_joint_smooth T).comp
    (contDiff_id.prodMk (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => p)))

private theorem modelCompressionTrajectory_hasDerivAt (T : ℝ) (p : Plane) (t : ℝ) :
    HasDerivAt (modelCompressionTrajectory T p)
      (modelCompressionTimeField T (t, modelCompressionTrajectory T p t)) t :=
  normedTimeDependentFlow_hasDerivAt (modelCompressionTimeField T)
    (modelCompressionTimeField_smooth T) (modelCompressionTimeField_compact T) p t

private theorem modelCompressionTrajectory_zero (T : ℝ) (p : Plane) : modelCompressionTrajectory T p 0 = p := by
  rw [modelCompressionTrajectory, modelCompressionFlow_zero]
  rfl

private theorem modelCompressionFlow_level_zero_iff (T t : ℝ) (p : Plane) :
    modelLevel (modelCompressionFlow T t p) = 0 ↔ modelLevel p = 0 := by
  constructor
  · intro h
    have hm : modelCompressionFlow T t p ∈ {q : Plane | modelLevel q = 0} := h
    rw [modelLevel_zero] at hm
    obtain ⟨s, hs⟩ := hm
    have he : modelCompressionFlow T t (riTemplate afterTime 0 s) = modelCompressionFlow T t p := by
      rw [modelCompressionFlow_graph_fixed]
      exact hs
    have hp := (modelCompressionFlow T t).injective he
    have hg : riTemplate afterTime 0 s ∈ {q : Plane | modelLevel q = 0} := by
      rw [modelLevel_zero]
      exact ⟨s, rfl⟩
    rwa [hp] at hg
  · intro h
    have hm : p ∈ {q : Plane | modelLevel q = 0} := h
    rw [modelLevel_zero] at hm
    obtain ⟨s, hs⟩ := hm
    rw [← hs, modelCompressionFlow_graph_fixed]
    have hg : riTemplate afterTime 0 s ∈ {q : Plane | modelLevel q = 0} := by
      rw [modelLevel_zero]
      exact ⟨s, rfl⟩
    exact hg

private theorem modelCompressionTrajectory_level_pos (T : ℝ) (p : Plane) (hp : 0 < modelLevel p) (t : ℝ) :
    0 < modelLevel (modelCompressionTrajectory T p t) := by
  by_contra hn
  have hc : Continuous (fun u : ℝ => modelLevel (modelCompressionTrajectory T p u)) :=
    modelLevel_smooth.continuous.comp (modelCompressionTrajectory_smooth T p).continuous
  obtain ⟨u, hu⟩ := intermediate_value_univ₂ (a := t) (b := 0) hc
    (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ))) (le_of_not_gt hn)
    (by rw [modelCompressionTrajectory_zero]; exact hp.le)
  have hzero := (modelCompressionFlow_level_zero_iff T u p).mp hu
  exact hp.ne' hzero

private theorem modelCompressionTrajectory_level_neg (T : ℝ) (p : Plane) (hp : modelLevel p < 0) (t : ℝ) :
    modelLevel (modelCompressionTrajectory T p t) < 0 := by
  by_contra hn
  have hc : Continuous (fun u : ℝ => modelLevel (modelCompressionTrajectory T p u)) :=
    modelLevel_smooth.continuous.comp (modelCompressionTrajectory_smooth T p).continuous
  obtain ⟨u, hu⟩ := intermediate_value_univ₂ (a := 0) (b := t) hc
    (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
    (by rw [modelCompressionTrajectory_zero]; exact hp.le) (le_of_not_gt hn)
  have hzero := (modelCompressionFlow_level_zero_iff T u p).mp hu
  exact hp.ne hzero

/-- 실제time derivative와양의weight만을받는일반적분비교. 실제model flow의각sector에적용할supplier다. -/
private theorem weighted_endpoint_bound (f v : ℝ → ℝ) (hf : Continuous f) (hv : Continuous v)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (v t) t)
    (hnonpos : ∀ t ∈ Icc (0 : ℝ) 1, v t ≤ 0) (C η c T : ℝ)
    (hstart : f 0 ≤ C) (hgap : C - η < T * c)
    (hstep : ∀ t ∈ Icc (0 : ℝ) 1, η ≤ f t → v t ≤ (-T * c) * deriv Real.smoothTransition t) : f 1 ≤ η := by
  by_contra hn
  have hanti : AntitoneOn f (Icc (0 : ℝ) 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _) hf.continuousOn
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hd t (interior_subset ht)).deriv]; exact hnonpos t (interior_subset ht))
  have hwhole : ∀ t ∈ Icc (0 : ℝ) 1, η ≤ f t := by
    intro t ht
    exact (le_of_not_ge hn).trans (hanti ht (by norm_num) ht.2)
  have hvi : IntervalIntegrable v MeasureTheory.volume (0 : ℝ) 1 := hv.intervalIntegrable 0 1
  have hwi : IntervalIntegrable (fun t : ℝ => (-T * c) * deriv Real.smoothTransition t)
      MeasureTheory.volume (0 : ℝ) 1 :=
    ((continuous_const : Continuous (fun _ : ℝ => (-T * c))).mul polarTimeDerivative_smooth.continuous).intervalIntegrable 0 1
  have hFTC : ∫ t in (0 : ℝ)..1, v t = f 1 - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hd t (by simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht)) hvi
  have hcompare : f 1 - f 0 ≤ -T * c := by
    calc
      f 1 - f 0 = ∫ t in (0 : ℝ)..1, v t := hFTC.symm
      _ ≤ ∫ t in (0 : ℝ)..1, (-T * c) * deriv Real.smoothTransition t :=
        intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hvi hwi
          (fun t ht => hstep t ht (hwhole t ht))
      _ = -T * c := by rw [intervalIntegral.integral_const_mul, transition_deriv_integral_one, mul_one]
  linarith
/-- 실제HD의조건부부호에서시간구간전체의lower barrier를출력한다. -/
private theorem trajectory_lower_barrier (f v : ℝ → ℝ) (hf : Continuous f)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (v t) t) (a : ℝ) (hstart : a ≤ f 0)
    (hside : ∀ t ∈ Icc (0 : ℝ) 1, f t ≤ a → 0 ≤ v t) :
    ∀ t ∈ Icc (0 : ℝ) 1, a ≤ f t := by
  intro t ht
  by_contra hn
  have hbad : f t < a := lt_of_not_ge hn
  let S : Set ℝ := Icc (0 : ℝ) t ∩ {u : ℝ | f u = a}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_eq hf continuous_const)
  have hSne : S.Nonempty := by
    obtain ⟨u, hu, he⟩ := intermediate_value_Icc' ht.1 hf.continuousOn ⟨hbad.le, hstart⟩
    exact ⟨u, hu, he⟩
  obtain ⟨σ, hσ, hmax⟩ := hS.exists_isMaxOn hSne continuous_id.continuousOn
  have hσeq : f σ = a := hσ.2
  have hσt : σ < t := by
    apply lt_of_le_of_ne hσ.1.2
    intro he
    rw [he] at hσeq
    exact hbad.ne hσeq
  have hbelow : ∀ u ∈ Ioo σ t, f u < a := by
    intro u hu
    by_contra hnu
    obtain ⟨w, hw, he⟩ := intermediate_value_Icc' hu.2.le hf.continuousOn
      ⟨hbad.le, le_of_not_gt hnu⟩
    have hwS : w ∈ S := ⟨⟨hσ.1.1.trans (hu.1.le.trans hw.1), hw.2⟩, he⟩
    have hwm : w ≤ σ := hmax hwS
    linarith [hu.1, hw.1]
  have hglobal : ∀ u ∈ Icc σ t, u ∈ Icc (0 : ℝ) 1 :=
    fun u hu => ⟨hσ.1.1.trans hu.1, hu.2.trans ht.2⟩
  have hmono : MonotoneOn f (Icc σ t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) hf.continuousOn
      (fun u hu => (hd u (hglobal u (interior_subset hu))).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hui : u ∈ Ioo σ t := by simpa only [interior_Icc] using hu
        rw [(hd u (hglobal u (interior_subset hu))).deriv]
        exact hside u (hglobal u (interior_subset hu)) (hbelow u hui).le)
  have hfinal := hmono (show σ ∈ Icc σ t from ⟨le_rfl, hσt.le⟩)
    (show t ∈ Icc σ t from ⟨hσt.le, le_rfl⟩) hσt.le
  rw [hσeq] at hfinal
  exact hbad.not_ge hfinal

private theorem trajectory_upper_barrier (f v : ℝ → ℝ) (hf : Continuous f)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (v t) t) (a : ℝ) (hstart : f 0 ≤ a)
    (hside : ∀ t ∈ Icc (0 : ℝ) 1, a ≤ f t → v t ≤ 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, f t ≤ a := by
  have hb := trajectory_lower_barrier (fun t => -f t) (fun t => -v t) hf.neg
    (fun t ht => (hd t ht).neg) (-a) (neg_le_neg hstart)
    (fun t ht hta => neg_nonneg.mpr (hside t ht (neg_le_neg_iff.mp hta)))
  intro t ht
  exact neg_le_neg_iff.mp (hb t ht)
private def modelCompressionRate (T : ℝ) (p : Plane) (t : ℝ) : ℝ :=
  T * deriv Real.smoothTransition t * modelSpatialCut (modelCompressionTrajectory T p t)

private theorem modelCompressionRate_nonneg (T : ℝ) (hT : 0 ≤ T) (p : Plane) (t : ℝ) :
    0 ≤ modelCompressionRate T p t :=
  mul_nonneg (mul_nonneg hT (transition_deriv_nonneg t)) (modelSpatialCut_nonneg _)

private theorem modelCompressionTrajectory_left_coordinate (T : ℝ) (p : Plane)
    (hp : 0 < modelLevel p) (t : ℝ) (i : Fin 2) :
    HasDerivAt (fun u : ℝ => modelCompressionTrajectory T p u i)
      (modelCompressionRate T p t * leftCompressionField (modelCompressionTrajectory T p t) i) t := by
  have hd := hasDerivAt_pi.mp (modelCompressionTrajectory_hasDerivAt T p t) i
  have hz := rightCompressionField_zero_level (modelCompressionTrajectory T p t)
    (modelCompressionTrajectory_level_pos T p hp t).le
  simpa only [modelCompressionTimeField, modelSpatialField, hz, add_zero,
    Pi.smul_apply, smul_eq_mul, modelCompressionRate, mul_assoc] using hd

private theorem modelCompressionTrajectory_left_x (T : ℝ) (p : Plane)
    (hp : 0 < modelLevel p) (t : ℝ) :
    HasDerivAt (fun u : ℝ => modelCompressionTrajectory T p u 0)
      (modelCompressionRate T p t * expNegInvGlue (modelLevel (modelCompressionTrajectory T p t)) *
        deriv modelQ (modelCompressionTrajectory T p t 0)) t := by
  convert modelCompressionTrajectory_left_coordinate T p hp t 0 using 1
  simp only [leftCompressionField, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
  ring

private theorem modelCompressionTrajectory_left_y (T : ℝ) (p : Plane)
    (hp : 0 < modelLevel p) (t : ℝ) :
    HasDerivAt (fun u : ℝ => modelCompressionTrajectory T p u 1)
      (-2 * modelCompressionRate T p t * expNegInvGlue (modelLevel (modelCompressionTrajectory T p t)) *
        modelCompressionTrajectory T p t 1) t := by
  convert modelCompressionTrajectory_left_coordinate T p hp t 1 using 1
  simp only [leftCompressionField, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

private theorem modelCompressionTrajectory_left_level (T : ℝ) (p : Plane)
    (hp : 0 < modelLevel p) (t : ℝ) :
    HasDerivAt (fun u : ℝ => modelLevel (modelCompressionTrajectory T p u))
      (-modelCompressionRate T p t * expNegInvGlue (modelLevel (modelCompressionTrajectory T p t)) *
        ((deriv modelQ (modelCompressionTrajectory T p t 0)) ^ 2 +
          4 * (modelCompressionTrajectory T p t 1) ^ 2)) t := by
  have hx := modelCompressionTrajectory_left_x T p hp t
  have hy := modelCompressionTrajectory_left_y T p hp t
  have hq := (modelQ_smooth.differentiable (by simp) (modelCompressionTrajectory T p t 0)).hasDerivAt.comp t hx
  have hd := (hy.pow 2).sub hq
  convert hd using 1
  · rfl
  · ring

private theorem modelCompressionTrajectory_left_y_square (T : ℝ) (p : Plane)
    (hp : 0 < modelLevel p) (t : ℝ) :
    HasDerivAt (fun u : ℝ => (modelCompressionTrajectory T p u 1) ^ 2)
      (-4 * modelCompressionRate T p t * expNegInvGlue (modelLevel (modelCompressionTrajectory T p t)) *
        (modelCompressionTrajectory T p t 1) ^ 2) t := by
  convert (modelCompressionTrajectory_left_y T p hp t).pow 2 using 1
  ring

private theorem modelCompressionTrajectory_left_y_square_le (T : ℝ) (hT : 0 ≤ T)
    (p : Plane) (hp : 0 < modelLevel p) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (modelCompressionTrajectory T p t 1) ^ 2 ≤ (p 1) ^ 2 := by
  have hf : Continuous (fun u : ℝ => (modelCompressionTrajectory T p u 1) ^ 2) :=
    ((continuous_apply (1 : Fin 2)).comp (modelCompressionTrajectory_smooth T p).continuous).pow 2
  have ha : AntitoneOn (fun u : ℝ => (modelCompressionTrajectory T p u 1) ^ 2) (Icc (0 : ℝ) 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _) hf.continuousOn
      (fun u _ => (modelCompressionTrajectory_left_y_square T p hp u).differentiableAt.differentiableWithinAt)
      (fun u _ => by
        rw [(modelCompressionTrajectory_left_y_square T p hp u).deriv]
        have hn := mul_nonneg (mul_nonneg (modelCompressionRate_nonneg T hT p u)
          (expNegInvGlue.nonneg (modelLevel (modelCompressionTrajectory T p u)))) (sq_nonneg (modelCompressionTrajectory T p u 1))
        nlinarith)
  have hb := ha (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num) ht ht.1
  simpa only [modelCompressionTrajectory_zero] using hb

private theorem modelCompressionTrajectory_left_x_lower (T : ℝ) (hT : 0 ≤ T)
    (p : Plane) (hp : 0 < modelLevel p) (hstart : -5 ≤ p 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, -5 ≤ modelCompressionTrajectory T p t 0 := by
  apply trajectory_lower_barrier (fun t => modelCompressionTrajectory T p t 0)
    (fun t => modelCompressionRate T p t * expNegInvGlue (modelLevel (modelCompressionTrajectory T p t)) *
      deriv modelQ (modelCompressionTrajectory T p t 0))
    ((continuous_apply (0 : Fin 2)).comp (modelCompressionTrajectory_smooth T p).continuous)
    (fun t _ => modelCompressionTrajectory_left_x T p hp t) (-5)
    (by simpa only [modelCompressionTrajectory_zero] using hstart)
  intro t _ ht
  rw [modelQ_deriv_neg _ (by linarith : modelCompressionTrajectory T p t 0 < 0)]
  have ha : 0 ≤ (modelCompressionTrajectory T p t 0 - 1 / 4) *
      (3 * modelCompressionTrajectory T p t 0 - 1 / 4) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  exact mul_nonneg (mul_nonneg (modelCompressionRate_nonneg T hT p t)
    (expNegInvGlue.nonneg _)) ha

private theorem modelQ_cube_of_three_le (x : ℝ) (hx : 3 ≤ x) : modelQ x = x ^ 3 := by
  have hs : 3 / 2 ≤ |Real.sqrt x| := by
    rw [abs_of_nonneg (Real.sqrt_nonneg x)]
    have he := Real.sq_sqrt (show 0 ≤ x by linarith)
    nlinarith [Real.sqrt_nonneg x]
  rw [modelQ, ite_eq_right (by linarith : ¬x < 0), cutoff_zero hs]
  ring

private theorem modelQ_ge_twentyseven (x : ℝ) (hx : 3 ≤ x) : 27 ≤ modelQ x := by
  rw [modelQ_cube_of_three_le x hx]
  have hx2 : 9 ≤ x ^ 2 := by nlinarith
  have hmul := mul_nonneg (show 0 ≤ x - 3 by linarith) (sq_nonneg x)
  nlinarith

private theorem modelCompressionTrajectory_left_rectangle (T : ℝ) (hT : 0 ≤ T)
    (p : Plane) (hp : 0 < modelLevel p) (hpx : -5 ≤ p 0) (hpy : (p 1) ^ 2 ≤ 25)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    modelCompressionTrajectory T p t 0 ∈ Icc (-5 : ℝ) 3 ∧
      modelCompressionTrajectory T p t 1 ∈ Icc (-5 : ℝ) 5 := by
  have hy := (modelCompressionTrajectory_left_y_square_le T hT p hp t ht).trans hpy
  have hx : modelCompressionTrajectory T p t 0 < 3 := by
    by_contra hn
    have hq := modelQ_ge_twentyseven (modelCompressionTrajectory T p t 0) (le_of_not_gt hn)
    have hl := modelCompressionTrajectory_level_pos T p hp t
    dsimp only [modelLevel] at hl
    linarith
  refine ⟨⟨modelCompressionTrajectory_left_x_lower T hT p hp hpx t ht, hx.le⟩, ?_⟩
  constructor <;> nlinarith

private theorem modelCompressionTrajectory_left_cut_one (T : ℝ) (hT : 0 ≤ T)
    (p : Plane) (hp : 0 < modelLevel p) (hpx : -5 ≤ p 0) (hpy : (p 1) ^ 2 ≤ 25)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : modelSpatialCut (modelCompressionTrajectory T p t) = 1 := by
  obtain ⟨hx, hy⟩ := modelCompressionTrajectory_left_rectangle T hT p hp hpx hpy t ht
  exact modelSpatialCut_one _ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    ⟨by linarith [hy.1], by linarith [hy.2]⟩

private theorem modelCompressionTrajectory_right_quarter (T : ℝ) (p : Plane)
    (hp : modelLevel p < 0) (hpx : 1 / 4 < p 0) (t : ℝ) :
    1 / 4 < modelCompressionTrajectory T p t 0 := by
  by_contra hn
  have hf : Continuous (fun u : ℝ => modelCompressionTrajectory T p u 0) :=
    (continuous_apply (0 : Fin 2)).comp (modelCompressionTrajectory_smooth T p).continuous
  obtain ⟨u, hu⟩ := intermediate_value_univ₂ (a := t) (b := 0) hf
    (continuous_const : Continuous (fun _ : ℝ => (1 / 4 : ℝ))) (le_of_not_gt hn)
    (by rw [modelCompressionTrajectory_zero]; exact hpx.le)
  have hl := modelCompressionTrajectory_level_neg T p hp u
  have hq : modelQ (1 / 4) = 0 := by
    rw [modelQ_eq_polynomial (by norm_num : (1 / 4 : ℝ) ≤ 1)]
    norm_num
  dsimp only [modelLevel] at hl
  rw [hu, hq, sub_zero] at hl
  exact (sq_nonneg _).not_gt hl

private theorem modelCompressionTrajectory_right_coordinate (T : ℝ) (p : Plane)
    (hp : modelLevel p < 0) (t : ℝ) (i : Fin 2) :
    HasDerivAt (fun u : ℝ => modelCompressionTrajectory T p u i)
      (modelCompressionRate T p t * rightCompressionField (modelCompressionTrajectory T p t) i) t := by
  have hd := hasDerivAt_pi.mp (modelCompressionTrajectory_hasDerivAt T p t) i
  have hz := leftCompressionField_zero (modelCompressionTrajectory T p t)
    (modelCompressionTrajectory_level_neg T p hp t).le
  simpa only [modelCompressionTimeField, modelSpatialField, hz, zero_add,
    Pi.smul_apply, smul_eq_mul, modelCompressionRate, mul_assoc] using hd

private theorem modelCompressionTrajectory_right_x (T : ℝ) (p : Plane)
    (hp : modelLevel p < 0) (t : ℝ) :
    HasDerivAt (fun u : ℝ => modelCompressionTrajectory T p u 0)
      (-modelCompressionRate T p t * expNegInvGlue (modelCompressionTrajectory T p t 0 - 1 / 4) *
        expNegInvGlue (-modelLevel (modelCompressionTrajectory T p t)) *
        modelRightSpeed (modelCompressionTrajectory T p t 0)) t := by
  convert modelCompressionTrajectory_right_coordinate T p hp t 0 using 1
  simp only [rightCompressionField, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
  ring

private theorem modelCompressionTrajectory_right_y (T : ℝ) (p : Plane)
    (hp : modelLevel p < 0) (t : ℝ) :
    HasDerivAt (fun u : ℝ => modelCompressionTrajectory T p u 1)
      (-modelCompressionRate T p t * expNegInvGlue (modelCompressionTrajectory T p t 0 - 1 / 4) *
        expNegInvGlue (-modelLevel (modelCompressionTrajectory T p t)) *
        modelCompressionTrajectory T p t 1 * deriv modelRightSpeed (modelCompressionTrajectory T p t 0)) t := by
  convert modelCompressionTrajectory_right_coordinate T p hp t 1 using 1
  simp only [rightCompressionField, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

private theorem modelCompressionTrajectory_right_x_nonpos (T : ℝ) (hT : 0 ≤ T)
    (p : Plane) (hp : modelLevel p < 0) (hpx : 1 / 4 < p 0) (t : ℝ) :
    -modelCompressionRate T p t * expNegInvGlue (modelCompressionTrajectory T p t 0 - 1 / 4) *
      expNegInvGlue (-modelLevel (modelCompressionTrajectory T p t)) *
      modelRightSpeed (modelCompressionTrajectory T p t 0) ≤ 0 := by
  have hr := modelCompressionRate_nonneg T hT p t
  have hf := (modelRightSpeed_pos _ (modelCompressionTrajectory_right_quarter T p hp hpx t)).le
  have hb := mul_nonneg (mul_nonneg (mul_nonneg hr (expNegInvGlue.nonneg (modelCompressionTrajectory T p t 0 - 1 / 4)))
    (expNegInvGlue.nonneg (-modelLevel (modelCompressionTrajectory T p t)))) hf
  nlinarith

private theorem modelCompressionTrajectory_right_x_le (T : ℝ) (hT : 0 ≤ T)
    (p : Plane) (hp : modelLevel p < 0) (hpx : 1 / 4 < p 0)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : modelCompressionTrajectory T p t 0 ≤ p 0 := by
  have hf : Continuous (fun u : ℝ => modelCompressionTrajectory T p u 0) :=
    (continuous_apply (0 : Fin 2)).comp (modelCompressionTrajectory_smooth T p).continuous
  have ha : AntitoneOn (fun u : ℝ => modelCompressionTrajectory T p u 0) (Icc (0 : ℝ) 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _) hf.continuousOn
      (fun u _ => (modelCompressionTrajectory_right_x T p hp u).differentiableAt.differentiableWithinAt)
      (fun u _ => by
        rw [(modelCompressionTrajectory_right_x T p hp u).deriv]
        exact modelCompressionTrajectory_right_x_nonpos T hT p hp hpx u)
  have hb := ha (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num) ht ht.1
  simpa only [modelCompressionTrajectory_zero] using hb

private theorem modelRightSpeed_lt_twelve (x : ℝ) (hx : 1 / 4 < x) (hx5 : x ≤ 5) :
    modelRightSpeed x < 12 := by
  have hfactor : x - (1 / 4) * cutoff (Real.sqrt x) ≤ x := by linarith [cutoff_nonneg (Real.sqrt x)]
  have hs : Real.sqrt x ≤ Real.sqrt 5 := Real.sqrt_le_sqrt hx5
  have hm : modelRightSpeed x ≤ 5 * Real.sqrt 5 := by
    calc
      modelRightSpeed x ≤ Real.sqrt x * x :=
        mul_le_mul_of_nonneg_left hfactor (Real.sqrt_nonneg x)
      _ ≤ Real.sqrt 5 * 5 := mul_le_mul hs hx5 (by linarith) (Real.sqrt_nonneg 5)
      _ = 5 * Real.sqrt 5 := mul_comm _ _
  have he := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  nlinarith [Real.sqrt_nonneg 5]

private theorem modelCompressionTrajectory_right_rectangle (T : ℝ) (hT : 0 ≤ T)
    (p : Plane) (hp : modelLevel p < 0) (hpx : 1 / 4 < p 0) (hpx5 : p 0 ≤ 5)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    modelCompressionTrajectory T p t 0 ∈ Icc (1 / 4 : ℝ) 5 ∧
      modelCompressionTrajectory T p t 1 ∈ Icc (-12 : ℝ) 12 := by
  have hx := modelCompressionTrajectory_right_quarter T p hp hpx t
  have hx5 := (modelCompressionTrajectory_right_x_le T hT p hp hpx t ht).trans hpx5
  have hf := modelRightSpeed_pos _ hx
  have hf12 := modelRightSpeed_lt_twelve _ hx hx5
  have hl := modelCompressionTrajectory_level_neg T p hp t
  dsimp only [modelLevel] at hl
  rw [modelRightSpeed_square _ (by linarith)] at hl
  refine ⟨⟨hx.le, hx5⟩, ?_⟩
  have hf2 : modelRightSpeed (modelCompressionTrajectory T p t 0) ^ 2 < 144 := by nlinarith
  constructor <;> nlinarith

private theorem modelCompressionTrajectory_right_cut_one (T : ℝ) (hT : 0 ≤ T)
    (p : Plane) (hp : modelLevel p < 0) (hpx : 1 / 4 < p 0) (hpx5 : p 0 ≤ 5)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : modelSpatialCut (modelCompressionTrajectory T p t) = 1 := by
  obtain ⟨hx, hy⟩ := modelCompressionTrajectory_right_rectangle T hT p hp hpx hpx5 t ht
  exact modelSpatialCut_one _ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    ⟨by linarith [hy.1], by linarith [hy.2]⟩

private def modelRightRatio (T : ℝ) (p : Plane) (t : ℝ) : ℝ :=
  modelCompressionTrajectory T p t 1 / modelRightSpeed (modelCompressionTrajectory T p t 0)

private theorem modelRightRatio_hasDerivAt_zero (T : ℝ) (p : Plane)
    (hp : modelLevel p < 0) (hpx : 1 / 4 < p 0) (t : ℝ) :
    HasDerivAt (modelRightRatio T p) 0 t := by
  have hx := modelCompressionTrajectory_right_quarter T p hp hpx t
  have hf := ((modelRightSpeed_smoothAt _ (by linarith : 0 < modelCompressionTrajectory T p t 0)).differentiableAt
    (by simp)).hasDerivAt.comp t (modelCompressionTrajectory_right_x T p hp t)
  have hy := modelCompressionTrajectory_right_y T p hp t
  have hd := hy.div hf (modelRightSpeed_pos _ hx).ne'
  convert hd using 1
  · rfl
  · dsimp only [Function.comp_def]
    ring

private theorem modelRightRatio_conserved (T : ℝ) (p : Plane)
    (hp : modelLevel p < 0) (hpx : 1 / 4 < p 0) (t : ℝ) :
    modelRightRatio T p t = p 1 / modelRightSpeed (p 0) := by
  have he := is_const_of_deriv_eq_zero
    (fun u => (modelRightRatio_hasDerivAt_zero T p hp hpx u).differentiableAt)
    (fun u => (modelRightRatio_hasDerivAt_zero T p hp hpx u).deriv) t 0
  simpa only [modelRightRatio, modelCompressionTrajectory_zero] using he

private theorem closedEuclideanDisk5_coordinate_bounds (p : Plane) (hp : euclideanSquare p ≤ 25) :
    p 0 ∈ Icc (-5 : ℝ) 5 ∧ (p 1) ^ 2 ≤ 25 := by
  dsimp only [euclideanSquare] at hp
  have hx : (p 0) ^ 2 ≤ 25 := by nlinarith [sq_nonneg (p 1)]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> nlinarith [sq_nonneg (p 0)]

private def leftCompressionRectangle : Set Plane := Icc (![-5, -5] : Plane) ![3, 5]

private theorem leftCompressionRectangle_compact : IsCompact leftCompressionRectangle := isCompact_Icc

private theorem leftCompressionRectangle_zero_carrier (p : Plane)
    (hp : p ∈ leftCompressionRectangle) (hz : modelLevel p = 0) : p ∈ modelCarrier := by
  have hm : p ∈ {q : Plane | modelLevel q = 0} := hz
  rw [modelLevel_zero] at hm
  obtain ⟨s, hs⟩ := hm
  have hx := hp.2 (0 : Fin 2)
  rw [← hs] at hx
  have hs2 : s ^ 2 ≤ 3 := by simpa only [riTemplate, Matrix.cons_val_zero] using hx
  change p ∈ closedModelMonogon ∨ p ∈ (riTemplate afterTime 0) '' Icc (-2 : ℝ) 2
  exact Or.inr ⟨s, ⟨by nlinarith, by nlinarith⟩, hs⟩

private theorem leftCompressionRectangle_level_bound (p : Plane) (hp : p ∈ leftCompressionRectangle)
    (hy : (p 1) ^ 2 ≤ 25) : modelLevel p ≤ 200 := by
  have hx := hp.1 (0 : Fin 2)
  have hq : -175 ≤ modelQ (p 0) := by
    by_cases hn : p 0 < 0
    · rw [modelQ, ite_eq_left hn]
      have hs : (p 0 - 1 / 4) ^ 2 ≤ 35 := by
        have hxv : -5 ≤ p 0 := by simpa only [Matrix.cons_val_zero] using hx
        nlinarith
      have hm := mul_le_mul_of_nonneg_right
        (show (-5 : ℝ) ≤ p 0 by simpa only [Matrix.cons_val_zero] using hx)
        (sq_nonneg (p 0 - 1 / 4))
      linarith
    · exact (by norm_num : (-175 : ℝ) ≤ 0).trans (modelQ_nonneg _ (le_of_not_gt hn))
  dsimp only [modelLevel]
  linarith

private theorem leftCompression_open_gap (O : Set Plane) (hO : IsOpen O)
    (hcarrier : modelCarrier ⊆ O) : ∃ η : ℝ, 0 < η ∧
      ∀ p ∈ leftCompressionRectangle, 0 ≤ modelLevel p → modelLevel p ≤ η → p ∈ O := by
  let K := (leftCompressionRectangle ∩ {p : Plane | 0 ≤ modelLevel p}) ∩ Oᶜ
  have hK : IsCompact K :=
    (leftCompressionRectangle_compact.inter_right (isClosed_le continuous_const modelLevel_smooth.continuous)).inter_right hO.isClosed_compl
  by_cases hn : K.Nonempty
  · obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hn modelLevel_smooth.continuous.continuousOn
    have hm : 0 < modelLevel p := by
      have hnonneg : 0 ≤ modelLevel p := hp.1.2
      by_contra hh
      have hz : modelLevel p = 0 := le_antisymm (le_of_not_gt hh) hnonneg
      exact hp.2 (hcarrier (leftCompressionRectangle_zero_carrier p hp.1.1 hz))
    refine ⟨modelLevel p / 2, by linarith, ?_⟩
    intro q hq hq0 hqη
    by_contra hbad
    have hmq : modelLevel p ≤ modelLevel q := hmin (show q ∈ K from ⟨⟨hq, hq0⟩, hbad⟩)
    linarith
  · refine ⟨1, by norm_num, ?_⟩
    intro p hp hp0 _
    by_contra hh
    exact hn ⟨p, ⟨⟨hp, hp0⟩, hh⟩⟩

private theorem compact_actual_positive_lower_bound (K : Set Plane) (hK : IsCompact K)
    (g : Plane → ℝ) (hg : Continuous g) (hpos : ∀ p ∈ K, 0 < g p) :
    ∃ m : ℝ, 0 < m ∧ ∀ p ∈ K, m ≤ g p := by
  by_cases hn : K.Nonempty
  · obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hn hg.continuousOn
    exact ⟨g p, hpos p hp, fun q hq => hmin hq⟩
  · exact ⟨1, by norm_num, fun p hp => False.elim (hn ⟨p, hp⟩)⟩

private def modelGradientSquare (p : Plane) : ℝ := (deriv modelQ (p 0)) ^ 2 + 4 * (p 1) ^ 2

private theorem modelGradientSquare_continuous : Continuous modelGradientSquare := by
  have hd : ContDiff ℝ ∞ (deriv modelQ) := by
    have hq : ContDiff ℝ (∞ + 1) modelQ := by simpa using modelQ_smooth
    exact hq.deriv'
  exact ((hd.continuous.comp (continuous_apply (0 : Fin 2))).pow 2).add
    (continuous_const.mul ((continuous_apply (1 : Fin 2)).pow 2))

private theorem leftCompression_gradient_lower (η : ℝ) (hη : 0 < η) :
    ∃ m : ℝ, 0 < m ∧ ∀ p ∈ leftCompressionRectangle, η ≤ modelLevel p → m ≤ modelGradientSquare p := by
  let K := leftCompressionRectangle ∩ {p : Plane | η ≤ modelLevel p}
  have hK : IsCompact K := leftCompressionRectangle_compact.inter_right
    (isClosed_le continuous_const modelLevel_smooth.continuous)
  obtain ⟨m, hm, hb⟩ := compact_actual_positive_lower_bound K hK modelGradientSquare
    modelGradientSquare_continuous (fun p hp => modelGradientSquare_pos p (hη.trans_le hp.2))
  exact ⟨m, hm, fun p hp hpg => hb p ⟨hp, hpg⟩⟩

private theorem modelCompressionTrajectory_left_mem_rectangle (T : ℝ) (hT : 0 ≤ T)
    (p : Plane) (hp : 0 < modelLevel p) (hpx : -5 ≤ p 0) (hpy : (p 1) ^ 2 ≤ 25)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : modelCompressionTrajectory T p t ∈ leftCompressionRectangle := by
  obtain ⟨hx, hy⟩ := modelCompressionTrajectory_left_rectangle T hT p hp hpx hpy t ht
  constructor
  · intro i
    fin_cases i
    · change (-5 : ℝ) ≤ modelCompressionTrajectory T p t 0
      exact hx.1
    · change (-5 : ℝ) ≤ modelCompressionTrajectory T p t 1
      exact hy.1
  · intro i
    fin_cases i
    · change modelCompressionTrajectory T p t 0 ≤ (3 : ℝ)
      exact hx.2
    · change modelCompressionTrajectory T p t 1 ≤ (5 : ℝ)
      exact hy.2

private theorem modelCompressionRate_continuous (T : ℝ) (p : Plane) :
    Continuous (modelCompressionRate T p) :=
  (continuous_const.mul polarTimeDerivative_smooth.continuous).mul
    (modelSpatialCut_smooth.continuous.comp (modelCompressionTrajectory_smooth T p).continuous)

private theorem actual_left_uniform_compression (O : Set Plane) (hO : IsOpen O)
    (hcarrier : modelCarrier ⊆ O) : ∃ TL : ℝ, 0 < TL ∧ ∀ T : ℝ, TL ≤ T →
      ∀ p : Plane, euclideanSquare p ≤ 25 → 0 < modelLevel p → modelCompressionFlow T 1 p ∈ O := by
  obtain ⟨η, hη, hgap⟩ := leftCompression_open_gap O hO hcarrier
  obtain ⟨m, hm, hgrad⟩ := leftCompression_gradient_lower η hη
  let c : ℝ := expNegInvGlue η * m
  have hc : 0 < c := mul_pos (expNegInvGlue.pos_of_pos hη) hm
  refine ⟨201 / c, div_pos (by norm_num) hc, ?_⟩
  intro T hT p hpdisk hppos
  have hT0 : 0 ≤ T := (div_pos (by norm_num : (0 : ℝ) < 201) hc).le.trans hT
  obtain ⟨hpx, hpy⟩ := closedEuclideanDisk5_coordinate_bounds p hpdisk
  let γ := modelCompressionTrajectory T p
  let v : ℝ → ℝ := fun t => -modelCompressionRate T p t * expNegInvGlue (modelLevel (γ t)) * modelGradientSquare (γ t)
  have hγ : Continuous γ := (modelCompressionTrajectory_smooth T p).continuous
  have hf : Continuous (fun t => modelLevel (γ t)) := modelLevel_smooth.continuous.comp hγ
  have hv : Continuous v :=
    ((modelCompressionRate_continuous T p).neg.mul ((expNegInvGlue.contDiff : ContDiff ℝ ∞ expNegInvGlue).continuous.comp hf)).mul
      (modelGradientSquare_continuous.comp hγ)
  have hrect : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ leftCompressionRectangle :=
    fun t ht => modelCompressionTrajectory_left_mem_rectangle T hT0 p hppos hpx.1 hpy t ht
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun u => modelLevel (γ u)) (v t) t :=
    fun t _ => modelCompressionTrajectory_left_level T p hppos t
  have hnonpos : ∀ t ∈ Icc (0 : ℝ) 1, v t ≤ 0 := by
    intro t _
    have hg : 0 ≤ modelGradientSquare (γ t) := by
      exact add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
    have hb := mul_nonneg (mul_nonneg (modelCompressionRate_nonneg T hT0 p t)
      (expNegInvGlue.nonneg (modelLevel (γ t)))) hg
    dsimp only [v]
    nlinarith
  have hstart : modelLevel (γ 0) ≤ 200 := by
    have hr := hrect 0 (by norm_num)
    dsimp only [γ] at hr ⊢
    rw [modelCompressionTrajectory_zero] at hr ⊢
    exact leftCompressionRectangle_level_bound p hr hpy
  have htime : 200 - η < T * c := by
    have hb : 201 ≤ T * c := (div_le_iff₀ hc).mp hT
    linarith
  have hstep : ∀ t ∈ Icc (0 : ℝ) 1, η ≤ modelLevel (γ t) →
      v t ≤ (-T * c) * deriv Real.smoothTransition t := by
    intro t ht hft
    have hmG := hgrad (γ t) (hrect t ht) hft
    have hH := expNegInvGlue.monotone hft
    have hprod : c ≤ expNegInvGlue (modelLevel (γ t)) * modelGradientSquare (γ t) :=
      mul_le_mul hH hmG hm.le (expNegInvGlue.nonneg _)
    have hb := mul_le_mul_of_nonneg_left hprod (mul_nonneg hT0 (transition_deriv_nonneg t))
    have hcut := modelCompressionTrajectory_left_cut_one T hT0 p hppos hpx.1 hpy t ht
    dsimp only [v, modelCompressionRate]
    rw [hcut, mul_one]
    nlinarith
  have hend := weighted_endpoint_bound (fun t => modelLevel (γ t)) v hf hv hd hnonpos
    200 η c T hstart htime hstep
  exact hgap (γ 1) (hrect 1 (by norm_num)) (modelCompressionTrajectory_level_pos T p hppos 1).le hend
private theorem modelLevel_zero_x_le_three_carrier (p : Plane) (hz : modelLevel p = 0)
    (hx : p 0 ≤ 3) : p ∈ modelCarrier := by
  have hm : p ∈ {q : Plane | modelLevel q = 0} := hz
  rw [modelLevel_zero] at hm
  obtain ⟨s, hs⟩ := hm
  rw [← hs] at hx
  have hs2 : s ^ 2 ≤ 3 := by simpa only [riTemplate, Matrix.cons_val_zero] using hx
  change p ∈ closedModelMonogon ∨ p ∈ (riTemplate afterTime 0) '' Icc (-2 : ℝ) 2
  exact Or.inr ⟨s, ⟨by nlinarith, by nlinarith⟩, hs⟩

private theorem modelRightSpeed_lt_six (x : ℝ) (hx : 1 / 4 < x) (hx3 : x ≤ 3) :
    modelRightSpeed x < 6 := by
  have hfactor : x - (1 / 4) * cutoff (Real.sqrt x) ≤ x := by linarith [cutoff_nonneg (Real.sqrt x)]
  have hs : Real.sqrt x ≤ Real.sqrt 3 := Real.sqrt_le_sqrt hx3
  have hm : modelRightSpeed x ≤ 3 * Real.sqrt 3 := by
    calc
      modelRightSpeed x ≤ Real.sqrt x * x := mul_le_mul_of_nonneg_left hfactor (Real.sqrt_nonneg x)
      _ ≤ Real.sqrt 3 * 3 := mul_le_mul hs hx3 (by linarith) (Real.sqrt_nonneg 3)
      _ = 3 * Real.sqrt 3 := mul_comm _ _
  have he := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  nlinarith [Real.sqrt_nonneg 3]

private theorem actual_right_high_ratio_near_carrier (p : Plane) (hp : modelLevel p < 0)
    (hx : 1 / 4 < p 0) (hx3 : p 0 ≤ 3) (η : ℝ) (hη : 0 < η)
    (hu : (1 - η) * modelRightSpeed (p 0) ≤ |p 1|) :
    ∃ z ∈ modelCarrier, dist p z ≤ 6 * η := by
  let f := modelRightSpeed (p 0)
  have hf : 0 < f := modelRightSpeed_pos _ hx
  have hf6 : f < 6 := modelRightSpeed_lt_six _ hx hx3
  have hmul : η * f ≤ η * 6 := mul_le_mul_of_nonneg_left hf6.le hη.le
  have hy2 : (p 1) ^ 2 < f ^ 2 := by
    dsimp only [modelLevel] at hp
    rw [modelRightSpeed_square _ (by linarith)] at hp
    linarith
  let z : Plane := ![p 0, if 0 ≤ p 1 then f else -f]
  have hz : modelLevel z = 0 := by
    dsimp only [modelLevel, z]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [modelRightSpeed_square _ (by linarith)]
    split_ifs <;> ring
  have hzcar : z ∈ modelCarrier := modelLevel_zero_x_le_three_carrier z hz (by
    simpa only [z, Matrix.cons_val_zero] using hx3)
  refine ⟨z, hzcar, ?_⟩
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (show 0 ≤ 6 * η by positivity)).mpr
  intro i
  fin_cases i
  · change |p 0 - p 0| ≤ 6 * η
    rw [sub_self, abs_zero]
    positivity
  · change |p 1 - (if 0 ≤ p 1 then f else -f)| ≤ 6 * η
    by_cases hy : 0 ≤ p 1
    · rw [ite_eq_left hy]
      rw [abs_of_nonneg hy] at hu
      have hdiff : p 1 - f ≤ 0 := by nlinarith
      rw [abs_of_nonpos hdiff]
      nlinarith
    · rw [ite_eq_right hy]
      rw [abs_of_neg (lt_of_not_ge hy)] at hu
      have hdiff : 0 ≤ p 1 + f := by nlinarith
      rw [sub_neg_eq_add, abs_of_nonneg hdiff]
      nlinarith

private theorem actual_right_high_ratio_initial_x (p : Plane)
    (hx : 1 / 4 < p 0) (hpy : (p 1) ^ 2 ≤ 25) (η : ℝ) (hη : η ≤ 1 / 100)
    (hu : 1 - η ≤ |p 1 / modelRightSpeed (p 0)|) : p 0 < 3 := by
  by_contra hn
  have hq := modelQ_ge_twentyseven (p 0) (le_of_not_gt hn)
  rw [modelRightSpeed_square _ (by linarith)] at hq
  let u := p 1 / modelRightSpeed (p 0)
  have huabs : 99 / 100 ≤ |u| := by linarith
  have hu2 : (99 / 100 : ℝ) ^ 2 ≤ u ^ 2 := by
    nlinarith [sq_abs u, sq_nonneg (|u| - 99 / 100)]
  have hf := modelRightSpeed_pos _ hx
  have he : u * modelRightSpeed (p 0) = p 1 := div_mul_cancel₀ _ hf.ne'
  have hy2 : (p 1) ^ 2 = u ^ 2 * modelRightSpeed (p 0) ^ 2 := by rw [← he]; ring
  have hb := mul_le_mul hu2 hq (by norm_num : (0 : ℝ) ≤ 27) (sq_nonneg u)
  nlinarith

private def modelBasePoint : Plane := ![1 / 4, 0]

private theorem modelBasePoint_carrier : modelBasePoint ∈ modelCarrier := by
  apply Or.inl
  norm_num [closedModelMonogon, modelBasePoint]

private theorem modelRightSpeed_quarter : modelRightSpeed (1 / 4) = 0 := by
  have hs : |Real.sqrt (1 / 4 : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [modelRightSpeed, cutoff_one hs]
  ring

private theorem actual_right_base_collar (δ : ℝ) (hδ : 0 < δ) : ∃ d : ℝ, 0 < d ∧
    ∀ p : Plane, 1 / 4 < p 0 → p 0 ≤ 1 / 4 + d → modelLevel p < 0 → dist p modelBasePoint < δ := by
  have hf := (modelRightSpeed_smoothAt (1 / 4) (by norm_num)).continuousAt
  obtain ⟨r, hr, hnear⟩ := Metric.continuousAt_iff.mp hf (δ / 2) (by linarith)
  let d := min (r / 2) (δ / 2)
  have hd : 0 < d := lt_min (by linarith) (by linarith)
  refine ⟨d, hd, ?_⟩
  intro p hx hxd hp
  have hxδ : |p 0 - 1 / 4| < δ := by
    rw [abs_of_pos (by linarith : 0 < p 0 - 1 / 4)]
    have hb := min_le_right (r / 2) (δ / 2)
    linarith
  have hxr : dist (p 0) (1 / 4 : ℝ) < r := by
    rw [Real.dist_eq, abs_of_pos (by linarith : 0 < p 0 - 1 / 4)]
    have hb := min_le_left (r / 2) (δ / 2)
    linarith
  have hfn := hnear hxr
  rw [modelRightSpeed_quarter, Real.dist_eq, sub_zero,
    abs_of_pos (modelRightSpeed_pos _ hx)] at hfn
  have hy2 : (p 1) ^ 2 < modelRightSpeed (p 0) ^ 2 := by
    dsimp only [modelLevel] at hp
    rw [modelRightSpeed_square _ (by linarith)] at hp
    linarith
  have hfy := modelRightSpeed_pos _ hx
  have hyδ : |p 1| < δ := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  rw [dist_eq_norm]
  apply (pi_norm_lt_iff hδ).mpr
  intro i
  fin_cases i
  · change |p 0 - 1 / 4| < δ
    exact hxδ
  · change |p 1 - 0| < δ
    simpa only [sub_zero] using hyδ

private theorem actual_carrier_uniform_tube (O : Set Plane) (hO : IsOpen O)
    (hcarrier : modelCarrier ⊆ O) : ∃ δ : ℝ, 0 < δ ∧
      ∀ p z : Plane, z ∈ modelCarrier → dist p z < δ → p ∈ O := by
  obtain ⟨δ, hδ, hsubset⟩ := modelCarrier_compact.exists_thickening_subset_open hO hcarrier
  exact ⟨δ, hδ, fun p z hz hdist => hsubset (Metric.mem_thickening_iff.mpr ⟨z, hz, hdist⟩)⟩

private theorem actual_right_speed_minimum (d : ℝ) (hd : 0 < d) : ∃ m : ℝ, 0 < m ∧
    ∀ x ∈ Icc (1 / 4 + d) (5 : ℝ), m ≤ modelRightSpeed x := by
  have hcont : ContinuousOn modelRightSpeed (Icc (1 / 4 + d) (5 : ℝ)) := by
    intro x hx
    exact (modelRightSpeed_smoothAt x (by linarith [hx.1])).continuousAt.continuousWithinAt
  by_cases hn : (Icc (1 / 4 + d) (5 : ℝ)).Nonempty
  · obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn hn hcont
    exact ⟨modelRightSpeed x, modelRightSpeed_pos x (by linarith [hx.1]), fun y hy => hmin hy⟩
  · exact ⟨1, by norm_num, fun x hx => False.elim (hn ⟨x, hx⟩)⟩

private theorem modelCompressionTrajectory_right_y_ratio (T : ℝ) (p : Plane)
    (hp : modelLevel p < 0) (hx : 1 / 4 < p 0) (t : ℝ) :
    modelCompressionTrajectory T p t 1 =
      (p 1 / modelRightSpeed (p 0)) * modelRightSpeed (modelCompressionTrajectory T p t 0) := by
  have he := modelRightRatio_conserved T p hp hx t
  dsimp only [modelRightRatio] at he
  exact (div_eq_iff (modelRightSpeed_pos _ (modelCompressionTrajectory_right_quarter T p hp hx t)).ne').mp he

private theorem actual_right_low_ratio_level_gap (T : ℝ) (p : Plane) (hp : modelLevel p < 0)
    (hx : 1 / 4 < p 0) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hu : |p 1 / modelRightSpeed (p 0)| ≤ 1 - η) (m : ℝ) (hm : 0 < m)
    (t : ℝ) (hfm : m ≤ modelRightSpeed (modelCompressionTrajectory T p t 0)) :
    m ^ 2 * η ≤ -modelLevel (modelCompressionTrajectory T p t) := by
  let u := p 1 / modelRightSpeed (p 0)
  have hu2 : u ^ 2 ≤ (1 - η) ^ 2 := by
    have hu' : |u| ≤ 1 - η := hu
    have hb := mul_le_mul hu' hu' (abs_nonneg u) (sub_nonneg.mpr hη1)
    simpa only [← pow_two, sq_abs] using hb
  have hratio : η ≤ 1 - u ^ 2 := by nlinarith
  have hf2 : m ^ 2 ≤ modelRightSpeed (modelCompressionTrajectory T p t 0) ^ 2 := by nlinarith
  have hb := mul_le_mul hratio hf2 (sq_nonneg m) (by linarith : 0 ≤ 1 - u ^ 2)
  have hy := modelCompressionTrajectory_right_y_ratio T p hp hx t
  dsimp only [modelLevel]
  rw [hy, modelRightSpeed_square _ (by linarith [modelCompressionTrajectory_right_quarter T p hp hx t])]
  nlinarith

private theorem actual_right_low_uniform_endpoint (d : ℝ) (hd : 0 < d)
    (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) : ∃ TR : ℝ, 0 < TR ∧
      ∀ T : ℝ, TR ≤ T → ∀ p : Plane, modelLevel p < 0 → 1 / 4 < p 0 → p 0 ≤ 5 →
      |p 1 / modelRightSpeed (p 0)| ≤ 1 - η → modelCompressionFlow T 1 p 0 ≤ 1 / 4 + d := by
  obtain ⟨m, hm, hmin⟩ := actual_right_speed_minimum d hd
  let c := expNegInvGlue d * expNegInvGlue (m ^ 2 * η) * m
  have hmeta : 0 < m ^ 2 * η := mul_pos (sq_pos_of_pos hm) hη
  have hc : 0 < c := mul_pos (mul_pos (expNegInvGlue.pos_of_pos hd)
    (expNegInvGlue.pos_of_pos hmeta)) hm
  refine ⟨6 / c, div_pos (by norm_num) hc, ?_⟩
  intro T hT p hp hx hx5 hu
  have hT0 : 0 ≤ T := (div_pos (by norm_num : (0 : ℝ) < 6) hc).le.trans hT
  let γ := modelCompressionTrajectory T p
  let v : ℝ → ℝ := fun t => -modelCompressionRate T p t * expNegInvGlue (γ t 0 - 1 / 4) *
    expNegInvGlue (-modelLevel (γ t)) * modelRightSpeed (γ t 0)
  have hγ : Continuous γ := (modelCompressionTrajectory_smooth T p).continuous
  have hf : Continuous (fun t => γ t 0) := (continuous_apply (0 : Fin 2)).comp hγ
  have hspeed : Continuous (fun t => modelRightSpeed (γ t 0)) :=
    continuous_iff_continuousAt.mpr (fun t =>
      (modelRightSpeed_smoothAt _ (by linarith [modelCompressionTrajectory_right_quarter T p hp hx t])).continuousAt.comp hf.continuousAt)
  have hlevel : Continuous (fun t => modelLevel (γ t)) := modelLevel_smooth.continuous.comp hγ
  have hv : Continuous v :=
    (((modelCompressionRate_continuous T p).neg.mul ((expNegInvGlue.contDiff : ContDiff ℝ ∞ expNegInvGlue).continuous.comp (hf.sub continuous_const))).mul
      ((expNegInvGlue.contDiff : ContDiff ℝ ∞ expNegInvGlue).continuous.comp hlevel.neg)).mul hspeed
  have hvd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun u => γ u 0) (v t) t :=
    fun t _ => modelCompressionTrajectory_right_x T p hp t
  have hvnonpos : ∀ t ∈ Icc (0 : ℝ) 1, v t ≤ 0 :=
    fun t _ => modelCompressionTrajectory_right_x_nonpos T hT0 p hp hx t
  have hstart : γ 0 0 ≤ 5 := by
    change modelCompressionTrajectory T p 0 0 ≤ 5
    simpa only [modelCompressionTrajectory_zero] using hx5
  have htime : 5 - (1 / 4 + d) < T * c := by
    have hb : 6 ≤ T * c := (div_le_iff₀ hc).mp hT
    linarith
  have hstep : ∀ t ∈ Icc (0 : ℝ) 1, 1 / 4 + d ≤ γ t 0 →
      v t ≤ (-T * c) * deriv Real.smoothTransition t := by
    intro t ht hxd
    have hxupper := (modelCompressionTrajectory_right_x_le T hT0 p hp hx t ht).trans hx5
    have hfm := hmin (γ t 0) ⟨hxd, hxupper⟩
    have hgap := actual_right_low_ratio_level_gap T p hp hx η hη hη1 hu m hm t hfm
    have ha := expNegInvGlue.monotone (show d ≤ γ t 0 - 1 / 4 by linarith)
    have hb := expNegInvGlue.monotone hgap
    have hprod : c ≤ expNegInvGlue (γ t 0 - 1 / 4) * expNegInvGlue (-modelLevel (γ t)) * modelRightSpeed (γ t 0) :=
      mul_le_mul (mul_le_mul ha hb (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))
        hfm hm.le (mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))
    have hweighted := mul_le_mul_of_nonneg_left hprod (mul_nonneg hT0 (transition_deriv_nonneg t))
    have hcut := modelCompressionTrajectory_right_cut_one T hT0 p hp hx hx5 t ht
    dsimp only [v, modelCompressionRate]
    rw [hcut, mul_one]
    nlinarith
  exact weighted_endpoint_bound (fun t => γ t 0) v hf hv hvd hvnonpos
    5 (1 / 4 + d) c T hstart htime hstep

private theorem actual_right_uniform_compression (O : Set Plane) (hO : IsOpen O)
    (hcarrier : modelCarrier ⊆ O) : ∃ TR : ℝ, 0 < TR ∧ ∀ T : ℝ, TR ≤ T →
      ∀ p : Plane, euclideanSquare p ≤ 25 → modelLevel p < 0 → 1 / 4 < p 0 → modelCompressionFlow T 1 p ∈ O := by
  obtain ⟨δ, hδ, htube⟩ := actual_carrier_uniform_tube O hO hcarrier
  obtain ⟨d, hd, hbase⟩ := actual_right_base_collar δ hδ
  let η := min (1 / 100 : ℝ) (δ / 12)
  have hη : 0 < η := lt_min (by norm_num) (div_pos hδ (by norm_num))
  have hηsmall : η ≤ 1 / 100 := min_le_left _ _
  have hη1 : η ≤ 1 := hηsmall.trans (by norm_num)
  have hηδ : 6 * η < δ := by
    have hh := min_le_right (1 / 100 : ℝ) (δ / 12)
    linarith
  obtain ⟨TR, hTR, hlow⟩ := actual_right_low_uniform_endpoint d hd η hη hη1
  refine ⟨TR, hTR, ?_⟩
  intro T hT p hpdisk hp hx
  have hT0 : 0 ≤ T := hTR.le.trans hT
  obtain ⟨hpx, hpy⟩ := closedEuclideanDisk5_coordinate_bounds p hpdisk
  by_cases hu : |p 1 / modelRightSpeed (p 0)| ≤ 1 - η
  · have hend := hlow T hT p hp hx hpx.2 hu
    have hdist := hbase (modelCompressionFlow T 1 p)
      (modelCompressionTrajectory_right_quarter T p hp hx 1) hend
      (modelCompressionTrajectory_level_neg T p hp 1)
    exact htube _ modelBasePoint modelBasePoint_carrier hdist
  · have hhigh : 1 - η ≤ |p 1 / modelRightSpeed (p 0)| := (lt_of_not_ge hu).le
    have hx3 := actual_right_high_ratio_initial_x p hx hpy η hηsmall hhigh
    have hxtrack : modelCompressionTrajectory T p 1 0 ≤ 3 :=
      (modelCompressionTrajectory_right_x_le T hT0 p hp hx 1 (by norm_num)).trans hx3.le
    have hy := modelCompressionTrajectory_right_y_ratio T p hp hx 1
    have hft := modelRightSpeed_pos _ (modelCompressionTrajectory_right_quarter T p hp hx 1)
    have hnear : (1 - η) * modelRightSpeed (modelCompressionTrajectory T p 1 0) ≤
        |modelCompressionTrajectory T p 1 1| := by
      rw [hy, abs_mul, abs_of_pos hft]
      exact mul_le_mul_of_nonneg_right hhigh hft.le
    obtain ⟨z, hz, hdist⟩ := actual_right_high_ratio_near_carrier (modelCompressionTrajectory T p 1)
      (modelCompressionTrajectory_level_neg T p hp 1)
      (modelCompressionTrajectory_right_quarter T p hp hx 1) hxtrack η hη hnear
    exact htube _ z hz (hdist.trans_lt hηδ)

private theorem modelLevel_neg_quarter_monogon (p : Plane) (hp : modelLevel p < 0)
    (hx : p 0 ≤ 1 / 4) : p ∈ closedModelMonogon := by
  have hx0 : 0 ≤ p 0 := by
    by_contra hn
    have hq := modelQ_neg (p 0) (lt_of_not_ge hn)
    dsimp only [modelLevel] at hp
    nlinarith [sq_nonneg (p 1)]
  have hq := modelQ_eq_polynomial (show p 0 ≤ 1 by linarith)
  dsimp only [modelLevel] at hp
  rw [hq] at hp
  exact ⟨hx0, hx, by linarith⟩

private theorem modelCompressionFlow_level_zero_fixed (T t : ℝ) (p : Plane) (hp : modelLevel p = 0) :
    modelCompressionFlow T t p = p := by
  have hm : p ∈ {q : Plane | modelLevel q = 0} := hp
  rw [modelLevel_zero] at hm
  obtain ⟨s, hs⟩ := hm
  rw [← hs, modelCompressionFlow_graph_fixed]

/-- 실제 cut-flow의 가중비교와 actual compact 최소값에서 전체 닫힌 유클리드5원판 압축을 출력한다. -/
private theorem actual_model_uniform_compression (O : Set Plane) (hO : IsOpen O)
    (hcarrier : modelCarrier ⊆ O) : ∃ T : ℝ, 0 < T ∧
      ∀ p : Plane, euclideanSquare p ≤ 25 → modelCompressionFlow T 1 p ∈ O := by
  obtain ⟨TL, hTL, hleft⟩ := actual_left_uniform_compression O hO hcarrier
  obtain ⟨TR, _, hright⟩ := actual_right_uniform_compression O hO hcarrier
  let T := max TL TR
  have hT : 0 < T := hTL.trans_le (le_max_left _ _)
  refine ⟨T, hT, ?_⟩
  intro p hpdisk
  rcases lt_trichotomy (modelLevel p) 0 with hneg | hzero | hpos
  · by_cases hx : p 0 ≤ 1 / 4
    · have hm := modelLevel_neg_quarter_monogon p hneg hx
      rw [modelCompressionFlow_monogon_fixed T 1 p hm]
      exact hcarrier (Or.inl hm)
    · exact hright T (le_max_right _ _) p hpdisk hneg (lt_of_not_ge hx)
  · rw [modelCompressionFlow_level_zero_fixed T 1 p hzero]
    obtain ⟨_, hpy⟩ := closedEuclideanDisk5_coordinate_bounds p hpdisk
    have hx : p 0 ≤ 3 := by
      by_contra hn
      have hq := modelQ_ge_twentyseven (p 0) (lt_of_not_ge hn).le
      dsimp only [modelLevel] at hzero
      linarith
    exact hcarrier (modelLevel_zero_x_le_three_carrier p hzero hx)
  · exact hleft T (le_max_left _ _) p hpdisk hpos

private theorem kappaExplicitFlow_after_tracking (t s : ℝ) :
    kappaExplicitFlow t (affinePlane (riTemplate afterTime 0 s)) =
      affinePlane (riTemplate afterTime 0 (kappaAt t s)) := by
  simpa only [kappaTrack, kappaAt_left_stationary 0 le_rfl] using kappaExplicitFlow_tracking t s

private theorem kappaExplicitFlow_final_after (s : ℝ) :
    kappaExplicitFlow 1 (affinePlane (riTemplate afterTime 0 s)) =
      affinePlane (riTemplate afterTime 0 (kappaClock s)) := by
  simpa only [kappaAt_right_stationary 1 le_rfl] using kappaExplicitFlow_after_tracking 1 s

private theorem kappaClock_half_interval (s : ℝ) (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    kappaClock s ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
  have hl := kappaClock_strictMono.monotone hs.1
  have hr := kappaClock_strictMono.monotone hs.2
  rw [kappaClock_minus_half] at hl
  rw [kappaClock_half] at hr
  exact ⟨hl, hr⟩

private theorem kappaClock_right_fixedBsector (s : ℝ) (hs : 1 / 2 ≤ s) (hs10 : s ≤ 10) :
    modelDirection (kappaClock s) ∈ fixedBsector := by
  let u := clockEpsilon / 11 * (s - 1 / 2)
  have hc : 0 ≤ clockEpsilon / 11 := div_nonneg clockEpsilon_pos.le (by norm_num)
  have hu0 : 0 ≤ u := mul_nonneg hc (sub_nonneg.mpr hs)
  have hub : u ≤ (19 / 22 : ℝ) * clockEpsilon := by
    have hm := mul_le_mul_of_nonneg_left (show s - 1 / 2 ≤ 19 / 2 by linarith) hc
    dsimp only [u]
    nlinarith
  have hu : |u| < modelTailSectorRadius := by
    rw [abs_of_nonneg hu0]
    have hm := modelTailSectorRadius_pos
    linarith [clockEpsilon_tail_small]
  rw [kappaClock_right_collar s hs hs10]
  exact (model_tail_sector u hu).2

private theorem kappaClock_left_fixedBsector (s : ℝ) (hs : s ≤ -1 / 2) (hs10 : -10 ≤ s) :
    modelDirection (kappaClock s) ∈ fixedBsector := by
  let u := clockEpsilon / 11 * (s + 1 / 2)
  have hc : 0 ≤ clockEpsilon / 11 := div_nonneg clockEpsilon_pos.le (by norm_num)
  have hu0 : u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc (by linarith)
  have hub : -u ≤ (19 / 22 : ℝ) * clockEpsilon := by
    have hm := mul_le_mul_of_nonneg_left (show -19 / 2 ≤ s + 1 / 2 by linarith) hc
    dsimp only [u]
    nlinarith
  have hu : |u| < modelTailSectorRadius := by
    rw [abs_of_nonpos hu0]
    have hm := modelTailSectorRadius_pos
    linarith [clockEpsilon_tail_small]
  rw [kappaClock_left_collar s hs hs10]
  exact (model_tail_sector u hu).1

/-- 실제 affine→κ→P→N 합성이다. Q의 원판 압축 전 기본 전역 native chart. -/
private def basicPlane : Plane ≃ₘ[ℝ] Plane :=
  affinePlane.trans ((kappaExplicitFlow 1).trans ((polarPlaneFlow 1).trans normalizer))

private theorem basicPlane_apply (p : Plane) :
    basicPlane p = normalizer (polarPlaneFlow 1 (kappaExplicitFlow 1 (affinePlane p))) := rfl

private theorem basicPlane_inner_matching (s : ℝ) (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    basicPlane (riTemplate afterTime 0 s) = afterRIII.curve (clockPoint (clockTime clockEpsilon s)) := by
  rw [basicPlane_apply, kappaExplicitFlow_final_after,
    polarPlaneFlow_final_matching _ (kappaClock_half_interval s hs)]
  dsimp only [normalizedLoop]
  rw [normalizer.apply_symm_apply]
  have hi : kappa.symm (kappaClock s) = s := by
    rw [← kappa_apply]
    exact kappa.symm_apply_apply s
  rw [hi]

private theorem basicPlane_right_matching (s : ℝ) (hs : 1 / 2 ≤ s) (hs10 : s ≤ 10) :
    basicPlane (riTemplate afterTime 0 s) = afterRIII.curve (clockPoint (clockTime clockEpsilon s)) := by
  rw [basicPlane_apply, kappaExplicitFlow_final_after,
    polarPlaneFlow_fixedBsector 1 _ (kappaClock_right_fixedBsector s hs hs10)]
  exact normalizer_kappa_right_collar s hs hs10

private theorem basicPlane_left_matching (s : ℝ) (hs : s ≤ -1 / 2) (hs10 : -10 ≤ s) :
    basicPlane (riTemplate afterTime 0 s) = afterRIII.curve (clockPoint (clockTime clockEpsilon s)) := by
  rw [basicPlane_apply, kappaExplicitFlow_final_after,
    polarPlaneFlow_fixedBsector 1 _ (kappaClock_left_fixedBsector s hs hs10)]
  exact normalizer_kappa_left_collar s hs hs10

private theorem basicPlane_closed_matching (s : ℝ) (hs : s ∈ Icc (-10 : ℝ) 10) :
    basicPlane (riTemplate afterTime 0 s) = afterRIII.curve (clockPoint (clockTime clockEpsilon s)) := by
  by_cases hl : s ≤ -1 / 2
  · exact basicPlane_left_matching s hl hs.1
  · by_cases hr : 1 / 2 ≤ s
    · exact basicPlane_right_matching s hr hs.2
    · exact basicPlane_inner_matching s ⟨(lt_of_not_ge hl).le, (lt_of_not_ge hr).le⟩
private def modelCenterPoint : Plane := ![1 / 8, 0]

private theorem basicPlane_modelCenter_zero : basicPlane modelCenterPoint = 0 := by
  have ha : affinePlane modelCenterPoint = 0 := by
    change affineMap modelCenterPoint = 0
    ext i
    fin_cases i <;> norm_num [affineMap, modelCenterPoint]
  rw [basicPlane_apply, ha, kappaExplicitFlow_origin, polarPlaneFlow_origin, normalizer_origin]

private theorem actual_loop_clock_from_half (r : LoopClock) :
    ∃ s ∈ Icc (-1 / 2 : ℝ) (1 / 2), clockTime clockEpsilon s = r.val := by
  have hr : r.val ∈ Icc (clockTime clockEpsilon (1 / 2)) (clockTime clockEpsilon (-1 / 2)) := by
    rw [(clockTime_anchors clockEpsilon).1, (clockTime_anchors clockEpsilon).2]
    exact r.prop
  exact intermediate_value_Icc' (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
    chosen_clockTime_smooth.continuous.continuousOn hr

private theorem basicPlane_gauge_one_level_zero (p : Plane) (hp : radialGauge (basicPlane p) = 1) :
    modelLevel p = 0 := by
  obtain ⟨r, hr⟩ := (radialGauge_eq_one_iff (basicPlane p)).mp hp
  obtain ⟨s, hs, hc⟩ := actual_loop_clock_from_half r
  have he : basicPlane (riTemplate afterTime 0 s) = basicPlane p := by
    rw [basicPlane_inner_matching s hs, hc]
    exact hr.symm
  have hpre := basicPlane.injective he
  have hz : riTemplate afterTime 0 s ∈ {q : Plane | modelLevel q = 0} := by
    rw [modelLevel_zero]
    exact ⟨s, rfl⟩
  rwa [hpre] at hz

private theorem continuous_path_lt_one (f : ℝ → ℝ) (hf : Continuous f) (hstart : f 0 < 1)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 1) : ∀ t ∈ Icc (0 : ℝ) 1, f t < 1 := by
  intro t ht
  by_contra hn
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc ht.1 hf.continuousOn ⟨hstart.le, le_of_not_gt hn⟩
  exact hne u ⟨hu.1, hu.2.trans ht.2⟩ he

private theorem modelLevel_axis_negative (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) (1 / 4)) :
    modelLevel (![x, 0] : Plane) < 0 := by
  have hq : 0 < modelQ x := by
    rw [modelQ_eq_polynomial (by linarith [hx.2])]
    exact mul_pos hx.1 (sq_pos_of_ne_zero (sub_ne_zero.mpr hx.2.ne))
  simpa only [modelLevel, Matrix.cons_val_zero, Matrix.cons_val_one, zero_pow (by norm_num : 2 ≠ 0), zero_sub]
    using neg_neg_of_pos hq

private theorem basicPlane_axis_gauge_lt_one (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) (1 / 4)) :
    radialGauge (basicPlane (![x, 0] : Plane)) < 1 := by
  let γ : ℝ → Plane := fun t => ![(1 - t) * (1 / 8) + t * x, 0]
  have hγ : Continuous γ := by dsimp only [γ]; fun_prop
  have hg := radialGauge_continuous.comp (basicPlane.continuous.comp hγ)
  have hs : radialGauge (basicPlane (γ 0)) < 1 := by
    have he : γ 0 = modelCenterPoint := by ext i; fin_cases i <;> norm_num [γ, modelCenterPoint]
    rw [he, basicPlane_modelCenter_zero, radialGauge_zero]
    norm_num
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, radialGauge (basicPlane (γ t)) ≠ 1 := by
    intro t ht he
    have hxx : (1 - t) * (1 / 8) + t * x ∈ Ioo (0 : ℝ) (1 / 4) := by
      have hb := (convex_Ioo (0 : ℝ) (1 / 4))
        (show (1 / 8 : ℝ) ∈ Ioo (0 : ℝ) (1 / 4) by norm_num) hx
        (sub_nonneg.mpr ht.2) ht.1 (show 1 - t + t = 1 by ring)
      simpa only [smul_eq_mul] using hb
    have hn := modelLevel_axis_negative _ hxx
    exact hn.ne (basicPlane_gauge_one_level_zero (γ t) he)
  have hb := continuous_path_lt_one _ hg hs hne 1 (by norm_num)
  have he : γ 1 = (![x, 0] : Plane) := by ext i; fin_cases i <;> norm_num [γ]
  dsimp only [Function.comp_def] at hb
  rwa [he] at hb

private theorem basicPlane_inside_monogon_gauge_lt_one (p : Plane) (hx : p 0 ∈ Ioo (0 : ℝ) (1 / 4))
    (hp : modelLevel p < 0) : radialGauge (basicPlane p) < 1 := by
  let γ : ℝ → Plane := fun t => ![p 0, t * p 1]
  have hγ : Continuous γ := by dsimp only [γ]; fun_prop
  have hg := radialGauge_continuous.comp (basicPlane.continuous.comp hγ)
  have hs : radialGauge (basicPlane (γ 0)) < 1 := by
    have he : γ 0 = (![p 0, 0] : Plane) := by ext i; fin_cases i <;> norm_num [γ]
    rw [he]
    exact basicPlane_axis_gauge_lt_one _ hx
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, radialGauge (basicPlane (γ t)) ≠ 1 := by
    intro t ht he
    have ht2 : t ^ 2 ≤ 1 := by
      have hm := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
      nlinarith [ht.2]
    have hb := mul_le_mul_of_nonneg_right ht2 (sq_nonneg (p 1))
    have hl : modelLevel (γ t) < 0 := by
      dsimp only [modelLevel, γ] at hp ⊢
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith
    exact hl.ne (basicPlane_gauge_one_level_zero (γ t) he)
  have hb := continuous_path_lt_one _ hg hs hne 1 (by norm_num)
  have he : γ 1 = p := by ext i; fin_cases i <;> norm_num [γ]
  dsimp only [Function.comp_def] at hb
  rwa [he] at hb

private theorem modelMonogon_level_nonpos (p : Plane) (hp : p ∈ closedModelMonogon) : modelLevel p ≤ 0 := by
  rw [modelLevel, modelQ_eq_polynomial (show p 0 ≤ 1 by linarith [hp.2.1])]
  linarith [hp.2.2]

private theorem modelMonogon_negative_x_interior (p : Plane) (hp : p ∈ closedModelMonogon)
    (hf : modelLevel p < 0) : p 0 ∈ Ioo (0 : ℝ) (1 / 4) := by
  have hx := hp.1
  have hxu := hp.2.1
  dsimp only [modelLevel] at hf
  rw [modelQ_eq_polynomial (show p 0 ≤ 1 by linarith)] at hf
  constructor
  · by_contra hn
    have he : p 0 = 0 := le_antisymm (le_of_not_gt hn) hx
    rw [he] at hf
    nlinarith [sq_nonneg (p 1)]
  · by_contra hn
    have he : p 0 = 1 / 4 := le_antisymm hxu (le_of_not_gt hn)
    rw [he] at hf
    nlinarith [sq_nonneg (p 1)]
private theorem basicPlane_monogon_foreign_guard (p : Plane) (hp : p ∈ closedModelMonogon)
    (z : Circle) (hz : z ∉ curlArc.chart.target) : basicPlane p ≠ afterRIII.curve z := by
  rcases lt_or_eq_of_le (modelMonogon_level_nonpos p hp) with hf | hf
  · intro he
    have hg := basicPlane_inside_monogon_gauge_lt_one p (modelMonogon_negative_x_interior p hp hf) hf
    have hw := whole_curve_gauge_ge_one z
    rw [← he] at hw
    linarith
  · have hm : p ∈ {q : Plane | modelLevel q = 0} := hf
    rw [modelLevel_zero] at hm
    obtain ⟨s, hs⟩ := hm
    have hx := hp.2.1
    rw [← hs] at hx
    have hs2 : s ^ 2 ≤ 1 / 4 := by simpa only [riTemplate, Matrix.cons_val_zero] using hx
    have hhalf : s ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by nlinarith, by nlinarith⟩
    rw [← hs, basicPlane_inner_matching s hhalf]
    simpa only [curlArcAt_apply] using curlArcAt_foreign_avoid clockEpsilon clockEpsilon_pos clockEpsilon_le
      s (by constructor <;> nlinarith [hhalf.1, hhalf.2]) z hz

private theorem basicPlane_carrier_foreign_guard (p : Plane) (hp : p ∈ modelCarrier)
    (z : Circle) (hz : z ∉ curlArc.chart.target) : basicPlane p ≠ afterRIII.curve z := by
  rcases hp with hmono | hgraph
  · exact basicPlane_monogon_foreign_guard p hmono z hz
  · obtain ⟨s, hs, he⟩ := hgraph
    rw [← he, basicPlane_closed_matching s ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    simpa only [curlArcAt_apply] using curlArcAt_foreign_avoid clockEpsilon clockEpsilon_pos clockEpsilon_le
      s (by constructor <;> linarith [hs.1, hs.2]) z hz

private def foreignImage : Set Plane := afterRIII.curve '' curlArc.chart.targetᶜ

private theorem foreignImage_compact : IsCompact foreignImage :=
  curlArc.chart.open_target.isClosed_compl.isCompact.image afterRIII.smooth.continuous

private def basicForeignTarget : Set Plane := (basicPlane ⁻¹' foreignImage)ᶜ

private theorem basicForeignTarget_open : IsOpen basicForeignTarget :=
  (foreignImage_compact.isClosed.preimage basicPlane.continuous).isOpen_compl

private theorem modelCarrier_subset_basicForeignTarget : modelCarrier ⊆ basicForeignTarget := by
  intro p hp
  change basicPlane p ∉ foreignImage
  rintro ⟨z, hz, he⟩
  exact basicPlane_carrier_foreign_guard p hp z hz he.symm

private theorem exists_foreign_compression_time : ∃ T : ℝ, 0 < T ∧
    ∀ p : Plane, euclideanSquare p ≤ 25 → modelCompressionFlow T 1 p ∈ basicForeignTarget :=
  actual_model_uniform_compression basicForeignTarget basicForeignTarget_open modelCarrier_subset_basicForeignTarget

private def foreignCompressionTime : ℝ := exists_foreign_compression_time.choose

private theorem foreignCompressionTime_pos : 0 < foreignCompressionTime := exists_foreign_compression_time.choose_spec.1

private theorem foreignCompressionTime_maps_disk (p : Plane) (hp : euclideanSquare p ≤ 25) :
    modelCompressionFlow foreignCompressionTime 1 p ∈ basicForeignTarget := exists_foreign_compression_time.choose_spec.2 p hp

/-- 실제 선택한 Q endpoint와 affine→κ→P→N의 전역 native 합성. -/
private def globalPlaneChart : Plane ≃ₘ[ℝ] Plane := (modelCompressionFlow foreignCompressionTime 1).trans basicPlane

private theorem globalPlaneChart_apply (p : Plane) :
    globalPlaneChart p = basicPlane (modelCompressionFlow foreignCompressionTime 1 p) := rfl

private theorem globalPlaneChart_closed_matching (s : ℝ) (hs : s ∈ Icc (-10 : ℝ) 10) :
    globalPlaneChart (riTemplate afterTime 0 s) = afterRIII.curve (clockPoint (clockTime clockEpsilon s)) := by
  rw [globalPlaneChart_apply, modelCompressionFlow_graph_fixed]
  exact basicPlane_closed_matching s hs

private theorem globalPlaneChart_whole_euclidean_disk_foreign_guard (p : Plane) (hp : euclideanSquare p ≤ 25)
    (z : Circle) (hz : z ∉ curlArc.chart.target) : globalPlaneChart p ≠ afterRIII.curve z := by
  have htarget := foreignCompressionTime_maps_disk p hp
  change basicPlane (modelCompressionFlow foreignCompressionTime 1 p) ∉ foreignImage at htarget
  intro he
  apply htarget
  exact ⟨z, hz, he.symm.trans (globalPlaneChart_apply p)⟩

private theorem plane_vector_basis_decomposition (p : Plane) :
    p = p 0 • (![(1 : ℝ), 0] : Plane) + p 1 • (![0, (1 : ℝ)] : Plane) := by
  ext i
  fin_cases i <;> simp

private theorem det2_linear_pair (A : Plane →L[ℝ] Plane) (p q : Plane) :
    det2 (A p) (A q) = det2 (A ![(1 : ℝ), 0]) (A ![0, (1 : ℝ)]) * det2 p q := by
  have hp : A p = p 0 • A ![(1 : ℝ), 0] + p 1 • A ![0, (1 : ℝ)] := by
    conv_lhs => rw [plane_vector_basis_decomposition p]
    rw [map_add, map_smul, map_smul]
  have hq : A q = q 0 • A ![(1 : ℝ), 0] + q 1 • A ![0, (1 : ℝ)] := by
    conv_lhs => rw [plane_vector_basis_decomposition q]
    rw [map_add, map_smul, map_smul]
  rw [hp, hq]
  simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private def nativeMapJacobian (f : Plane ≃ₘ[ℝ] Plane) (p : Plane) : ℝ :=
  det2 (fderiv ℝ (fun q : Plane => f q) p ![(1 : ℝ), 0])
    (fderiv ℝ (fun q : Plane => f q) p ![0, (1 : ℝ)])

private theorem nativeMapJacobian_trans (f g : Plane ≃ₘ[ℝ] Plane) (p : Plane) :
    nativeMapJacobian (f.trans g) p = nativeMapJacobian g (f p) * nativeMapJacobian f p := by
  have hf := (f.contDiff.differentiable (by simp) p).hasFDerivAt
  have hg := (g.contDiff.differentiable (by simp) (f p)).hasFDerivAt
  have he := (hg.comp p hf).fderiv
  change det2 (fderiv ℝ ((fun q : Plane => g q) ∘ (fun q : Plane => f q)) p ![(1 : ℝ), 0])
    (fderiv ℝ ((fun q : Plane => g q) ∘ (fun q : Plane => f q)) p ![0, (1 : ℝ)]) = _
  rw [he]
  exact det2_linear_pair (fderiv ℝ (fun q : Plane => g q) (f p))
    (fderiv ℝ (fun q : Plane => f q) p ![(1 : ℝ), 0])
    (fderiv ℝ (fun q : Plane => f q) p ![0, (1 : ℝ)])

private theorem nativeMapJacobian_trans_pos (f g : Plane ≃ₘ[ℝ] Plane)
    (hf : ∀ p : Plane, 0 < nativeMapJacobian f p) (hg : ∀ p : Plane, 0 < nativeMapJacobian g p)
    (p : Plane) : 0 < nativeMapJacobian (f.trans g) p := by
  rw [nativeMapJacobian_trans]
  exact mul_pos (hg (f p)) (hf p)

private theorem affinePlane_jacobian_value (p : Plane) : nativeMapJacobian affinePlane p = 3872 * Real.pi := by
  let A : Plane →L[ℝ] Plane := ContinuousLinearMap.pi
    ![(0 : Plane →L[ℝ] ℝ) - (22 : ℝ) • ContinuousLinearMap.proj (0 : Fin 2),
      (-176 * Real.pi) • ContinuousLinearMap.proj (1 : Fin 2)]
  have h0 : HasFDerivAt (fun q : Plane => (11 / 4 : ℝ) - 22 * q 0)
      ((0 : Plane →L[ℝ] ℝ) - (22 : ℝ) • ContinuousLinearMap.proj (0 : Fin 2)) p :=
    (hasFDerivAt_const (11 / 4 : ℝ) p).sub ((hasFDerivAt_apply (0 : Fin 2) p).const_mul (22 : ℝ))
  have h1 : HasFDerivAt (fun q : Plane => (-176 * Real.pi) * q 1)
      ((-176 * Real.pi : ℝ) • (ContinuousLinearMap.proj (1 : Fin 2) : Plane →L[ℝ] ℝ)) p := by
    have hproj : HasFDerivAt (fun q : Plane => q 1) (ContinuousLinearMap.proj (1 : Fin 2) : Plane →L[ℝ] ℝ) p :=
      hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) p
    simpa only [smul_eq_mul] using hproj.const_mul (-176 * Real.pi : ℝ)
  have hf : HasFDerivAt (fun q : Plane => ![(11 / 4 : ℝ) - 22 * q 0, (-176 * Real.pi) * q 1]) A p := by
    apply hasFDerivAt_pi.mpr
    intro i
    fin_cases i
    · change HasFDerivAt (fun q : Plane => (11 / 4 : ℝ) - 22 * q 0)
        ((0 : Plane →L[ℝ] ℝ) - (22 : ℝ) • ContinuousLinearMap.proj (0 : Fin 2)) p
      exact h0
    · change HasFDerivAt (fun q : Plane => (-176 * Real.pi) * q 1)
        ((-176 * Real.pi) • ContinuousLinearMap.proj (1 : Fin 2)) p
      exact h1
  have ha : affineMap = (fun q : Plane => ![(11 / 4 : ℝ) - 22 * q 0, (-176 * Real.pi) * q 1]) := by
    funext q
    ext i
    fin_cases i
    · change -11 / 4 - 22 * (q 0 - 1 / 4) = (11 / 4 : ℝ) - 22 * q 0
      ring
    · change (-176 : ℝ) * Real.pi * q 1 = (-176 * Real.pi) * q 1
      ring
  have hfd : fderiv ℝ (fun q : Plane => affinePlane q) p = A := by
    have hactual : HasFDerivAt (fun q : Plane => affinePlane q) A p := by
      change HasFDerivAt affineMap A p
      rw [ha]
      exact hf
    exact hactual.fderiv
  rw [nativeMapJacobian, hfd]
  norm_num [A, det2]; ring

private theorem affinePlane_jacobian_pos (p : Plane) : 0 < nativeMapJacobian affinePlane p := by
  rw [affinePlane_jacobian_value]
  exact mul_pos (by norm_num) Real.pi_pos

private theorem basicPlane_jacobian_pos (p : Plane) : 0 < nativeMapJacobian basicPlane p :=
  nativeMapJacobian_trans_pos affinePlane _ affinePlane_jacobian_pos
    (fun q => nativeMapJacobian_trans_pos (kappaExplicitFlow 1) _
      (kappaExplicitFlow_jacobian_pos 1) (fun r => nativeMapJacobian_trans_pos (polarPlaneFlow 1) normalizer
        (polarPlaneFlow_jacobian_pos 1) normalizer_jacobian_pos r) q) p

private theorem globalPlaneChart_jacobian_pos (p : Plane) : 0 < nativeMapJacobian globalPlaneChart p :=
  nativeMapJacobian_trans_pos (modelCompressionFlow foreignCompressionTime 1) basicPlane
    (modelCompressionFlow_jacobian_pos foreignCompressionTime 1) basicPlane_jacobian_pos p
noncomputable def threeCurve (z : Circle) : Plane := by
  classical
  exact if z ∈ curlArc.chart.target then
    globalPlaneChart (riTemplate beforeTime 0 (curlArc.chart.symm z)) else afterRIII.curve z

private theorem threeCurve_on_arc (s : ℝ) (hs : s ∈ Ioo (-10 : ℝ) 10) :
    threeCurve (curlArc.chart s) = globalPlaneChart (riTemplate beforeTime 0 s) := by
  have hsource : s ∈ curlArc.chart.source := by rw [curlArc.source_eq]; exact hs
  rw [threeCurve, ite_eq_left (curlArc.chart.map_source hsource), curlArc.chart.left_inv hsource]

private theorem afterRIII_on_curl_arc (s : ℝ) (hs : s ∈ Ioo (-10 : ℝ) 10) :
    afterRIII.curve (curlArc.chart s) = globalPlaneChart (riTemplate afterTime 0 s) := by
  change afterRIII.curve ((curlArcAt clockEpsilon clockEpsilon_pos clockEpsilon_le).chart s) = _
  rw [curlArcAt_apply]
  exact (globalPlaneChart_closed_matching s ⟨hs.1.le, hs.2.le⟩).symm

private theorem threeCurve_outside_arc (z : Circle) (hz : z ∉ curlArc.chart.target) :
    threeCurve z = afterRIII.curve z := by rw [threeCurve, ite_eq_right hz]

private def sourceChangeCore : Set Circle := curlArc.chart '' Icc (-3 / 2 : ℝ) (3 / 2)

private theorem sourceChangeCore_subset_arc : sourceChangeCore ⊆ curlArc.chart.target := by
  rintro z ⟨s, hs, he⟩
  rw [← he]
  apply curlArc.chart.map_source
  rw [curlArc.source_eq]
  constructor <;> linarith [hs.1, hs.2]

private theorem sourceChangeCore_compact : IsCompact sourceChangeCore := by
  apply isCompact_Icc.image_of_continuousOn
  apply curlArc.chart.continuousOn.mono
  intro s hs
  rw [curlArc.source_eq]
  constructor <;> linarith [hs.1, hs.2]

private theorem threeCurve_change_in_sourceCore (z : Circle) (hz : threeCurve z ≠ afterRIII.curve z) :
    z ∈ sourceChangeCore := by
  have htarget : z ∈ curlArc.chart.target := by
    by_contra hn
    exact hz (threeCurve_outside_arc z hn)
  let s := curlArc.chart.symm z
  have hs : s ∈ Ioo (-10 : ℝ) 10 := by
    have hm := curlArc.chart.map_target htarget
    rwa [curlArc.source_eq] at hm
  have he : curlArc.chart s = z := curlArc.chart.right_inv htarget
  have htemplates : riTemplate beforeTime 0 s ≠ riTemplate afterTime 0 s := by
    intro ht
    have hcurve : threeCurve z = afterRIII.curve z := by
      rw [← he, threeCurve_on_arc s hs, afterRIII_on_curl_arc s hs, ht]
    exact hz hcurve
  have hsmall : |s| < 3 / 2 := by
    by_contra hn
    exact htemplates (ri_collar beforeTime afterTime 0 (le_of_not_gt hn))
  exact ⟨s, ⟨by linarith [(abs_lt.mp hsmall).1], by linarith [(abs_lt.mp hsmall).2]⟩, he⟩

private theorem threeCurve_exterior_germ (z : Circle) (hz : z ∉ sourceChangeCore) :
    threeCurve =ᶠ[𝓝 z] afterRIII.curve := by
  have hev : ∀ᶠ w in 𝓝 z, w ∉ sourceChangeCore := sourceChangeCore_compact.isClosed.isOpen_compl.mem_nhds hz
  filter_upwards [hev] with w hw
  by_contra hn
  exact hw (threeCurve_change_in_sourceCore w hn)

private theorem threeCurve_arc_germ (z : Circle) (hz : z ∈ curlArc.chart.target) :
    threeCurve =ᶠ[𝓝 z] ((fun s : ℝ => globalPlaneChart (riTemplate beforeTime 0 s)) ∘ curlArc.chart.symm) := by
  have hev : ∀ᶠ w in 𝓝 z, w ∈ curlArc.chart.target := curlArc.chart.open_target.mem_nhds hz
  filter_upwards [hev] with w hw
  change threeCurve w = globalPlaneChart (riTemplate beforeTime 0 (curlArc.chart.symm w))
  rw [threeCurve, ite_eq_left hw]

private theorem afterRIII_arc_germ (z : Circle) (hz : z ∈ curlArc.chart.target) :
    afterRIII.curve =ᶠ[𝓝 z] ((fun s : ℝ => globalPlaneChart (riTemplate afterTime 0 s)) ∘ curlArc.chart.symm) := by
  have hev : ∀ᶠ w in 𝓝 z, w ∈ curlArc.chart.target := curlArc.chart.open_target.mem_nhds hz
  filter_upwards [hev] with w hw
  have hs : curlArc.chart.symm w ∈ Ioo (-10 : ℝ) 10 := by
    have hm := curlArc.chart.map_target hw
    rwa [curlArc.source_eq] at hm
  have he := afterRIII_on_curl_arc (curlArc.chart.symm w) hs
  simpa only [Function.comp_def, curlArc.chart.right_inv hw] using he

private theorem riBeforeCurve_smooth : ContDiff ℝ ∞ (riTemplate beforeTime 0) :=
  (riTemplate_smooth 0).comp (contDiff_const.prodMk contDiff_id)

private theorem riAfterCurve_smooth : ContDiff ℝ ∞ (riTemplate afterTime 0) :=
  (riTemplate_smooth 0).comp (contDiff_const.prodMk contDiff_id)

private theorem threeCurve_smooth : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ threeCurve := by
  intro z
  by_cases hz : z ∈ curlArc.chart.target
  · have hinv := curlArc.inverse_smooth.contMDiffAt (curlArc.chart.open_target.mem_nhds hz)
    have hout : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) ∞
        (fun s : ℝ => globalPlaneChart (riTemplate beforeTime 0 s)) :=
      (globalPlaneChart.contDiff.comp riBeforeCurve_smooth).contMDiff
    exact (hout.contMDiffAt.comp z hinv).congr_of_eventuallyEq (threeCurve_arc_germ z hz)
  · exact afterRIII.smooth.contMDiffAt.congr_of_eventuallyEq
      (threeCurve_exterior_germ z (fun hk => hz (sourceChangeCore_subset_arc hk)))

private theorem riBeforeCurve_hasDerivAt (s : ℝ) : HasDerivAt (riTemplate beforeTime 0)
    (![2 * s, 3 * s ^ 2 - beforeTime * (deriv cutoff s * s + cutoff s)] : Plane) s := by
  have hid : HasDerivAt (fun x : ℝ => x) 1 s := hasDerivAt_id s
  have hc := (cutoff_smooth.differentiable (by simp) s).hasDerivAt
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s
    convert hid.pow 2 using 1; norm_num
  · change HasDerivAt (fun x : ℝ => x ^ 3 - beforeTime * cutoff x * x)
      (3 * s ^ 2 - beforeTime * (deriv cutoff s * s + cutoff s)) s
    convert (hid.pow 3).sub ((hc.const_mul beforeTime).mul hid) using 1; (first | rfl | (dsimp; ring))

private theorem riBeforeCurve_regular (s : ℝ) :
    IsDiffImmersionAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) (riTemplate beforeTime 0) s := by
  have hfd : Function.Injective (fderiv ℝ (riTemplate beforeTime 0) s) := by
    rw [(riBeforeCurve_hasDerivAt s).hasFDerivAt.fderiv]
    intro a b hab
    by_cases hs : s = 0
    · subst s
      have h1 := congrArg (fun p : Plane => p 1) hab
      change a * (3 * 0 ^ 2 - beforeTime * (deriv cutoff 0 * 0 + cutoff 0)) =
        b * (3 * 0 ^ 2 - beforeTime * (deriv cutoff 0 * 0 + cutoff 0)) at h1
      rw [cutoff_one (by norm_num : |(0 : ℝ)| ≤ 1)] at h1
      norm_num [beforeTime] at h1
      exact h1
    · have h0 := congrArg (fun p : Plane => p 0) hab
      change a * (2 * s) = b * (2 * s) at h0
      exact (mul_right_cancel₀ (mul_ne_zero (by norm_num) hs)) h0
  apply IsDiffImmersionAt.of_injective_of_finiteDimensional
  rw [mfderiv_eq_fderiv]
  exact (NormedSpace.fromTangentSpace (riTemplate beforeTime 0 s)).symm.injective.comp
    (hfd.comp (NormedSpace.fromTangentSpace s).injective)

private theorem curlArc_inverse_regular (z : Circle) (hz : z ∈ curlArc.chart.target) :
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, ℝ) curlArc.chart.symm z := by
  have hinv := curlArc.inverse_smooth.contMDiffAt (curlArc.chart.open_target.mem_nhds hz)
  have hout : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) ∞
      (fun s : ℝ => globalPlaneChart (riTemplate afterTime 0 s)) :=
    (globalPlaneChart.contDiff.comp riAfterCurve_smooth).contMDiff
  have hcomp := (afterRIII.regular z).congr (afterRIII_arc_germ z hz).symm
  exact IsDiffImmersionAt.of_comp (hinv.mdifferentiableAt (by simp))
    (hout.contMDiffAt.mdifferentiableAt (by simp)) hcomp

private theorem threeCurve_regular (z : Circle) :
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) threeCurve z := by
  by_cases hz : z ∈ curlArc.chart.target
  · have hmodel := riBeforeCurve_regular (curlArc.chart.symm z)
    have hplane := (globalPlaneChart.isLocalDiffeomorph (riTemplate beforeTime 0 (curlArc.chart.symm z))).isDiffImmersionAt (by simp)
    exact ((hplane.comp hmodel).comp (curlArc_inverse_regular z hz)).congr (threeCurve_arc_germ z hz)
  · exact (afterRIII.regular z).congr
      (threeCurve_exterior_germ z (fun hk => hz (sourceChangeCore_subset_arc hk)))

private theorem riTemplate_small_euclidean_bound (u s : ℝ) (hu : |u| ≤ 1 / 4) (hs : |s| ≤ 3 / 2) :
    euclideanSquare (riTemplate u 0 s) < 25 := by
  have hcabs : |cutoff s| ≤ 1 := by simpa only [abs_of_nonneg (cutoff_nonneg s)] using cutoff_le_one s
  have hup : |u| * |cutoff s| ≤ 1 / 4 := by
    calc
      _ ≤ (1 / 4 : ℝ) * 1 := mul_le_mul hu hcabs (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have hprod : |u * cutoff s * s| ≤ 3 / 8 := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ (1 / 4 : ℝ) * (3 / 2) := mul_le_mul hup hs (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have hcube : |s ^ 3| ≤ 27 / 8 := by
    calc
      _ = |s| ^ 3 := abs_pow s 3
      _ ≤ (3 / 2 : ℝ) ^ 3 := by gcongr
      _ = _ := by norm_num
  have hy : |s ^ 3 - u * cutoff s * s| ≤ 15 / 4 := by
    calc
      _ ≤ |s ^ 3| + |u * cutoff s * s| := by
        simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (s ^ 3) 0 (u * cutoff s * s)
      _ ≤ _ := by linarith
  have hx : s ^ 2 ≤ 9 / 4 := by nlinarith [sq_abs s, abs_nonneg s]
  have hx2 : (s ^ 2) ^ 2 ≤ 81 / 16 := by nlinarith [sq_nonneg s]
  have hy2 : (s ^ 3 - u * cutoff s * s) ^ 2 ≤ 225 / 16 := by
    nlinarith [sq_abs (s ^ 3 - u * cutoff s * s), abs_nonneg (s ^ 3 - u * cutoff s * s)]
  change (s ^ 2) ^ 2 + (s ^ 3 - u * cutoff s * s) ^ 2 < 25
  linarith

private theorem threeCurve_arc_foreign_avoid (s : ℝ) (hs : s ∈ Ioo (-10 : ℝ) 10)
    (z : Circle) (hz : z ∉ curlArc.chart.target) : threeCurve (curlArc.chart s) ≠ threeCurve z := by
  rw [threeCurve_on_arc s hs, threeCurve_outside_arc z hz]
  by_cases hsmall : |s| ≤ 3 / 2
  · exact globalPlaneChart_whole_euclidean_disk_foreign_guard _
      (riTemplate_small_euclidean_bound beforeTime s (by norm_num [beforeTime]) hsmall).le z hz
  · rw [ri_collar beforeTime afterTime 0 (le_of_lt (lt_of_not_ge hsmall))]
    rw [← afterRIII_on_curl_arc s hs]
    change afterRIII.curve ((curlArcAt clockEpsilon clockEpsilon_pos clockEpsilon_le).chart s) ≠ afterRIII.curve z
    exact curlArcAt_foreign_avoid clockEpsilon clockEpsilon_pos clockEpsilon_le s hs z hz

private theorem threeCurve_double_first_outside_arc (x y : Circle) (hne : x ≠ y)
    (he : threeCurve x = threeCurve y) : x ∉ curlArc.chart.target := by
  intro hx
  let s := curlArc.chart.symm x
  have hs : s ∈ Ioo (-10 : ℝ) 10 := by
    have hm := curlArc.chart.map_target hx
    rwa [curlArc.source_eq] at hm
  have hex : curlArc.chart s = x := curlArc.chart.right_inv hx
  by_cases hy : y ∈ curlArc.chart.target
  · let t := curlArc.chart.symm y
    have ht : t ∈ Ioo (-10 : ℝ) 10 := by
      have hm := curlArc.chart.map_target hy
      rwa [curlArc.source_eq] at hm
    have hey : curlArc.chart t = y := curlArc.chart.right_inv hy
    have hmodel : riTemplate beforeTime 0 s = riTemplate beforeTime 0 t := by
      apply globalPlaneChart.injective
      change globalPlaneChart (riTemplate beforeTime 0 s) = globalPlaneChart (riTemplate beforeTime 0 t)
      rw [← threeCurve_on_arc s hs, ← threeCurve_on_arc t ht, hex, hey]
      exact he
    have hst := ri_before_injective hmodel
    exact hne (hex.symm.trans ((congrArg curlArc.chart hst).trans hey))
  · exact threeCurve_arc_foreign_avoid s hs y hy (hex ▸ he)

private theorem threeCurve_double_to_old (x y : Circle) (hne : x ≠ y)
    (he : threeCurve x = threeCurve y) :
    x ∉ curlArc.chart.target ∧ y ∉ curlArc.chart.target ∧ afterRIII.curve x = afterRIII.curve y := by
  have hx := threeCurve_double_first_outside_arc x y hne he
  have hy := threeCurve_double_first_outside_arc y x hne.symm he.symm
  exact ⟨hx, hy, (threeCurve_outside_arc x hx).symm.trans (he.trans (threeCurve_outside_arc y hy))⟩

private theorem threeCurve_double_iff (x y : Circle) (hne : x ≠ y) :
    threeCurve x = threeCurve y ↔ afterRIII.curve x = afterRIII.curve y ∧
      x ∉ curlArc.chart.target ∧ y ∉ curlArc.chart.target := by
  constructor
  · intro he
    have h := threeCurve_double_to_old x y hne he
    exact ⟨h.2.2, h.1, h.2.1⟩
  · rintro ⟨he, hx, hy⟩
    rw [threeCurve_outside_arc x hx, threeCurve_outside_arc y hy]
    exact he

private theorem threeCurve_finite_double : (orderedDouble threeCurve).Finite := by
  apply afterRIII.finite_double.subset
  intro p hp
  exact ⟨hp.1, (threeCurve_double_to_old p.1 p.2 hp.1 hp.2).2.2⟩

private theorem threeCurve_noTriple (x y z : Circle) (hxy : threeCurve x = threeCurve y)
    (hxz : threeCurve x = threeCurve z) : x = y ∨ x = z ∨ y = z := by
  by_cases hne : x = y
  · exact Or.inl hne
  by_cases hne' : x = z
  · exact Or.inr (Or.inl hne')
  exact afterRIII.noTriple x y z (threeCurve_double_to_old x y hne hxy).2.2
    (threeCurve_double_to_old x z hne' hxz).2.2

private theorem threeCurve_angularTangent_exterior (x : Circle) (hx : x ∉ curlArc.chart.target) :
    angularTangent threeCurve x = angularTangent afterRIII.curve x := by
  have hc : Continuous (fun s : ℝ => x * Circle.exp s) := by fun_prop
  have ht : Tendsto (fun s : ℝ => x * Circle.exp s) (𝓝 0) (𝓝 x) := by
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
  have he := (threeCurve_exterior_germ x (fun hk => hx (sourceChangeCore_subset_arc hk))).comp_tendsto ht
  exact he.deriv_eq

private def threeToOldDouble (c : OrderedDouble threeCurve) : OrderedDouble afterRIII.curve :=
  ⟨c.val, c.property.1, (threeCurve_double_to_old c.val.1 c.val.2 c.property.1 c.property.2).2.2⟩

private theorem threeCurve_transverse (c : OrderedDouble threeCurve) :
    LinearIndependent ℝ ![angularTangent threeCurve c.val.1, angularTangent threeCurve c.val.2] := by
  have h := threeCurve_double_to_old c.val.1 c.val.2 c.property.1 c.property.2
  rw [threeCurve_angularTangent_exterior c.val.1 h.1, threeCurve_angularTangent_exterior c.val.2 h.2.1]
  exact afterRIII.transverse (threeToOldDouble c)

private def threeOver (c : OrderedDouble threeCurve) : Bool := afterRIII.over (threeToOldDouble c)

private theorem threeOver_swap (c : OrderedDouble threeCurve) : threeOver (swapDouble c) = !threeOver c := by
  have he : threeToOldDouble (swapDouble c) = swapDouble (threeToOldDouble c) := Subtype.ext rfl
  change afterRIII.over (threeToOldDouble (swapDouble c)) = !afterRIII.over (threeToOldDouble c)
  rw [he]
  exact afterRIII.over_swap (threeToOldDouble c)

/-- 실제 RI 삭제 후 매끄럽고 정칙인 곡선. 정확한 세 교차점 분류는 후속 ABI에서 공급한다. -/
noncomputable def threeDiagram : Diagram where
  curve := threeCurve
  smooth := threeCurve_smooth
  regular := threeCurve_regular
  finite_double := threeCurve_finite_double
  noTriple := threeCurve_noTriple
  transverse := threeCurve_transverse
  «over» := threeOver
  over_swap := threeOver_swap

@[simp] theorem threeDiagram_curve : threeDiagram.curve = threeCurve := rfl

private def riArcs : Fin 1 → SourceArc := fun _ => curlArc

private theorem riArcs_covered_iff (x : Circle) : covered riArcs x ↔ x ∈ curlArc.chart.target := by
  constructor
  · rintro ⟨i, s, hs, he⟩
    rw [← he]
    exact curlArc.chart.map_source (by rw [curlArc.source_eq]; exact hs)
  · intro hx
    have hs : curlArc.chart.symm x ∈ Ioo (-10 : ℝ) 10 := by
      have hm := curlArc.chart.map_target hx
      rwa [curlArc.source_eq] at hm
    exact ⟨0, curlArc.chart.symm x, hs, curlArc.chart.right_inv hx⟩

private theorem actual_no_other_strands (x : Circle)
    (hx : threeDiagram.curve x ∈ globalPlaneChart '' modelDisk ∨ afterRIII.curve x ∈ globalPlaneChart '' modelDisk) :
    covered riArcs x := by
  apply (riArcs_covered_iff x).mpr
  by_contra hn
  have hold : afterRIII.curve x ∈ globalPlaneChart '' modelDisk := by
    rcases hx with hx | hx
    · simpa only [threeDiagram_curve, threeCurve_outside_arc x hn] using hx
    · exact hx
  obtain ⟨p, hp, he⟩ := hold
  have hbound : euclideanSquare p < 25 := hp
  exact globalPlaneChart_whole_euclidean_disk_foreign_guard p hbound.le x hn he

private theorem threeCurve_change_in_model_disk (x : Circle) (hx : threeCurve x ≠ afterRIII.curve x) :
    threeCurve x ∈ globalPlaneChart '' modelDisk ∧ afterRIII.curve x ∈ globalPlaneChart '' modelDisk := by
  obtain ⟨s, hs, he⟩ := threeCurve_change_in_sourceCore x hx
  have hsource : s ∈ Ioo (-10 : ℝ) 10 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsmall : |s| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
  rw [← he, threeCurve_on_arc s hsource, afterRIII_on_curl_arc s hsource]
  exact ⟨⟨riTemplate beforeTime 0 s,
      riTemplate_small_euclidean_bound beforeTime s (by norm_num [beforeTime]) hsmall, rfl⟩,
    ⟨riTemplate afterTime 0 s,
      riTemplate_small_euclidean_bound afterTime s (by norm_num [afterTime]) hsmall, rfl⟩⟩

private theorem curlArc_positive_half : curlArc.chart (1 / 2 : ℝ) = M1TriangleReplacement.afterSource 1 0 := by
  change (curlArcAt clockEpsilon clockEpsilon_pos clockEpsilon_le).chart (1 / 2 : ℝ) = _
  rw [curlArcAt_apply, (clockTime_anchors clockEpsilon).2]
  rfl

private theorem curlArc_negative_half : curlArc.chart (-1 / 2 : ℝ) = M1TriangleReplacement.afterSource 1 1 := by
  change (curlArcAt clockEpsilon clockEpsilon_pos clockEpsilon_le).chart (-1 / 2 : ℝ) = _
  rw [curlArcAt_apply, (clockTime_anchors clockEpsilon).1]
  rfl

private theorem local_after_over (s t : ℝ) (hs : s ∈ Ioo (-10 : ℝ) 10) (ht : t ∈ Ioo (-10 : ℝ) 10)
    (c : OrderedDouble afterRIII.curve) (hc : c.val = (curlArc.chart s, curlArc.chart t)) :
    afterRIII.over c = riOver false 0 s 0 t := by
  have hne : s ≠ t := by
    intro hst
    have hn := c.property.1
    rw [hc, hst] at hn
    exact hn rfl
  have he : afterRIII.curve (curlArc.chart s) = afterRIII.curve (curlArc.chart t) := by
    simpa only [hc] using c.property.2
  rw [afterRIII_on_curl_arc s hs, afterRIII_on_curl_arc t ht] at he
  have hmodel := globalPlaneChart.injective he
  have hB : afterRIII.over (M1TriangleReplacement.afterDouble 1) = true := by
    simpa using M1TriangleReplacement.afterOver_label (1 : Fin 4)
  rcases (ri_after_double_iff s t hne).mp hmodel with hst | hst
  · obtain ⟨rfl, rfl⟩ := hst
    have hec : c = M1TriangleReplacement.afterDouble 1 := by
      apply Subtype.ext
      have hn : (-(1 / 2) : ℝ) = -1 / 2 := by ring
      simpa only [hn, curlArc_positive_half, curlArc_negative_half, M1TriangleReplacement.afterDouble, swapDouble] using hc
    rw [hec, hB]
    norm_num [riOver]
  · obtain ⟨rfl, rfl⟩ := hst
    have hec : c = swapDouble (M1TriangleReplacement.afterDouble 1) := by
      apply Subtype.ext
      have hn : (-(1 / 2) : ℝ) = -1 / 2 := by ring
      simpa only [hn, curlArc_positive_half, curlArc_negative_half, M1TriangleReplacement.afterDouble, swapDouble] using hc
    rw [hec, afterRIII.over_swap, hB]
    norm_num [riOver]

/-- 11개 필드를 실제 native 차트와 곡선/over 증명으로 공급한 RI 생성 교체. -/
noncomputable def replacement : LocalTangleReplacement 1 (riTemplate beforeTime) (riTemplate afterTime)
    (riOver false) threeDiagram afterRIII where
  planeChart := globalPlaneChart
  arcs := riArcs
  disjoint_arcs := by intro i j hne; exact (hne (Subsingleton.elim i j)).elim
  before_eq := by
    intro i s hs
    fin_cases i
    exact threeCurve_on_arc s hs
  after_eq := by
    intro i s hs
    fin_cases i
    exact afterRIII_on_curl_arc s hs
  no_other_strands := actual_no_other_strands
  exterior_eq := by
    intro x hx
    exact (threeCurve_outside_arc x (fun h => hx ((riArcs_covered_iff x).mpr h))).symm
  change_in_disk := threeCurve_change_in_model_disk
  exterior_over := by
    intro c d he _
    change afterRIII.over (threeToOldDouble c) = afterRIII.over d
    have hcd : threeToOldDouble c = d := Subtype.ext he
    rw [hcd]
  before_over := by
    intro i j s t hs ht c hc
    fin_cases i
    fin_cases j
    change c.val = (curlArc.chart s, curlArc.chart t) at hc
    have hne : curlArc.chart s ≠ curlArc.chart t := by simpa only [hc] using c.property.1
    have he : threeCurve (curlArc.chart s) = threeCurve (curlArc.chart t) := by
      simpa only [hc, threeDiagram_curve] using c.property.2
    rw [threeCurve_on_arc s hs, threeCurve_on_arc t ht] at he
    exact (hne (congrArg curlArc.chart (ri_before_injective (globalPlaneChart.injective he)))).elim
  after_over := by
    intro i j s t hs ht c hc
    fin_cases i
    fin_cases j
    exact local_after_over s t hs ht c hc

/-- Native RI generator의 방향은 실제 세교차점곡선에서 afterRIII로 curl 생성이다. -/
theorem actual_I : Reidemeister.I threeDiagram afterRIII := ⟨false, ⟨replacement⟩⟩

theorem actual_creation : FreeEquiv threeDiagram afterRIII := (FreeStep.ri actual_I).freeEquiv

/-- 실제 요청한 삭제 방향은 생성 generator의 FreeEquiv.symm이다. -/
theorem actual_deletion : FreeEquiv afterRIII threeDiagram := actual_creation.symm

private theorem afterSource_not_curlArc (q : Fin 4) (hq : q ≠ 1) (i : Fin 2) :
    M1TriangleReplacement.afterSource q i ∉ curlArc.chart.target := by
  intro hz
  let s := curlArc.chart.symm (M1TriangleReplacement.afterSource q i)
  have hs : s ∈ Ioo (-10 : ℝ) 10 := by
    have hm := curlArc.chart.map_target hz
    rwa [curlArc.source_eq] at hm
  have hr := clockTime_closed_bounds clockEpsilon clockEpsilon_pos clockEpsilon_le s ⟨hs.1.le, hs.2.le⟩
  have he : (curlArcAt clockEpsilon clockEpsilon_pos clockEpsilon_le).chart s = M1TriangleReplacement.afterSource q i :=
    curlArc.chart.right_inv hz
  rw [curlArcAt_apply] at he
  have he' : clockPoint (clockTime clockEpsilon s) = clockPoint (M1TriangleReplacement.afterClock q i) := he
  have heR := clockPoint_injOn (show clockTime clockEpsilon s ∈ Ioo (0 : ℝ) 28 from
    ⟨by linarith [hr.1], by linarith [hr.2]⟩) (afterClock_inside q i) he'
  fin_cases q
  · fin_cases i <;> norm_num [M1TriangleReplacement.afterClock] at heR <;> linarith [hr.1, hr.2]
  · exact hq rfl
  · fin_cases i <;> norm_num [M1TriangleReplacement.afterClock] at heR <;> linarith [hr.1, hr.2]
  · fin_cases i <;> norm_num [M1TriangleReplacement.afterClock] at heR <;> linarith [hr.1, hr.2]

private theorem afterSource_B_in_curlArc (i : Fin 2) : M1TriangleReplacement.afterSource 1 i ∈ curlArc.chart.target := by
  fin_cases i
  · change M1TriangleReplacement.afterSource 1 0 ∈ curlArc.chart.target
    rw [← curlArc_positive_half]
    exact curlArc.chart.map_source (by rw [curlArc.source_eq]; norm_num)
  · change M1TriangleReplacement.afterSource 1 1 ∈ curlArc.chart.target
    rw [← curlArc_negative_half]
    exact curlArc.chart.map_source (by rw [curlArc.source_eq]; norm_num)

def retainedOldLabel : Fin 3 → Fin 4 := ![0, 2, 3]

def retainedSource (q : Fin 3) (i : Fin 2) : Circle := M1TriangleReplacement.afterSource (retainedOldLabel q) i

private theorem retainedOldLabel_not_B (q : Fin 3) : retainedOldLabel q ≠ 1 := by
  fin_cases q <;> norm_num [retainedOldLabel]

private theorem retainedOldLabel_injective : Function.Injective retainedOldLabel := by
  intro q r he
  fin_cases q <;> fin_cases r <;> simp_all [retainedOldLabel]

private theorem retainedSource_outside_arc (q : Fin 3) (i : Fin 2) : retainedSource q i ∉ curlArc.chart.target :=
  afterSource_not_curlArc (retainedOldLabel q) (retainedOldLabel_not_B q) i

theorem retainedSource_injective : Function.Injective (fun p : Fin 3 × Fin 2 => retainedSource p.1 p.2) := by
  intro a b he
  change M1TriangleReplacement.afterSource (retainedOldLabel a.1) a.2 = M1TriangleReplacement.afterSource (retainedOldLabel b.1) b.2 at he
  have hp := @M1TriangleReplacement.afterSource_injective (retainedOldLabel a.1, a.2) (retainedOldLabel b.1, b.2) he
  apply Prod.ext
  · exact retainedOldLabel_injective (congrArg (fun p : Fin 4 × Fin 2 => p.1) hp)
  · exact congrArg (fun p : Fin 4 × Fin 2 => p.2) hp

def retainedDouble (q : Fin 3) : OrderedDouble threeCurve :=
  ⟨(retainedSource q 0, retainedSource q 1), (M1TriangleReplacement.afterDouble (retainedOldLabel q)).property.1,
    (threeCurve_double_iff _ _ (M1TriangleReplacement.afterDouble (retainedOldLabel q)).property.1).mpr
      ⟨(M1TriangleReplacement.afterDouble (retainedOldLabel q)).property.2,
        retainedSource_outside_arc q 0, retainedSource_outside_arc q 1⟩⟩

theorem threeCurve_retained_double_iff (x y : Circle) (hne : x ≠ y) :
    threeCurve x = threeCurve y ↔ ∃ q : Fin 3,
      (x = retainedSource q 0 ∧ y = retainedSource q 1) ∨ (x = retainedSource q 1 ∧ y = retainedSource q 0) := by
  constructor
  · intro he
    have hx := (threeCurve_double_to_old x y hne he).1
    obtain ⟨q, hq⟩ := (M1TriangleReplacement.afterCurve_double_iff x y hne).mp
      (threeCurve_double_to_old x y hne he).2.2
    fin_cases q
    · exact ⟨0, by simpa [retainedSource, retainedOldLabel, M1TriangleReplacement.afterSource, M1TriangleReplacement.afterClock] using hq⟩
    · rcases hq with hq | hq
      · exact (hx (hq.1.symm ▸ afterSource_B_in_curlArc 0)).elim
      · exact (hx (hq.1.symm ▸ afterSource_B_in_curlArc 1)).elim
    · exact ⟨1, by simpa [retainedSource, retainedOldLabel, M1TriangleReplacement.afterSource, M1TriangleReplacement.afterClock] using hq⟩
    · exact ⟨2, by simpa [retainedSource, retainedOldLabel, M1TriangleReplacement.afterSource, M1TriangleReplacement.afterClock] using hq⟩
  · rintro ⟨q, hq | hq⟩
    · rw [hq.1, hq.2]
      exact (retainedDouble q).property.2
    · rw [hq.1, hq.2]
      exact (retainedDouble q).property.2.symm

def retainedDoubleMap (p : Fin 3 × Bool) : OrderedDouble threeCurve :=
  if p.2 then swapDouble (retainedDouble p.1) else retainedDouble p.1

private theorem retainedDoubleMap_first (p : Fin 3 × Bool) :
    (retainedDoubleMap p).val.1 = retainedSource p.1 (if p.2 then 1 else 0) := by
  rcases p with ⟨q, b⟩
  cases b <;> rfl

private theorem retainedDoubleMap_bijective : Function.Bijective retainedDoubleMap := by
  constructor
  · intro a b he
    have hf := congrArg (fun c : OrderedDouble threeCurve => c.val.1) he
    rw [retainedDoubleMap_first, retainedDoubleMap_first] at hf
    have hp := @retainedSource_injective (a.1, if a.2 then 1 else 0) (b.1, if b.2 then 1 else 0) hf
    apply Prod.ext
    · exact congrArg (fun p : Fin 3 × Fin 2 => p.1) hp
    · have hb := congrArg (fun p : Fin 3 × Fin 2 => p.2) hp
      cases ha : a.2 <;> cases hb' : b.2 <;> simp_all
  · intro c
    obtain ⟨q, hq | hq⟩ := (threeCurve_retained_double_iff c.val.1 c.val.2 c.property.1).mp c.property.2
    · exact ⟨(q, false), Subtype.ext (Prod.ext hq.1.symm hq.2.symm)⟩
    · exact ⟨(q, true), Subtype.ext (Prod.ext hq.1.symm hq.2.symm)⟩

noncomputable def threeDoubleEquiv : (Fin 3 × Bool) ≃ OrderedDouble threeCurve :=
  Equiv.ofBijective retainedDoubleMap retainedDoubleMap_bijective

theorem three_orderedDouble_card : Nat.card (OrderedDouble threeDiagram.curve) = 6 := by
  change Nat.card (OrderedDouble threeCurve) = 6
  rw [← Nat.card_congr threeDoubleEquiv]
  norm_num

theorem retainedOver_label (q : Fin 3) : threeDiagram.over (retainedDouble q) = ![false, true, false] q := by
  have he : threeToOldDouble (retainedDouble q) = M1TriangleReplacement.afterDouble (retainedOldLabel q) := Subtype.ext rfl
  change afterRIII.over (threeToOldDouble (retainedDouble q)) = _
  rw [he, M1TriangleReplacement.afterOver_label]
  fin_cases q <;> rfl

theorem retainedSource_exterior_germ (q : Fin 3) (i : Fin 2) :
    threeCurve =ᶠ[𝓝 (retainedSource q i)] afterRIII.curve :=
  threeCurve_exterior_germ _ (fun hk => retainedSource_outside_arc q i (sourceChangeCore_subset_arc hk))

def occurrenceClock : Fin 6 → ℝ := ![3 / 8, 399 / 640, 4081 / 640, 53 / 8, 11119 / 640, 139 / 8]

def liftedEndpointClock : Fin 7 → ℝ := ![3 / 8, 399 / 640, 4081 / 640, 53 / 8, 11119 / 640, 139 / 8, 227 / 8]

def occurrenceSource (j : Fin 6) : Circle := clockPoint (occurrenceClock j)

def vertexLabel : Fin 6 → Fin 3 := ![0, 1, 2, 0, 1, 2]

def vertexPoint (q : Fin 3) : Plane := threeCurve (retainedSource q 0)

private def edgeStartIndex (i : Fin 6) : Fin 7 := ⟨i.val, by omega⟩
private def edgeStopIndex (i : Fin 6) : Fin 7 := ⟨i.val + 1, by omega⟩

def edgeClock (i : Fin 6) (t : ℝ) : ℝ :=
  (1 - t) * liftedEndpointClock (edgeStartIndex i) + t * liftedEndpointClock (edgeStopIndex i)

def closedEdge (i : Fin 6) (t : ℝ) : Plane := threeCurve (clockPoint (edgeClock i t))

def endpointOccurrence (i : Fin 6) (e : Fin 2) : Fin 6 := ⟨(i.val + e.val) % 6, by omega⟩

private def retainedOccurrence (q : Fin 3) (i : Fin 2) : Fin 6 := ⟨q.val + 3 * i.val, by omega⟩

private theorem retainedSource_occurrence (q : Fin 3) (i : Fin 2) :
    retainedSource q i = occurrenceSource (retainedOccurrence q i) := by
  fin_cases q <;> fin_cases i <;>
    norm_num [retainedSource, retainedOldLabel, M1TriangleReplacement.afterSource,
      M1TriangleReplacement.afterClock, occurrenceSource, occurrenceClock, retainedOccurrence]

private theorem retainedOccurrence_vertexLabel (q : Fin 3) (i : Fin 2) : vertexLabel (retainedOccurrence q i) = q := by
  fin_cases q <;> fin_cases i <;> rfl

theorem occurrenceClock_strictMono : StrictMono occurrenceClock := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> (norm_num at hij; all_goals norm_num [occurrenceClock])

private theorem liftedEndpointClock_strictMono : StrictMono liftedEndpointClock := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> (norm_num at hij; all_goals norm_num [liftedEndpointClock])

private theorem occurrenceClock_inside (j : Fin 6) : occurrenceClock j ∈ Ioo (0 : ℝ) 28 := by
  fin_cases j <;> norm_num [occurrenceClock]

theorem occurrenceSource_injective : Function.Injective occurrenceSource := by
  intro i j he
  exact occurrenceClock_strictMono.injective (clockPoint_injOn (occurrenceClock_inside i) (occurrenceClock_inside j) he)

private theorem occurrenceCurve_eq_vertex (j : Fin 6) : threeCurve (occurrenceSource j) = vertexPoint (vertexLabel j) := by
  fin_cases j
  · rfl
  · rfl
  · rfl
  · exact (retainedDouble 0).property.2.symm
  · exact (retainedDouble 1).property.2.symm
  · exact (retainedDouble 2).property.2.symm

theorem vertexPoint_injective : Function.Injective vertexPoint := by
  intro q r he
  rcases threeCurve_noTriple (retainedSource q 0) (retainedSource r 0) (retainedSource q 1) he
      (retainedDouble q).property.2 with h | h | h
  · exact congrArg Prod.fst (@retainedSource_injective (q, 0) (r, 0) h)
  · have hc : (0 : Fin 2) = 1 := congrArg Prod.snd (@retainedSource_injective (q, 0) (q, 1) h)
    norm_num at hc
  · have hc : (0 : Fin 2) = 1 := congrArg Prod.snd (@retainedSource_injective (r, 0) (q, 1) h)
    norm_num at hc

private theorem edgeClock_zero (i : Fin 6) : edgeClock i 0 = liftedEndpointClock (edgeStartIndex i) := by
  simp [edgeClock]

private theorem edgeClock_one (i : Fin 6) : edgeClock i 1 = liftedEndpointClock (edgeStopIndex i) := by
  simp [edgeClock]

private theorem edgeClock_delta_pos (i : Fin 6) :
    0 < liftedEndpointClock (edgeStopIndex i) - liftedEndpointClock (edgeStartIndex i) := by
  apply sub_pos.mpr
  apply liftedEndpointClock_strictMono
  change i.val < i.val + 1
  omega

private theorem edgeClock_strictMono (i : Fin 6) : StrictMono (edgeClock i) := by
  intro t u htu
  have hpos := edgeClock_delta_pos i
  have hmul := mul_pos (sub_pos.mpr htu) hpos
  dsimp only [edgeClock]
  nlinarith

private theorem edgeClock_smooth (i : Fin 6) : ContDiff ℝ ∞ (edgeClock i) := by
  change ContDiff ℝ ∞ (fun t : ℝ =>
    (1 - t) * liftedEndpointClock (edgeStartIndex i) + t * liftedEndpointClock (edgeStopIndex i))
  fun_prop

private theorem clockPoint_native_smooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ clockPoint :=
  PeriodicCircleCurve.scaled_exp_contMDiff 28

theorem closedEdge_smooth (i : Fin 6) : ContDiff ℝ ∞ (closedEdge i) :=
  ((threeCurve_smooth.comp clockPoint_native_smooth).comp (edgeClock_smooth i).contMDiff).contDiff

private def edgeAngularSpeed (i : Fin 6) : ℝ := (2 * Real.pi / 28) *
  (liftedEndpointClock (edgeStopIndex i) - liftedEndpointClock (edgeStartIndex i))

private theorem edgeAngularSpeed_pos (i : Fin 6) : 0 < edgeAngularSpeed i :=
  mul_pos (by positivity) (edgeClock_delta_pos i)

private theorem closedEdge_hasDerivAt (i : Fin 6) (t : ℝ) :
    HasDerivAt (closedEdge i) (edgeAngularSpeed i • angularTangent threeCurve (clockPoint (edgeClock i t))) t := by
  let x := clockPoint (edgeClock i t)
  let k := edgeAngularSpeed i
  have hsmooth : ContDiff ℝ ∞ (fun r : ℝ => threeCurve (x * Circle.exp r)) :=
    (threeCurve_smooth.comp (DiagramReparametrization.angularCurve_contMDiff x)).contDiff
  have hout : HasDerivAt (fun r : ℝ => threeCurve (x * Circle.exp r)) (angularTangent threeCurve x) 0 :=
    (hsmooth.differentiable (by simp) 0).hasDerivAt
  have hinner : HasDerivAt (fun u : ℝ => k * (u - t)) k t := by
    convert ((hasDerivAt_id t).sub_const t).const_mul k using 1 <;> simp
  have hout' : HasDerivAt (fun r : ℝ => threeCurve (x * Circle.exp r)) (angularTangent threeCurve x) (k * (t - t)) := by
    simpa using hout
  have hchain := hout'.scomp t hinner
  have heq : closedEdge i = (fun r : ℝ => threeCurve (x * Circle.exp r)) ∘ (fun u : ℝ => k * (u - t)) := by
    funext u
    change threeCurve (Circle.exp (2 * Real.pi / 28 * edgeClock i u)) =
      threeCurve (Circle.exp (2 * Real.pi / 28 * edgeClock i t) * Circle.exp (k * (u - t)))
    rw [← Circle.exp_add]
    congr 2
    dsimp only [k, edgeAngularSpeed, edgeClock]
    ring
  rw [← heq] at hchain
  exact hchain

theorem closedEdge_regular (i : Fin 6) (t : ℝ) : deriv (closedEdge i) t ≠ 0 := by
  rw [(closedEdge_hasDerivAt i t).deriv]
  exact smul_ne_zero (edgeAngularSpeed_pos i).ne'
    (ProjectionDiagram.angularTangent_ne_zero_of_regular threeCurve_smooth threeCurve_regular _)

private theorem closedEdge_endpoint_source (i : Fin 6) (e : Fin 2) :
    clockPoint (edgeClock i (e.val : ℝ)) = occurrenceSource (endpointOccurrence i e) := by
  fin_cases i <;> fin_cases e <;>
    norm_num [edgeClock, edgeStartIndex, edgeStopIndex, liftedEndpointClock,
      occurrenceSource, occurrenceClock, endpointOccurrence]
  have hp := clockPoint_periodic (3 / 8 : ℝ)
  simpa only [show (3 / 8 : ℝ) + 28 = 227 / 8 by norm_num] using hp

theorem closedEdge_endpoint (i : Fin 6) (e : Fin 2) :
    closedEdge i (e.val : ℝ) = vertexPoint (vertexLabel (endpointOccurrence i e)) := by
  change threeCurve (clockPoint (edgeClock i (e.val : ℝ))) = _
  rw [closedEdge_endpoint_source, occurrenceCurve_eq_vertex]

private theorem threeCurve_vertex_preimage_iff (z : Circle) (q : Fin 3) :
    threeCurve z = vertexPoint q ↔ z = retainedSource q 0 ∨ z = retainedSource q 1 := by
  constructor
  · intro he
    by_cases hz : z = retainedSource q 0
    · exact Or.inl hz
    obtain ⟨r, hr | hr⟩ := (threeCurve_retained_double_iff z (retainedSource q 0) hz).mp he
    · have hb : (0 : Fin 2) = 1 := congrArg (fun p : Fin 3 × Fin 2 => p.2)
        (@retainedSource_injective (q, 0) (r, 1) hr.2)
      norm_num at hb
    · have hl : q = r := congrArg (fun p : Fin 3 × Fin 2 => p.1)
        (@retainedSource_injective (q, 0) (r, 0) hr.2)
      exact Or.inr (hr.1.trans (congrArg (fun q : Fin 3 => retainedSource q 1) hl.symm))
  · rintro (rfl | rfl)
    · rfl
    · exact (retainedDouble q).property.2.symm

private theorem edgeClock_mem_interval (i : Fin 6) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    edgeClock i t ∈ Icc (liftedEndpointClock (edgeStartIndex i)) (liftedEndpointClock (edgeStopIndex i)) := by
  constructor
  · rw [← edgeClock_zero]
    exact (edgeClock_strictMono i).monotone ht.1
  · rw [← edgeClock_one]
    exact (edgeClock_strictMono i).monotone ht.2

private theorem edgeClock_mem_interior (i : Fin 6) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    edgeClock i t ∈ Ioo (liftedEndpointClock (edgeStartIndex i)) (liftedEndpointClock (edgeStopIndex i)) := by
  constructor
  · rw [← edgeClock_zero]
    exact edgeClock_strictMono i ht.1
  · rw [← edgeClock_one]
    exact edgeClock_strictMono i ht.2

private theorem edgeStart_global_lower (i : Fin 6) : (3 / 8 : ℝ) ≤ liftedEndpointClock (edgeStartIndex i) := by
  have h := liftedEndpointClock_strictMono.monotone (show (0 : Fin 7) ≤ edgeStartIndex i from by
    change 0 ≤ i.val
    omega)
  exact h

private theorem edgeStop_global_upper (i : Fin 6) : liftedEndpointClock (edgeStopIndex i) ≤ (227 / 8 : ℝ) := by
  have h := liftedEndpointClock_strictMono.monotone (show edgeStopIndex i ≤ (6 : Fin 7) from by
    change i.val + 1 ≤ 6
    omega)
  exact h

private theorem edgeClock_mem_global_closed (i : Fin 6) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    edgeClock i t ∈ Icc (3 / 8 : ℝ) (227 / 8) :=
  ⟨le_trans (edgeStart_global_lower i) (edgeClock_mem_interval i t ht).1,
    le_trans (edgeClock_mem_interval i t ht).2 (edgeStop_global_upper i)⟩

private theorem edgeClock_mem_global_interior (i : Fin 6) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    edgeClock i t ∈ Ioo (3 / 8 : ℝ) (227 / 8) :=
  ⟨lt_of_le_of_lt (edgeStart_global_lower i) (edgeClock_mem_interior i t ht).1,
    lt_of_lt_of_le (edgeClock_mem_interior i t ht).2 (edgeStop_global_upper i)⟩

private def occurrenceLiftIndex (j : Fin 6) : Fin 7 := ⟨j.val, by omega⟩

private theorem occurrenceLift_value (j : Fin 6) : liftedEndpointClock (occurrenceLiftIndex j) = occurrenceClock j := by
  fin_cases j <;> rfl

private theorem occurrenceClock_mem_lifted_window (j : Fin 6) : occurrenceClock j ∈ Ico (3 / 8 : ℝ) (227 / 8) := by
  fin_cases j <;> norm_num [occurrenceClock]

private theorem edge_interior_source_avoids_occurrence (i : Fin 6) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (j : Fin 6) :
    clockPoint (edgeClock i t) ≠ occurrenceSource j := by
  intro he
  have hr := edgeClock_mem_global_interior i t ht
  have hs : edgeClock i t ∈ Ico (3 / 8 : ℝ) (3 / 8 + 28) := by constructor <;> linarith [hr.1, hr.2]
  have hj : occurrenceClock j ∈ Ico (3 / 8 : ℝ) (3 / 8 + 28) := by
    have h := occurrenceClock_mem_lifted_window j
    constructor <;> linarith [h.1, h.2]
  have heR := clockPoint_injOn_Ico (3 / 8 : ℝ) hs hj he
  have hin := edgeClock_mem_interior i t ht
  by_cases hji : j.val ≤ i.val
  · have hle := liftedEndpointClock_strictMono.monotone (show occurrenceLiftIndex j ≤ edgeStartIndex i from hji)
    rw [occurrenceLift_value] at hle
    linarith [hin.1]
  · have hle := liftedEndpointClock_strictMono.monotone (show edgeStopIndex i ≤ occurrenceLiftIndex j from by
      change i.val + 1 ≤ j.val
      omega)
    rw [occurrenceLift_value] at hle
    linarith [hin.2]

theorem closedEdge_core_no_vertices (i : Fin 6) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    closedEdge i t ∉ range vertexPoint := by
  rintro ⟨q, he⟩
  have hcurve : threeCurve (clockPoint (edgeClock i t)) = vertexPoint q := he.symm
  rcases (threeCurve_vertex_preimage_iff _ q).mp hcurve with hs | hs
  · exact edge_interior_source_avoids_occurrence i t ht (retainedOccurrence q 0) (hs.trans (retainedSource_occurrence q 0))
  · exact edge_interior_source_avoids_occurrence i t ht (retainedOccurrence q 1) (hs.trans (retainedSource_occurrence q 1))

private theorem edge_interior_source_avoids_edge (i j : Fin 6) (hij : i ≠ j)
    (t u : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    clockPoint (edgeClock i t) ≠ clockPoint (edgeClock j u) := by
  intro he
  obtain ⟨k, hk⟩ := (clockPoint_eq_period (edgeClock i t) (edgeClock j u)).mp he
  have hr := edgeClock_mem_global_interior i t ht
  have hs := edgeClock_mem_global_closed j u hu
  have hkl : (-1 : ℝ) < (k : ℝ) := by linarith [hr.1, hs.2]
  have hkr : (k : ℝ) < 1 := by linarith [hr.2, hs.1]
  have hkl' : (-1 : ℤ) < k := by exact_mod_cast hkl
  have hkr' : k < (1 : ℤ) := by exact_mod_cast hkr
  have hk0 : k = 0 := by omega
  have heR : edgeClock i t = edgeClock j u := by simpa only [hk0, Int.cast_zero, mul_zero, add_zero] using hk
  have hi := edgeClock_mem_interior i t ht
  have hj := edgeClock_mem_interval j u hu
  rcases lt_or_gt_of_ne hij with h | h
  · have hle := liftedEndpointClock_strictMono.monotone (show edgeStopIndex i ≤ edgeStartIndex j from by
      change i.val + 1 ≤ j.val
      exact h)
    linarith [hi.2, hj.1]
  · have hle := liftedEndpointClock_strictMono.monotone (show edgeStopIndex j ≤ edgeStartIndex i from by
      change j.val + 1 ≤ i.val
      exact h)
    linarith [hi.1, hj.2]

private theorem closedEdge_internal_no_meet (i j : Fin 6) (hij : i ≠ j)
    (t u : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) : closedEdge i t ≠ closedEdge j u := by
  intro he
  have hn := edge_interior_source_avoids_edge i j hij t u ht hu
  obtain ⟨q, hq | hq⟩ := (threeCurve_retained_double_iff _ _ hn).mp he
  · exact edge_interior_source_avoids_occurrence i t ht (retainedOccurrence q 0) (hq.1.trans (retainedSource_occurrence q 0))
  · exact edge_interior_source_avoids_occurrence i t ht (retainedOccurrence q 1) (hq.1.trans (retainedSource_occurrence q 1))

private theorem closedClock_endpoint_of_vertex (i : Fin 6) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (hv : closedEdge i t ∈ range vertexPoint) : t = 0 ∨ t = 1 := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · exact Or.inl h.symm
  rcases lt_or_eq_of_le ht.2 with h' | h'
  · exact (closedEdge_core_no_vertices i t ⟨h, h'⟩ hv).elim
  · exact Or.inr h'

private theorem threeCurve_double_first_vertex (x y : Circle) (hne : x ≠ y) (he : threeCurve x = threeCurve y) :
    threeCurve x ∈ range vertexPoint := by
  obtain ⟨q, hq | hq⟩ := (threeCurve_retained_double_iff x y hne).mp he
  · exact ⟨q, by rw [hq.1]; rfl⟩
  · exact ⟨q, by rw [hq.1]; exact (retainedDouble q).property.2⟩

private theorem edgeClock_span_lt_period (i : Fin 6) :
    liftedEndpointClock (edgeStopIndex i) < liftedEndpointClock (edgeStartIndex i) + 28 := by
  fin_cases i <;> norm_num [edgeStartIndex, edgeStopIndex, liftedEndpointClock]

private theorem endpoint_vertices_ne (i : Fin 6) : vertexLabel (endpointOccurrence i 0) ≠ vertexLabel (endpointOccurrence i 1) := by
  fin_cases i <;> norm_num [vertexLabel, endpointOccurrence]

private theorem closedEdge_zero_vertex (i : Fin 6) :
    closedEdge i 0 = vertexPoint (vertexLabel (endpointOccurrence i 0)) := by
  simpa using closedEdge_endpoint i (0 : Fin 2)

private theorem closedEdge_one_vertex (i : Fin 6) :
    closedEdge i 1 = vertexPoint (vertexLabel (endpointOccurrence i 1)) := by
  simpa using closedEdge_endpoint i (1 : Fin 2)

theorem closedEdge_injective (i : Fin 6) : Set.InjOn (closedEdge i) (Icc (0 : ℝ) 1) := by
  intro t ht u hu he
  by_cases hs : clockPoint (edgeClock i t) = clockPoint (edgeClock i u)
  · have hit := edgeClock_mem_interval i t ht
    have hiu := edgeClock_mem_interval i u hu
    have hspan := edgeClock_span_lt_period i
    have hrt : edgeClock i t ∈ Ico (liftedEndpointClock (edgeStartIndex i)) (liftedEndpointClock (edgeStartIndex i) + 28) :=
      ⟨hit.1, lt_of_le_of_lt hit.2 hspan⟩
    have hru : edgeClock i u ∈ Ico (liftedEndpointClock (edgeStartIndex i)) (liftedEndpointClock (edgeStartIndex i) + 28) :=
      ⟨hiu.1, lt_of_le_of_lt hiu.2 hspan⟩
    exact (edgeClock_strictMono i).injective (clockPoint_injOn_Ico _ hrt hru hs)
  · have htEnd := closedClock_endpoint_of_vertex i t ht (threeCurve_double_first_vertex _ _ hs he)
    have huEnd := closedClock_endpoint_of_vertex i u hu (threeCurve_double_first_vertex _ _ (fun h => hs h.symm) he.symm)
    have hi0 : closedEdge i 0 = vertexPoint (vertexLabel (endpointOccurrence i 0)) := closedEdge_zero_vertex i
    have hi1 : closedEdge i 1 = vertexPoint (vertexLabel (endpointOccurrence i 1)) := closedEdge_one_vertex i
    rcases htEnd with rfl | rfl <;> rcases huEnd with rfl | rfl
    · rfl
    · exact (endpoint_vertices_ne i (vertexPoint_injective (hi0.symm.trans (he.trans hi1)))).elim
    · exact (endpoint_vertices_ne i (vertexPoint_injective (hi0.symm.trans (he.symm.trans hi1)))).elim
    · rfl

theorem closedEdge_meet_iff (i j : Fin 6) (hij : i ≠ j) (t u : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    closedEdge i t = closedEdge j u ↔ ∃ e f : Fin 2,
      t = (e.val : ℝ) ∧ u = (f.val : ℝ) ∧ vertexLabel (endpointOccurrence i e) = vertexLabel (endpointOccurrence j f) := by
  constructor
  · intro he
    have htEnd : t = 0 ∨ t = 1 := by
      rcases eq_or_lt_of_le ht.1 with h | h
      · exact Or.inl h.symm
      rcases lt_or_eq_of_le ht.2 with h' | h'
      · exact (closedEdge_internal_no_meet i j hij t u ⟨h, h'⟩ hu he).elim
      · exact Or.inr h'
    have huEnd : u = 0 ∨ u = 1 := by
      rcases eq_or_lt_of_le hu.1 with h | h
      · exact Or.inl h.symm
      rcases lt_or_eq_of_le hu.2 with h' | h'
      · exact (closedEdge_internal_no_meet j i hij.symm u t ⟨h, h'⟩ ht he.symm).elim
      · exact Or.inr h'
    rcases htEnd with rfl | rfl <;> rcases huEnd with rfl | rfl
    · refine ⟨0, 0, by norm_num, by norm_num, vertexPoint_injective ?_⟩
      exact (closedEdge_zero_vertex i).symm.trans (he.trans (closedEdge_zero_vertex j))
    · refine ⟨0, 1, by norm_num, by norm_num, vertexPoint_injective ?_⟩
      exact (closedEdge_zero_vertex i).symm.trans (he.trans (closedEdge_one_vertex j))
    · refine ⟨1, 0, by norm_num, by norm_num, vertexPoint_injective ?_⟩
      exact (closedEdge_one_vertex i).symm.trans (he.trans (closedEdge_zero_vertex j))
    · refine ⟨1, 1, by norm_num, by norm_num, vertexPoint_injective ?_⟩
      exact (closedEdge_one_vertex i).symm.trans (he.trans (closedEdge_one_vertex j))
  · rintro ⟨e, f, rfl, rfl, hl⟩
    rw [closedEdge_endpoint, closedEdge_endpoint, hl]


/-- 실제 여섯 occurrence에서의 원 방향 tangent. -/
def occurrenceTangent (j : Fin 6) : Plane := angularTangent threeCurve (occurrenceSource j)

private theorem angularTangent_eq_of_germ {f g : Circle → Plane} {x : Circle}
    (h : f =ᶠ[𝓝 x] g) : angularTangent f x = angularTangent g x := by
  have hc : Tendsto (fun r : ℝ => x * Circle.exp r) (𝓝 0) (𝓝 x) := by
    have hh : ContinuousAt (DiagramReparametrization.angularCurve x) 0 := (DiagramReparametrization.angularCurve_contMDiff x).continuous.continuousAt
    change Tendsto (DiagramReparametrization.angularCurve x) (𝓝 0) (𝓝 x)
    simpa using hh.tendsto
  exact (h.comp_tendsto hc).deriv_eq

private theorem retained_A_outside_triangle (i : Fin 2) (j : Fin 3) :
    retainedSource 0 i ∉ (M1TriangleReplacement.localArc j).chart.target := by
  intro hz
  let a := M1TriangleReplacement.localArc j
  let s := a.chart.symm (retainedSource 0 i)
  have hs : s ∈ Ioo (-10 : ℝ) 10 := by
    rw [← a.source_eq]
    exact a.chart.map_target hz
  have hbounds := M1TriangleReplacement.sourceTime_closed_bounds j s ⟨hs.1.le, hs.2.le⟩
  have hin : M1TriangleReplacement.sourceTime j s ∈ Ioo (0 : ℝ) 28 := by
    fin_cases j <;> norm_num at hbounds ⊢ <;> constructor <;> linarith
  have he : clockPoint (M1TriangleReplacement.sourceTime j s) =
      clockPoint (M1TriangleReplacement.afterClock 0 i) := by
    change M1TriangleReplacement.clockPoint (M1TriangleReplacement.sourceTime j s) = M1TriangleReplacement.clockPoint (M1TriangleReplacement.afterClock 0 i)
    rw [← M1TriangleReplacement.sourceTime_chart j s ⟨hs.1.le, hs.2.le⟩]
    change a.chart s = M1TriangleReplacement.afterSource 0 i
    exact a.chart.right_inv hz
  have hr := clockPoint_injOn hin (afterClock_inside 0 i) he
  rw [hr] at hbounds
  fin_cases i <;> fin_cases j <;> norm_num [M1TriangleReplacement.afterClock] at hbounds

private theorem retained_A_before_germ (i : Fin 2) :
    threeCurve =ᶠ[𝓝 (retainedSource 0 i)] M1TriangleReplacement.beforeDiagram.curve := by
  apply (retainedSource_exterior_germ 0 i).trans
  exact M1TriangleReplacement.afterCurve_boundary_germ _
    (fun j hz => retained_A_outside_triangle i j ((M1TriangleReplacement.localArc j).compactCore_subset_target hz))

private theorem retained_A_crossing_source (i : Fin 2) :
    retainedSource 0 i = TwoBoxProjection.crossingSource (n := 1) (k := 1) (.inl (0 : Fin 2)) i := by
  fin_cases i <;> norm_num [retainedSource, retainedOldLabel, M1TriangleReplacement.afterSource,
    M1TriangleReplacement.afterClock, TwoBoxProjection.crossingSource,
    TwoBoxProjection.crossingClock, TwoBoxProjection.cellSource, clockPoint,
    M1TriangleReplacement.clockPoint]

private theorem retained_A_det_negative :
    det2 (angularTangent threeCurve (retainedSource 0 0))
      (angularTangent threeCurve (retainedSource 0 1)) < 0 := by
  rw [angularTangent_eq_of_germ (retained_A_before_germ 0),
    angularTangent_eq_of_germ (retained_A_before_germ 1),
    retained_A_crossing_source 0, retained_A_crossing_source 1]
  change TwoBoxProjection.det2
    (angularTangent (TwoBoxProjection.projectedPlane (IntegerTwistTangle.decreasingWord 1) (IntegerTwistTangle.decreasingWord 1))
      (TwoBoxProjection.crossingSource (n := 1) (k := 1) (.inl (0 : Fin 2)) 0))
    (angularTangent (TwoBoxProjection.projectedPlane (IntegerTwistTangle.decreasingWord 1) (IntegerTwistTangle.decreasingWord 1))
      (TwoBoxProjection.crossingSource (n := 1) (k := 1) (.inl (0 : Fin 2)) 1)) < 0
  rw [TwoBoxProjection.crossingSource_det2]
  have hs : TwoBoxProjection.crossingSpeed (IntegerTwistTangle.decreasingWord 1) (IntegerTwistTangle.decreasingWord 1)
      (.inl (0 : Fin 2) : TwoBoxProjection.CrossingIndex 1 1) = 8 * Real.pi := by
    norm_num [TwoBoxProjection.crossingSpeed, TwoBoxProjection.cellPlaneSpeed,
      TwoBoxProjection.prefixFactor, TwoBoxProjection.prefixCount]
    all_goals ring
  rw [hs]
  have hk : 0 < TwoBoxProjection.clockScale ^ 2 := sq_pos_of_pos TwoBoxProjection.clockScale_pos
  have hp := mul_pos hk (mul_pos (by norm_num : (0 : ℝ) < 8) Real.pi_pos)
  nlinarith

theorem occurrence_det_A : det2 (occurrenceTangent 0) (occurrenceTangent 3) < 0 := by
  simpa [occurrenceTangent, retainedSource_occurrence, retainedOccurrence] using retained_A_det_negative

private theorem triangleSourceTime_mem_period (i : Fin 3) (s : ℝ) (hs : s ∈ Icc (-10 : ℝ) 10) :
    M1TriangleReplacement.sourceTime i s ∈ periodChart.source := by
  have hb := M1TriangleReplacement.sourceTime_closed_bounds i s hs
  change M1TriangleReplacement.sourceTime i s ∈ Ioo (14 - 28 / 2 : ℝ) (14 + 28 / 2)
  fin_cases i <;> norm_num at hb ⊢ <;> constructor <;> linarith

private theorem triangleSourceTime_smoothAt (i : Fin 3) (s : ℝ) (hs : s ∈ Ioo (-10 : ℝ) 10) :
    ContDiffAt ℝ ∞ (M1TriangleReplacement.sourceTime i) s := by
  let a := M1TriangleReplacement.localArc i
  have has : s ∈ a.chart.source := by rw [a.source_eq]; exact hs
  have hclock : a.chart s ∈ periodChart.target := by
    change (M1TriangleReplacement.localArc i).chart s ∈ periodChart.target
    rw [M1TriangleReplacement.sourceTime_chart i s ⟨hs.1.le, hs.2.le⟩]
    exact periodChart.map_source (triangleSourceTime_mem_period i s ⟨hs.1.le, hs.2.le⟩)
  have h := (periodChart_inverse_smooth.contMDiffAt (periodChart.open_target.mem_nhds hclock)).comp s
    (a.smooth.contMDiffAt (a.chart.open_source.mem_nhds has))
  change ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (M1TriangleReplacement.sourceTime i) s at h
  exact h.contDiffAt

private def triangleTimeInverse (i : Fin 3) (r : ℝ) : ℝ :=
  (M1TriangleReplacement.localArc i).chart.symm (periodChart r)

private theorem triangleTimeInverse_smoothAt (i : Fin 3) (s : ℝ) (hs : s ∈ Ioo (-10 : ℝ) 10) :
    ContDiffAt ℝ ∞ (triangleTimeInverse i) (M1TriangleReplacement.sourceTime i s) := by
  let a := M1TriangleReplacement.localArc i
  have has : s ∈ a.chart.source := by rw [a.source_eq]; exact hs
  have hclock : periodChart (M1TriangleReplacement.sourceTime i s) ∈ a.chart.target := by
    change M1TriangleReplacement.clockPoint (M1TriangleReplacement.sourceTime i s) ∈ a.chart.target
    rw [← M1TriangleReplacement.sourceTime_chart i s ⟨hs.1.le, hs.2.le⟩]
    exact a.chart.map_source has
  have h := (a.inverse_smooth.contMDiffAt (a.chart.open_target.mem_nhds hclock)).comp _
    (periodChart_smooth.contMDiffAt (periodChart.open_source.mem_nhds
      (triangleSourceTime_mem_period i s ⟨hs.1.le, hs.2.le⟩)))
  exact h.contDiffAt

private theorem triangleTimeInverse_left_germ (i : Fin 3) (s : ℝ) (hs : s ∈ Ioo (-10 : ℝ) 10) :
    (fun u : ℝ => triangleTimeInverse i (M1TriangleReplacement.sourceTime i u)) =ᶠ[𝓝 s] id := by
  filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
  change (M1TriangleReplacement.localArc i).chart.symm (M1TriangleReplacement.clockPoint (M1TriangleReplacement.sourceTime i u)) = u
  rw [← M1TriangleReplacement.sourceTime_chart i u ⟨hu.1.le, hu.2.le⟩]
  apply (M1TriangleReplacement.localArc i).chart.left_inv
  rw [(M1TriangleReplacement.localArc i).source_eq]
  exact hu

private theorem triangleSourceTime_deriv_pos (i : Fin 3) (s : ℝ) (hs : s ∈ Ioo (-10 : ℝ) 10) :
    0 < deriv (M1TriangleReplacement.sourceTime i) s := by
  have hf := (triangleSourceTime_smoothAt i s hs).differentiableAt (by simp)
  have hg := (triangleTimeInverse_smoothAt i s hs).differentiableAt (by simp)
  have hchain := hg.hasDerivAt.comp s hf.hasDerivAt
  have hid := hchain.congr_of_eventuallyEq (triangleTimeInverse_left_germ i s hs).symm
  have hprod : deriv (triangleTimeInverse i) (M1TriangleReplacement.sourceTime i s) *
      deriv (M1TriangleReplacement.sourceTime i) s = 1 := by
    simpa using hid.deriv.symm
  have hn : deriv (M1TriangleReplacement.sourceTime i) s ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hprod
    exact zero_ne_one hprod
  have hm := (M1TriangleReplacement.sourceTime_strictMonoOn i).monotoneOn.derivWithin_nonneg (x := s)
  have hnhds : Icc (-10 : ℝ) 10 ∈ 𝓝 s := mem_of_superset (isOpen_Ioo.mem_nhds hs) Ioo_subset_Icc_self
  rw [derivWithin_of_mem_nhds hnhds] at hm
  exact lt_of_le_of_ne hm (Ne.symm hn)

private theorem nativeCurve_clock_hasDerivAt (f : Circle → Plane)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ f) (r : ℝ) :
    HasDerivAt (fun u : ℝ => f (clockPoint u)) ((2 * Real.pi / 28) • angularTangent f (clockPoint r)) r := by
  let x := clockPoint r
  let k : ℝ := 2 * Real.pi / 28
  have hsmooth : ContDiff ℝ ∞ (fun v : ℝ => f (x * Circle.exp v)) :=
    (hf.comp (DiagramReparametrization.angularCurve_contMDiff x)).contDiff
  have hout : HasDerivAt (fun v : ℝ => f (x * Circle.exp v)) (angularTangent f x) 0 :=
    (hsmooth.differentiable (by simp) 0).hasDerivAt
  have hinner : HasDerivAt (fun u : ℝ => k * (u - r)) k r := by
    convert ((hasDerivAt_id r).sub_const r).const_mul k using 1 <;> simp
  have hout' : HasDerivAt (fun v : ℝ => f (x * Circle.exp v)) (angularTangent f x) (k * (r - r)) := by
    simpa using hout
  have hchain := hout'.scomp r hinner
  have heq : (fun u : ℝ => f (clockPoint u)) =
      (fun v : ℝ => f (x * Circle.exp v)) ∘ (fun u : ℝ => k * (u - r)) := by
    funext u
    change f (Circle.exp (2 * Real.pi / 28 * u)) =
      f (Circle.exp (2 * Real.pi / 28 * r) * Circle.exp (k * (u - r)))
    rw [← Circle.exp_add]
    congr 2
    dsimp only [k]
    ring
  rw [← heq] at hchain
  exact hchain

private def triangleModelVector (i : Fin 3) : Plane :=
  if i = 0 then ![1, 0] else if i = 1 then ![0, 1] else ![1, 1]

private def triangleModelOffset (i : Fin 3) : Plane :=
  if i = 2 then ![0, afterTime] else 0

private theorem triangleTemplate_linear_germ (i : Fin 3) (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 1) :
    riiiTemplate afterTime i =ᶠ[𝓝 s] (fun u : ℝ => u • triangleModelVector i + triangleModelOffset i) := by
  filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
  have hc := cutoff_one (show |u| ≤ 1 from abs_le.mpr ⟨hu.1.le, hu.2.le⟩)
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [riiiTemplate, hc, triangleModelVector, triangleModelOffset]

private theorem triangleTemplate_hasDerivAt (i : Fin 3) (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (riiiTemplate afterTime i) (triangleModelVector i) s := by
  have h := ((hasDerivAt_id s).smul_const (triangleModelVector i)).add_const (triangleModelOffset i)
  simpa using h.congr_of_eventuallyEq (triangleTemplate_linear_germ i s hs)

private def triangleAngularFactor (i : Fin 3) (s : ℝ) : ℝ :=
  deriv (M1TriangleReplacement.sourceTime i) s * (2 * Real.pi / 28)

private theorem triangleAngularFactor_pos (i : Fin 3) (s : ℝ) (hs : s ∈ Ioo (-10 : ℝ) 10) :
    0 < triangleAngularFactor i s :=
  mul_pos (triangleSourceTime_deriv_pos i s hs) (div_pos (mul_pos (by norm_num) Real.pi_pos) (by norm_num))

private theorem after_triangle_angularTangent (i : Fin 3) (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 1) :
    angularTangent afterRIII.curve ((M1TriangleReplacement.localArc i).chart s) =
      (triangleAngularFactor i s)⁻¹ •
        fderiv ℝ M1TriangleReplacement.planeChart (riiiTemplate afterTime i s) (triangleModelVector i) := by
  have hs10 : s ∈ Ioo (-10 : ℝ) 10 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have ht := (triangleSourceTime_smoothAt i s hs10).differentiableAt (by simp)
  have hclock := (nativeCurve_clock_hasDerivAt afterRIII.curve afterRIII.smooth
    (M1TriangleReplacement.sourceTime i s)).scomp s ht.hasDerivAt
  have htime : (fun u : ℝ => afterRIII.curve ((M1TriangleReplacement.localArc i).chart u)) =ᶠ[𝓝 s]
      (fun u : ℝ => afterRIII.curve (clockPoint (M1TriangleReplacement.sourceTime i u))) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs10] with u hu
    change afterRIII.curve ((M1TriangleReplacement.localArc i).chart u) =
      afterRIII.curve (M1TriangleReplacement.clockPoint (M1TriangleReplacement.sourceTime i u))
    rw [M1TriangleReplacement.sourceTime_chart i u ⟨hu.1.le, hu.2.le⟩]
  have hclock' := hclock.congr_of_eventuallyEq htime
  have hplane := (M1TriangleReplacement.planeChart.contMDiff.contDiff.differentiable (by simp)
    (riiiTemplate afterTime i s)).hasFDerivAt
  have hmodel := HasFDerivAt.comp_hasDerivAt s hplane (triangleTemplate_hasDerivAt i s hs)
  have hchart : (fun u : ℝ => afterRIII.curve ((M1TriangleReplacement.localArc i).chart u)) =ᶠ[𝓝 s]
      (fun u : ℝ => M1TriangleReplacement.planeChart (riiiTemplate afterTime i u)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs10] with u hu
    exact M1TriangleReplacement.afterCurve_chart i u hu
  have hmodel' := hmodel.congr_of_eventuallyEq hchart
  have heq : triangleAngularFactor i s •
      angularTangent afterRIII.curve ((M1TriangleReplacement.localArc i).chart s) =
      fderiv ℝ M1TriangleReplacement.planeChart (riiiTemplate afterTime i s) (triangleModelVector i) := by
    have h := hclock'.unique hmodel'
    change deriv (M1TriangleReplacement.sourceTime i) s • ((2 * Real.pi / 28) •
      angularTangent afterRIII.curve (M1TriangleReplacement.clockPoint (M1TriangleReplacement.sourceTime i s))) = _ at h
    rw [← M1TriangleReplacement.sourceTime_chart i s ⟨hs10.1.le, hs10.2.le⟩] at h
    simpa [triangleAngularFactor, smul_smul] using h
  calc
    _ = (triangleAngularFactor i s)⁻¹ • (triangleAngularFactor i s •
      angularTangent afterRIII.curve ((M1TriangleReplacement.localArc i).chart s)) := by
      rw [smul_smul, inv_mul_cancel₀ (ne_of_gt (triangleAngularFactor_pos i s hs10)), one_smul]
    _ = _ := by rw [heq]

private theorem trianglePlane_det_positive (p : Plane) :
    0 < det2 (fderiv ℝ M1TriangleReplacement.planeChart p ![(1 : ℝ), 0])
      (fderiv ℝ M1TriangleReplacement.planeChart p ![0, (1 : ℝ)]) := by
  have h := M1TrianglePlaneChart.jacobian_pos p
  change 0 < (fderiv ℝ M1TriangleReplacement.planeChart p ![(1 : ℝ), 0]) 0 *
    (fderiv ℝ M1TriangleReplacement.planeChart p ![0, (1 : ℝ)]) 1 -
    (fderiv ℝ M1TriangleReplacement.planeChart p ![0, (1 : ℝ)]) 0 *
    (fderiv ℝ M1TriangleReplacement.planeChart p ![(1 : ℝ), 0]) 1 at h
  simpa only [det2, mul_comm] using h

private theorem det2_smul_pair (a b : ℝ) (p q : Plane) :
    det2 (a • p) (b • q) = (a * b) * det2 p q := by
  simp only [det2, Pi.smul_apply, smul_eq_mul]
  ring

private theorem retained_C_chart0 :
    retainedSource 1 0 = (M1TriangleReplacement.localArc 0).chart (-1 / 4) := by
  change retainedSource 1 0 = (M1TriangleReplacement.localArc 0).chart (M1TriangleReplacement.sampleParameter 0)
  rw [M1TriangleReplacement.chart_samples 0 0]
  norm_num [retainedSource, retainedOldLabel, M1TriangleReplacement.afterSource,
    M1TriangleReplacement.afterClock, M1TriangleReplacement.sampleClock]

private theorem retained_C_chart2 :
    retainedSource 1 1 = (M1TriangleReplacement.localArc 2).chart (-1 / 4) := by
  change retainedSource 1 1 = (M1TriangleReplacement.localArc 2).chart (M1TriangleReplacement.sampleParameter 0)
  rw [M1TriangleReplacement.chart_samples 2 0]
  norm_num [retainedSource, retainedOldLabel, M1TriangleReplacement.afterSource,
    M1TriangleReplacement.afterClock, M1TriangleReplacement.sampleClock]

private theorem retained_D_chart1 :
    retainedSource 2 0 = (M1TriangleReplacement.localArc 1).chart (1 / 4) := by
  change retainedSource 2 0 = (M1TriangleReplacement.localArc 1).chart (M1TriangleReplacement.sampleParameter 2)
  rw [M1TriangleReplacement.chart_samples 1 2]
  norm_num [retainedSource, retainedOldLabel, M1TriangleReplacement.afterSource,
    M1TriangleReplacement.afterClock, M1TriangleReplacement.sampleClock]

private theorem retained_D_chart2 :
    retainedSource 2 1 = (M1TriangleReplacement.localArc 2).chart 0 := by
  change retainedSource 2 1 = (M1TriangleReplacement.localArc 2).chart (M1TriangleReplacement.sampleParameter 1)
  rw [M1TriangleReplacement.chart_samples 2 1]
  norm_num [retainedSource, retainedOldLabel, M1TriangleReplacement.afterSource,
    M1TriangleReplacement.afterClock, M1TriangleReplacement.sampleClock]

private theorem retained_C_det_positive :
    0 < det2 (angularTangent threeCurve (retainedSource 1 0))
      (angularTangent threeCurve (retainedSource 1 1)) := by
  rw [angularTangent_eq_of_germ (retainedSource_exterior_germ 1 0),
    angularTangent_eq_of_germ (retainedSource_exterior_germ 1 1),
    retained_C_chart0, retained_C_chart2,
    after_triangle_angularTangent 0 (-1 / 4) (by norm_num),
    after_triangle_angularTangent 2 (-1 / 4) (by norm_num)]
  have hc : riiiTemplate afterTime 0 (-1 / 4) = (![-1 / 4, 0] : Plane) := by
    ext j; fin_cases j <;> norm_num [riiiTemplate]
  have hc2 : riiiTemplate afterTime 2 (-1 / 4) = (![-1 / 4, 0] : Plane) := by
    ext j; fin_cases j <;> norm_num [riiiTemplate, afterTime, cutoff_one (by norm_num : |(-1 / 4 : ℝ)| ≤ 1),
      cutoff_one (by norm_num : |(1 / 4 : ℝ)| ≤ 1)]
  rw [hc, hc2, det2_smul_pair, det2_linear_pair]
  have h0 := inv_pos.mpr (triangleAngularFactor_pos 0 (-1 / 4) (by norm_num))
  have h2 := inv_pos.mpr (triangleAngularFactor_pos 2 (-1 / 4) (by norm_num))
  have hv : det2 (triangleModelVector 0) (triangleModelVector 2) = 1 := by
    norm_num [triangleModelVector, det2]
  rw [hv, mul_one]
  exact mul_pos (mul_pos h0 h2) (trianglePlane_det_positive _)

private theorem retained_D_det_negative :
    det2 (angularTangent threeCurve (retainedSource 2 0))
      (angularTangent threeCurve (retainedSource 2 1)) < 0 := by
  rw [angularTangent_eq_of_germ (retainedSource_exterior_germ 2 0),
    angularTangent_eq_of_germ (retainedSource_exterior_germ 2 1),
    retained_D_chart1, retained_D_chart2,
    after_triangle_angularTangent 1 (1 / 4) (by norm_num),
    after_triangle_angularTangent 2 0 (by norm_num)]
  have hd : riiiTemplate afterTime 1 (1 / 4) = (![0, 1 / 4] : Plane) := by
    ext j; fin_cases j <;> norm_num [riiiTemplate]
  have hd2 : riiiTemplate afterTime 2 0 = (![0, 1 / 4] : Plane) := by
    ext j; fin_cases j <;> norm_num [riiiTemplate, afterTime, cutoff_one (by norm_num : |(0 : ℝ)| ≤ 1)]
  rw [hd, hd2, det2_smul_pair, det2_linear_pair]
  have h1 := inv_pos.mpr (triangleAngularFactor_pos 1 (1 / 4) (by norm_num))
  have h2 := inv_pos.mpr (triangleAngularFactor_pos 2 0 (by norm_num))
  have hv : det2 (triangleModelVector 1) (triangleModelVector 2) = -1 := by
    norm_num [triangleModelVector, det2]
  rw [hv]
  have hp := mul_pos (mul_pos h1 h2) (trianglePlane_det_positive ![0, (1 / 4 : ℝ)])
  nlinarith

theorem occurrence_det_C : 0 < det2 (occurrenceTangent 1) (occurrenceTangent 4) := by
  simpa [occurrenceTangent, retainedSource_occurrence, retainedOccurrence] using retained_C_det_positive

theorem occurrence_det_D : det2 (occurrenceTangent 2) (occurrenceTangent 5) < 0 := by
  simpa [occurrenceTangent, retainedSource_occurrence, retainedOccurrence] using retained_D_det_negative

/-- 실제 retained point에서의 RI 이후/이전 native angular germ 미분. -/
theorem retained_tangent (q : Fin 3) (i : Fin 2) :
    angularTangent threeCurve (retainedSource q i) =
      angularTangent afterRIII.curve (retainedSource q i) :=
  angularTangent_eq_of_germ (retainedSource_exterior_germ q i)

/-- native RI 생성 step의 실제 방향. -/
theorem actual_creation_step : FreeStep threeDiagram afterRIII := FreeStep.ri actual_I

/-- 원래 m1 Diagram → RIII → 실제 RI 삭제 → 세 교차점 Diagram. -/
theorem original_to_three : FreeEquiv M1TriangleReplacement.beforeDiagram threeDiagram :=
  M1TriangleReplacement.actual_freeEquiv.trans actual_deletion

/-- 실제 over 라벨을 적용한 세 crossing의 over-first determinant 양성. -/
theorem retained_overFirst_det_pos (q : Fin 3) :
    0 < if threeDiagram.over (retainedDouble q) then
      det2 (angularTangent threeCurve (retainedSource q 0)) (angularTangent threeCurve (retainedSource q 1))
    else det2 (angularTangent threeCurve (retainedSource q 1)) (angularTangent threeCurve (retainedSource q 0)) := by
  rw [retainedOver_label]
  fin_cases q
  · change 0 < det2 (angularTangent threeCurve (retainedSource 0 1))
      (angularTangent threeCurve (retainedSource 0 0))
    have he : det2 (angularTangent threeCurve (retainedSource 0 1))
        (angularTangent threeCurve (retainedSource 0 0)) =
        -det2 (angularTangent threeCurve (retainedSource 0 0))
          (angularTangent threeCurve (retainedSource 0 1)) := by dsimp only [det2]; ring
    rw [he]
    exact neg_pos.mpr retained_A_det_negative
  · change 0 < det2 (angularTangent threeCurve (retainedSource 1 0))
      (angularTangent threeCurve (retainedSource 1 1))
    exact retained_C_det_positive
  · change 0 < det2 (angularTangent threeCurve (retainedSource 2 1))
      (angularTangent threeCurve (retainedSource 2 0))
    have he : det2 (angularTangent threeCurve (retainedSource 2 1))
        (angularTangent threeCurve (retainedSource 2 0)) =
        -det2 (angularTangent threeCurve (retainedSource 2 0))
          (angularTangent threeCurve (retainedSource 2 1)) := by dsimp only [det2]; ring
    rw [he]
    exact neg_pos.mpr retained_D_det_negative

/-- 실제 선택된 RI source coordinate를 소비하는 공개 출력. -/
noncomputable def actualArc : SourceArc := curlArc

/-- 실제 N/κ/P/Q 합성으로 만들어진 native global plane chart 출력. -/
noncomputable def actualPlane : Plane ≃ₘ[ℝ] Plane := globalPlaneChart

/-- 실제 decreasing clock의 정확한 열린 source image. -/
theorem arc_target : actualArc.chart.target =
    clockPoint '' Ioo (5 / 8 - 19 * clockEpsilon / 2) (51 / 8 + 19 * clockEpsilon / 2) := by
  rw [← actualArc.chart.image_source_eq_target, actualArc.source_eq]
  ext z
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨clockTime clockEpsilon s, ?_, ?_⟩
    · have hanti := clockTime_strictAnti clockEpsilon clockEpsilon_pos clockEpsilon_le
      have hl := hanti hs.2
      have hu := hanti hs.1
      have he := clockTime_closed_endpoints clockEpsilon
      rw [he.1] at hu
      rw [he.2] at hl
      exact ⟨hl, hu⟩
    · change clockPoint (clockTime clockEpsilon s) = curlArc.chart s
      exact (curlArcAt_apply clockEpsilon clockEpsilon_pos clockEpsilon_le s).symm
  · rintro ⟨r, hr, rfl⟩
    let e := clockDiffeomorphAt clockEpsilon clockEpsilon_pos clockEpsilon_le
    let s := e.symm r
    have he : clockTime clockEpsilon s = r := by
      rw [← clockDiffeomorphAt_apply clockEpsilon clockEpsilon_pos clockEpsilon_le]
      exact e.apply_symm_apply r
    have ha := (clockTime_strictAnti clockEpsilon clockEpsilon_pos clockEpsilon_le).antitone
    have hend := clockTime_closed_endpoints clockEpsilon
    have hs : s ∈ Ioo (-10 : ℝ) 10 := by
      constructor
      · by_contra hn
        have h := ha (le_of_not_gt hn)
        rw [he, hend.1] at h
        linarith [hr.2]
      · by_contra hn
        have h := ha (le_of_not_gt hn)
        rw [he, hend.2] at h
        linarith [hr.1]
    refine ⟨s, hs, ?_⟩
    exact (curlArcAt_apply clockEpsilon clockEpsilon_pos clockEpsilon_le s).trans
      (congrArg clockPoint he)

/-- 닫힌 ±10의 실제 source 값은 열린 target 밖이다. -/
theorem source_endpoints_excluded (e : Fin 2) :
    actualArc.chart (![(-10 : ℝ), 10] e) ∉ actualArc.chart.target := by
  change curlArc.chart (![(-10 : ℝ), 10] e) ∉ curlArc.chart.target
  exact curlArcAt_closed_endpoint_not_target clockEpsilon clockEpsilon_pos clockEpsilon_le _
    (by fin_cases e <;> norm_num)

/-- 실제 after template의 양쪽 닫힌 끝점 포함 값 matching. -/
theorem after_template_closed (s : ℝ) (hs : s ∈ Icc (-10 : ℝ) 10) :
    afterRIII.curve (actualArc.chart s) = actualPlane (riTemplate afterTime 0 s) := by
  change afterRIII.curve ((curlArcAt clockEpsilon clockEpsilon_pos clockEpsilon_le).chart s) =
    globalPlaneChart (riTemplate afterTime 0 s)
  rw [curlArcAt_apply clockEpsilon clockEpsilon_pos clockEpsilon_le s]
  exact (globalPlaneChart_closed_matching s hs).symm

/-- 새 before template도 실제 양쪽 닫힌 끝점까지 일치한다. 열린 germ과 구별한다. -/
theorem threeCurve_template_closed (s : ℝ) (hs : s ∈ Icc (-10 : ℝ) 10) :
    threeCurve (actualArc.chart s) = actualPlane (riTemplate beforeTime 0 s) := by
  change threeCurve (curlArc.chart s) = globalPlaneChart (riTemplate beforeTime 0 s)
  by_cases hi : s ∈ Ioo (-10 : ℝ) 10
  · exact threeCurve_on_arc s hi
  · have he : s = -10 ∨ s = 10 := by
      by_cases hl : -10 < s
      · right
        have hu : ¬s < 10 := fun hu => hi ⟨hl, hu⟩
        linarith [hs.2]
      · left
        linarith [hs.1]
    have hz : curlArc.chart s ∉ curlArc.chart.target :=
      curlArcAt_closed_endpoint_not_target clockEpsilon clockEpsilon_pos clockEpsilon_le s he
    have hafter : afterRIII.curve (curlArc.chart s) = globalPlaneChart (riTemplate afterTime 0 s) :=
      after_template_closed s hs
    rw [threeCurve_outside_arc _ hz, hafter]
    congr 1
    have hc : cutoff s = 0 := cutoff_zero (by rcases he with rfl | rfl <;> norm_num)
    simp [riTemplate, hc]

/-- 양쪽 닫힌 끝점에서 두 실제 곡선 모두 전역 chart의 모델 원판 밖이다. -/
theorem endpoint_both_outside (e : Fin 2) :
    afterRIII.curve (actualArc.chart (![(-10 : ℝ), 10] e)) ∉ actualPlane '' modelDisk ∧
    threeCurve (actualArc.chart (![(-10 : ℝ), 10] e)) ∉ actualPlane '' modelDisk := by
  have hz := source_endpoints_excluded e
  have hafter : afterRIII.curve (actualArc.chart (![(-10 : ℝ), 10] e)) ∉ actualPlane '' modelDisk := by
    rintro ⟨p, hp, he⟩
    apply globalPlaneChart_whole_euclidean_disk_foreign_guard p (show euclideanSquare p ≤ 25 from le_of_lt hp)
      (actualArc.chart (![(-10 : ℝ), 10] e)) hz
    exact he
  refine ⟨hafter, ?_⟩
  rw [threeCurve_outside_arc _ hz]
  exact hafter

/-- 실제 Threshold12 affine track의 properness; desired proper output 입력은 없다. -/
theorem actualTrack_proper : IsProperMap (RealArcGraphIsotopy.track kappaTrack) :=
  isProperMap_affine_track_threshold12 kappaTrack_smooth.continuous kappaTrack_tail
end KnotHolonomy.Family.M1ReidemeisterOne
