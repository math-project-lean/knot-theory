import KnotHolonomy.ProofExecution20261113.OriginalCompactAdjointSobolevCoulombProduct
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology ContDiff ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "Quat" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalOneLocalSquareBudgetBoundsBothActualSmoothRows

open private opNorm_le_sum_basis from
  KnotHolonomy.ProofExecution20261113.OriginalCompactAdjointSobolevCoulombProduct

/- A bound in the four *physical* directions controls the operator norm for
both target spaces. No normalization of the coordinate frame is needed. -/
private lemma operator_bound
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E4 →L[ℝ] F) {b : ℝ}
    (hd : ∀ i : Fin 4, ‖T (EuclideanSpace.single i (1 : ℝ))‖ ≤ b) :
    ‖T‖ ≤ 4 * b := by
  calc
    ‖T‖ ≤ ∑ i : Fin 4, ‖T (EuclideanSpace.single i (1 : ℝ))‖ :=
      opNorm_le_sum_basis T
    _ ≤ ∑ _i : Fin 4, b :=
      Finset.sum_le_sum fun i _ => hd i
    _ = 4 * b := by simp

private lemma uniform_derivative_bound
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set E4} {h : E4 → ℝ} {w : E4 → F} {L H : ℝ}
    (hL : 0 ≤ L)
    (hmax : ∀ z ∈ K, h z ≤ H)
    (hd : ∀ z ∈ K, ∀ i : Fin 4,
      ‖fderiv ℝ w z (EuclideanSpace.single i (1 : ℝ))‖ ≤ L * (1 + h z)) :
    ∀ z ∈ K, ‖fderiv ℝ w z‖ ≤ 4 * (L * (1 + H)) := by
  intro z hz
  apply operator_bound
  intro i
  calc
    ‖fderiv ℝ w z (EuclideanSpace.single i (1 : ℝ))‖
        ≤ L * (1 + h z) := hd z hz i
    _ ≤ L * (1 + H) :=
      mul_le_mul_of_nonneg_left (show 1 + h z ≤ 1 + H by linarith only [hmax z hz]) hL

private lemma variation_on_closed_ball
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : E4} {r B : ℝ} {w : E4 → F}
    (hw : ContDiff ℝ ∞ w)
    (hbound : ∀ z ∈ Metric.closedBall x r, ‖fderiv ℝ w z‖ ≤ B) :
    ∀ y ∈ Metric.closedBall x r, ∀ z ∈ Metric.closedBall x r,
      dist (w y) (w z) ≤ B * dist y z := by
  have hdiff : Differentiable ℝ w := hw.differentiable (by simp)
  have hconv : Convex ℝ (Metric.closedBall x r) := convex_closedBall x r
  intro y hy z hz
  rw [dist_eq_norm, dist_eq_norm]
  exact hconv.norm_image_sub_le_of_norm_fderiv_le
    (fun t _ => hdiff t) hbound hz hy

private lemma diameter_bound
    {x y z : E4} {r : ℝ}
    (hy : y ∈ Metric.closedBall x r)
    (hz : z ∈ Metric.closedBall x r) :
    dist y z ≤ 2 * r := by
  have h₁ : dist y x ≤ r := Metric.mem_closedBall.mp hy
  have h₂ : dist x z ≤ r := by
    rw [dist_comm]
    exact Metric.mem_closedBall.mp hz
  calc
    dist y z ≤ dist y x + dist x z := dist_triangle _ _ _
    _ ≤ r + r := add_le_add h₁ h₂
    _ = 2 * r := (two_mul r).symm

/- At a maximum H the oscillation is at most (1+H)/2. The factor 16
accounts for the four coordinates, the diameter, and the absorption. -/
private lemma half_oscillation
    {r L H d : ℝ}
    (hL : 0 ≤ L)
    (hH : 0 ≤ H)
    (hsmall : 16 * r * L ≤ 1)
    (hd : d ≤ 2 * r) :
    4 * (L * (1 + H)) * d ≤ (1 + H) / 2 := by
  have hfactor : 0 ≤ 4 * (L * (1 + H)) := by positivity
  calc
    4 * (L * (1 + H)) * d
        ≤ 4 * (L * (1 + H)) * (2 * r) :=
      mul_le_mul_of_nonneg_left hd hfactor
    _ = (16 * r * L) * ((1 + H) / 2) := by ring
    _ ≤ 1 * ((1 + H) / 2) :=
      mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ = (1 + H) / 2 := one_mul _

private lemma peak_gives_lower_bound
    {x p : E4} {r L : ℝ} {h : E4 → ℝ}
    (hL : 0 ≤ L)
    (hsmall : 16 * r * L ≤ 1)
    (hh : ContDiff ℝ ∞ h)
    (hp : p ∈ Metric.closedBall x r)
    (hpos : 0 ≤ h p)
    (hmax : ∀ z ∈ Metric.closedBall x r, h z ≤ h p)
    (hd : ∀ z ∈ Metric.closedBall x r, ∀ i : Fin 4,
      ‖fderiv ℝ h z (EuclideanSpace.single i (1 : ℝ))‖ ≤ L * (1 + h z)) :
    ∀ z ∈ Metric.closedBall x r, (h p - 1) / 2 ≤ ‖h z‖ := by
  have hbound := uniform_derivative_bound hL hmax hd
  have hvar := variation_on_closed_ball hh hbound
  intro z hz
  have hdrop : h p - h z ≤ (1 + h p) / 2 := by
    calc
      h p - h z ≤ |h p - h z| := le_abs_self _
      _ = dist (h p) (h z) := (Real.dist_eq _ _).symm
      _ ≤ 4 * (L * (1 + h p)) * dist p z := hvar p hp z hz
      _ ≤ (1 + h p) / 2 :=
        half_oscillation hL hpos hsmall (diameter_bound hp hz)
  rw [Real.norm_eq_abs]
  linarith [le_abs_self (h z)]

private lemma physical_volume_pos
    {x : E4} {r : ℝ} (hr : 0 < r) :
    0 < (volume (Metric.closedBall x r)).toReal := by
  have hpos : 0 < volume (Metric.closedBall x r) :=
    Metric.measure_closedBall_pos volume x hr
  have hfin : volume (Metric.closedBall x r) ≠ (⊤ : ℝ≥0∞) :=
    (isCompact_closedBall x r).measure_lt_top.ne
  exact ENNReal.toReal_pos hpos.ne' hfin

/- We integrate a constant lower bound only on the closed ball. The
right-hand side is the original whole-space integral of the norm. -/
private lemma integrated_lower_bound
    {x : E4} {r b : ℝ} {h : E4 → ℝ}
    (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h)
    (hlower : ∀ z ∈ Metric.closedBall x r, b ≤ ‖h z‖) :
    (volume (Metric.closedBall x r)).toReal * b ≤ ∫ z, ‖h z‖ := by
  let K := Metric.closedBall x r
  have hK : MeasurableSet K := measurableSet_closedBall
  have hfin : volume K ≠ (⊤ : ℝ≥0∞) :=
    (isCompact_closedBall x r).measure_lt_top.ne
  have hconst : IntegrableOn (fun _ : E4 => b) K volume :=
    integrableOn_const hfin
  have hint : Integrable h volume :=
    hh.continuous.integrable_of_hasCompactSupport hc
  have hnorm : Integrable (fun z => ‖h z‖) volume := hint.norm
  calc
    (volume K).toReal * b = ∫ _z in K, b := by
      rw [setIntegral_const, measureReal_def, smul_eq_mul]
    _ ≤ ∫ z in K, ‖h z‖ :=
      setIntegral_mono_on hconst hnorm.integrableOn hK hlower
    _ ≤ ∫ z, ‖h z‖ :=
      setIntegral_le_integral hnorm (Eventually.of_forall fun z => norm_nonneg (h z))

private lemma peak_bound
    {x : E4} {r L A : ℝ} {h : E4 → ℝ}
    (hr : 0 < r)
    (hL : 0 ≤ L)
    (hsmall : 16 * r * L ≤ 1)
    (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h)
    (hbudget : (∫ z, ‖h z‖) ≤ A)
    (hnonneg : ∀ z ∈ Metric.closedBall x r, 0 ≤ h z)
    (hd : ∀ z ∈ Metric.closedBall x r, ∀ i : Fin 4,
      ‖fderiv ℝ h z (EuclideanSpace.single i (1 : ℝ))‖ ≤ L * (1 + h z)) :
    ∀ z ∈ Metric.closedBall x r,
      h z ≤ 1 + 2 * A / (volume (Metric.closedBall x r)).toReal := by
  have hne : (Metric.closedBall x r).Nonempty :=
    ⟨x, Metric.mem_closedBall_self hr.le⟩
  obtain ⟨p, hp, hpmax⟩ :=
    (isCompact_closedBall x r).exists_isMaxOn hne hh.continuous.continuousOn
  have hmax : ∀ z ∈ Metric.closedBall x r, h z ≤ h p :=
    fun _ hz => hpmax hz
  have hlower :=
    peak_gives_lower_bound hL hsmall hh hp (hnonneg p hp) hmax hd
  have hmul : (volume (Metric.closedBall x r)).toReal * ((h p - 1) / 2) ≤ A :=
    (integrated_lower_bound hh hc hlower).trans hbudget
  have hvol := physical_volume_pos (x := x) hr
  have hdiv : h p - 1 ≤ 2 * A / (volume (Metric.closedBall x r)).toReal := by
    apply (le_div_iff₀ hvol).2
    linarith only [hmul]
  intro z hz
  exact (hmax z hz).trans (by linarith only [hdiv])

/- The scalar estimate can now be used for the second row without
maximizing a quaternion-valued function. -/
private lemma quaternion_estimates
    {x : E4} {r L H : ℝ} {h : E4 → ℝ} {v : E4 → Quat}
    (hL : 0 ≤ L)
    (hv : ContDiff ℝ ∞ v)
    (hpeak : ∀ z ∈ Metric.closedBall x r, h z ≤ H)
    (hvalue : ∀ z ∈ Metric.closedBall x r, ‖v z‖ ≤ 1 + h z)
    (hd : ∀ z ∈ Metric.closedBall x r, ∀ i : Fin 4,
      ‖fderiv ℝ v z (EuclideanSpace.single i (1 : ℝ))‖ ≤ L * (1 + h z)) :
    (∀ z ∈ Metric.closedBall x r,
      ‖v z‖ ≤ 1 + H ∧ ‖fderiv ℝ v z‖ ≤ 4 * (L * (1 + H))) ∧
    ∀ y ∈ Metric.closedBall x r, ∀ z ∈ Metric.closedBall x r,
      dist (v y) (v z) ≤ 4 * (L * (1 + H)) * dist y z := by
  have hbound := uniform_derivative_bound hL hpeak hd
  refine ⟨?_, variation_on_closed_ball hv hbound⟩
  intro z hz
  refine ⟨?_, hbound z hz⟩
  calc
    ‖v z‖ ≤ 1 + h z := hvalue z hz
    _ ≤ 1 + H := by linarith only [hpeak z hz]

/-- A single constant, chosen before the two smooth functions, works on
the entire closed ball for both values and the quaternionic derivative. -/
theorem one_local_square_budget_bounds_both_actual_smooth_rows :
  ∀ (x : E4) (r L A : ℝ),
    0 < r → 0 ≤ L → 0 ≤ A → 16 * r * L ≤ 1 →
    let K := Metric.closedBall x r
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : E4 → ℝ) (v : E4 → Quat),
      ContDiff ℝ ∞ h → HasCompactSupport h → ContDiff ℝ ∞ v →
      (∫ z, ‖h z‖) ≤ A →
      (∀ z ∈ K, 0 ≤ h z ∧ ‖v z‖ ≤ 1 + h z ∧ ∀ i : Fin 4,
        ‖fderiv ℝ h z (EuclideanSpace.single i (1 : ℝ))‖ ≤ L * (1 + h z) ∧
        ‖fderiv ℝ v z (EuclideanSpace.single i (1 : ℝ))‖ ≤ L * (1 + h z)) →
      (∀ z ∈ K, h z ≤ C ∧ ‖v z‖ ≤ C ∧ ‖fderiv ℝ v z‖ ≤ C) ∧
      ∀ y ∈ K, ∀ z ∈ K, dist (v y) (v z) ≤ C * dist y z := by
  intro x r L A hr hL hA hsmall K
  let H := 1 + 2 * A / (volume K).toReal
  let B := 4 * (L * (1 + H))
  let C := max (1 + H) B
  have hvol : 0 < (volume K).toReal := physical_volume_pos (x := x) hr
  have hH : 0 ≤ H := by
    dsimp [H]
    positivity
  have hvalueC : 1 + H ≤ C := le_max_left _ _
  have hderivC : B ≤ C := le_max_right _ _
  have hC : 0 ≤ C := (show 0 ≤ 1 + H by linarith only [hH]).trans hvalueC
  refine ⟨C, hC, ?_⟩
  intro h v hh hc hv hbudget hrows
  have hpos : ∀ z ∈ K, 0 ≤ h z :=
    fun z hz => (hrows z hz).1
  have hvalue : ∀ z ∈ K, ‖v z‖ ≤ 1 + h z :=
    fun z hz => (hrows z hz).2.1
  have hcoords : ∀ z ∈ K, ∀ i : Fin 4,
      ‖fderiv ℝ h z (EuclideanSpace.single i (1 : ℝ))‖ ≤ L * (1 + h z) :=
    fun z hz i => ((hrows z hz).2.2 i).1
  have vcoords : ∀ z ∈ K, ∀ i : Fin 4,
      ‖fderiv ℝ v z (EuclideanSpace.single i (1 : ℝ))‖ ≤ L * (1 + h z) :=
    fun z hz i => ((hrows z hz).2.2 i).2
  have hpeak : ∀ z ∈ K, h z ≤ H :=
    peak_bound (x := x) hr hL hsmall hh hc hbudget hpos hcoords
  obtain ⟨hquat, hdist⟩ :=
    quaternion_estimates (x := x) (r := r) hL hv hpeak hvalue vcoords
  constructor
  · intro z hz
    obtain ⟨hvz, hdvz⟩ := hquat z hz
    have hHC : H ≤ C :=
      (show H ≤ 1 + H by linarith).trans hvalueC
    exact ⟨(hpeak z hz).trans hHC, hvz.trans hvalueC, hdvz.trans hderivC⟩
  · intro y hy z hz
    calc
      dist (v y) (v z) ≤ B * dist y z := hdist y hy z hz
      _ ≤ C * dist y z := mul_le_mul_of_nonneg_right hderivC dist_nonneg

private theorem checkedExpected :
  ∀ (x : E4) (r L A : ℝ),
    0 < r → 0 ≤ L → 0 ≤ A → 16 * r * L ≤ 1 →
    let K := Metric.closedBall x r
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : E4 → ℝ) (v : E4 → Quat),
      ContDiff ℝ ∞ h → HasCompactSupport h → ContDiff ℝ ∞ v →
      (∫ z, ‖h z‖) ≤ A →
      (∀ z ∈ K, 0 ≤ h z ∧ ‖v z‖ ≤ 1 + h z ∧ ∀ i : Fin 4,
        ‖fderiv ℝ h z (EuclideanSpace.single i (1 : ℝ))‖ ≤ L * (1 + h z) ∧
        ‖fderiv ℝ v z (EuclideanSpace.single i (1 : ℝ))‖ ≤ L * (1 + h z)) →
      (∀ z ∈ K, h z ≤ C ∧ ‖v z‖ ≤ C ∧ ‖fderiv ℝ v z‖ ≤ C) ∧
      ∀ y ∈ K, ∀ z ∈ K, dist (v y) (v z) ≤ C * dist y z := one_local_square_budget_bounds_both_actual_smooth_rows

end KnotHolonomy.ProofExecution20261113.OriginalOneLocalSquareBudgetBoundsBothActualSmoothRows
