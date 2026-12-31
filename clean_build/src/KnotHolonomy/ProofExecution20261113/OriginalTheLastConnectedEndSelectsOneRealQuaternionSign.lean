import KnotHolonomy.ProofExecution20261113.OriginalTheFourFirstRowsBoundTheSameQuaternionSubsequenceOnOneClosedBall

noncomputable section
open Set MeasureTheory
open scoped ContDiff BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "Quat" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalTheLastConnectedEndSelectsOneRealQuaternionSign

universe u

open private opNorm_le_sum_basis from
  KnotHolonomy.ProofExecution20261113.OriginalCompactAdjointSobolevCoulombProduct
open private closed_ball_variation from
  KnotHolonomy.ProofExecution20261113.OriginalTheFourFirstRowsBoundTheSameQuaternionSubsequenceOnOneClosedBall

/- Project onto the real axis inside the same target space used by
the closed ball estimate. This loses no distance in the real coordinate. -/
private def axis : Quat →L[ℝ] Quat :=
  let p : Quat →L[ℝ] ℝ :=
    ⟨(show Quat →ₗ[ℝ] ℝ from QuaternionAlgebra.reₗ _ _ _), Quaternion.continuous_re⟩
  p.smulRight (1 : Quat)

private lemma axis_norm (v : Quat) :
    ‖axis v‖ = |v.re| := by
  change ‖v.re • (1 : Quat)‖ = _
  rw [norm_smul, Real.norm_eq_abs, norm_one, mul_one]

private lemma axis_dist (v u : Quat) :
    dist (axis v) (axis u) = |v.re - u.re| := by
  rw [dist_eq_norm, ← map_sub, axis_norm, Quaternion.re_sub]

private lemma abs_re_le (v : Quat) :
    |v.re| ≤ ‖v‖ := by
  have h := abs_real_inner_le_norm v (1 : Quat)
  rw [Quaternion.inner_def, star_one, mul_one, norm_one, mul_one] at h
  exact h

/- Only the real coordinate is cyclic. In particular there is no
estimate of the size of b in the hypotheses or in the calculation. -/
private lemma remove_connection (v b t a : Quat) :
    (t - b * v + v * (b + a)).re = (t + v * a).re := by
  have hcomm : (v * b).re = (b * v).re := by
    rw [Quaternion.re_mul, Quaternion.re_mul]
    ring
  rw [mul_add, Quaternion.re_add, Quaternion.re_sub, Quaternion.re_add,
    hcomm, Quaternion.re_add]
  ring

private lemma unscale_row {L K : ℝ} {t : Quat}
    (hL : 0 < L) (ht : ‖(L ^ 2) • t‖ ≤ K) :
    ‖t‖ ≤ K / L ^ 2 := by
  have hpos : 0 < L ^ 2 := pow_pos hL _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos] at ht
  rw [le_div_iff₀ hpos, mul_comm]
  exact ht

private lemma real_row_bound
    {L K : ℝ} {v t a : Quat} (b : Quat)
    (hL : 0 < L) (hv : ‖v‖ ≤ 2)
    (ht : ‖(L ^ 2) • t‖ ≤ K)
    (ha : ‖(L ^ 2) • a‖ ≤ K) :
    ‖axis (t - b * v + v * (b + a))‖ ≤ 3 * (K / L ^ 2) := by
  have ht' := unscale_row hL ht
  have ha' := unscale_row hL ha
  have hva : ‖v * a‖ ≤ 2 * (K / L ^ 2) := by
    calc
      ‖v * a‖ ≤ ‖v‖ * ‖a‖ := norm_mul_le _ _
      _ ≤ 2 * ‖a‖ := mul_le_mul_of_nonneg_right hv (norm_nonneg _)
      _ ≤ 2 * (K / L ^ 2) := mul_le_mul_of_nonneg_left ha' (by norm_num)
  calc
    ‖axis (t - b * v + v * (b + a))‖ = |(t + v * a).re| := by
      rw [axis_norm, remove_connection]
    _ ≤ ‖t + v * a‖ := abs_re_le _
    _ ≤ ‖t‖ + ‖v * a‖ := norm_add_le _ _
    _ ≤ K / L ^ 2 + 2 * (K / L ^ 2) := add_le_add ht' hva
    _ = 3 * (K / L ^ 2) := by ring

/- The derivative of the projected representative uses the ambient
derivative even at a point of the boundary sphere. -/
private lemma projected_derivative
    {z : E4} {W : E4 → Quat} (hd : DifferentiableAt ℝ W z) (v : E4) :
    fderiv ℝ (axis ∘ W) z v = axis (fderiv ℝ W z v) := by
  have hc : HasFDerivAt (axis ∘ W) (axis.comp (fderiv ℝ W z)) z :=
    axis.hasFDerivAt.comp z hd.hasFDerivAt
  rw [hc.fderiv, ContinuousLinearMap.comp_apply]

private lemma projected_bound
    {L K : ℝ} {z : E4} {W : E4 → Quat}
    {B T A : Fin 4 → E4 → Quat}
    (hL : 0 < L) (hd : DifferentiableAt ℝ W z)
    (hval : ‖W z‖ ≤ 2)
    (hrows : ∀ j, ‖(L ^ 2) • T j z‖ ≤ K ∧ ‖(L ^ 2) • A j z‖ ≤ K ∧
      fderiv ℝ W z (EuclideanSpace.single j (1 : ℝ)) =
        T j z - B j z * W z + W z * (B j z + A j z)) :
    ‖fderiv ℝ (axis ∘ W) z‖ ≤ 12 * (K / L ^ 2) := by
  let D := fderiv ℝ (axis ∘ W) z
  have hb (j : Fin 4) :
      ‖D (EuclideanSpace.single j (1 : ℝ))‖ ≤ 3 * (K / L ^ 2) := by
    obtain ⟨ht, ha, heq⟩ := hrows j
    dsimp only [D]
    rw [projected_derivative hd, heq]
    exact real_row_bound (B j z) hL hval ht ha
  calc
    ‖D‖ ≤ ∑ j : Fin 4, ‖D (EuclideanSpace.single j (1 : ℝ))‖ :=
      opNorm_le_sum_basis D
    _ ≤ ∑ _j : Fin 4, 3 * (K / L ^ 2) :=
      Finset.sum_le_sum fun j _ => hb j
    _ = 4 * (3 * (K / L ^ 2)) := by simp
    _ = 12 * (K / L ^ 2) := by ring

private lemma variation_on_chart
    {L K r : ℝ} {c : E4} {O : Set E4} {W : E4 → Quat}
    {B T A : Fin 4 → E4 → Quat}
    (hL : 0 < L) (hO : IsOpen O) (hsub : Metric.closedBall c r ⊆ O)
    (hd : ContDiffOn ℝ 1 W O)
    (hrows : ∀ z ∈ Metric.closedBall c r, ‖W z‖ ≤ 2 ∧
      ∀ j, ‖(L ^ 2) • T j z‖ ≤ K ∧ ‖(L ^ 2) • A j z‖ ≤ K ∧
        fderiv ℝ W z (EuclideanSpace.single j (1 : ℝ)) =
          T j z - B j z * W z + W z * (B j z + A j z)) :
    ∀ y ∈ Metric.closedBall c r, ∀ z ∈ Metric.closedBall c r,
      |(W y).re - (W z).re| ≤ 12 * (K / L ^ 2) * dist y z := by
  have hreg : ContDiffOn ℝ 1 (axis ∘ W) O :=
    axis.contDiff.comp_contDiffOn hd
  have hb : ∀ z ∈ Metric.closedBall c r,
      ‖fderiv ℝ (axis ∘ W) z‖ ≤ 12 * (K / L ^ 2) := by
    intro z hz
    have hz' : DifferentiableAt ℝ W z :=
      hd.differentiableOn_one.differentiableAt (hO.mem_nhds (hsub hz))
    exact projected_bound hL hz' (hrows z hz).1 (hrows z hz).2
  intro y hy z hz
  rw [← axis_dist]
  exact closed_ball_variation hO hsub hreg hb y hy z hz

/- The diameter estimate is uniform in the position and radius of
the chart. It applies to any pair of lifts in this chart, including
the center and a lift of a point on the end. -/
private lemma oscillation_on_chart
    {L K r : ℝ} {c : E4} {W : E4 → Quat}
    (hK : 0 ≤ K) (hr : r ≤ 1)
    (hv : ∀ y ∈ Metric.closedBall c r, ∀ z ∈ Metric.closedBall c r,
      |(W y).re - (W z).re| ≤ 12 * (K / L ^ 2) * dist y z)
    {y z : E4} (hy : y ∈ Metric.closedBall c r) (hz : z ∈ Metric.closedBall c r) :
    |(W y).re - (W z).re| ≤ 24 * (K / L ^ 2) := by
  have hyc : dist y c ≤ 1 := (Metric.mem_closedBall.mp hy).trans hr
  have hcz : dist c z ≤ 1 := by
    rw [dist_comm]
    exact (Metric.mem_closedBall.mp hz).trans hr
  have hdiam : dist y z ≤ 2 := by
    calc
      dist y z ≤ dist y c + dist c z := dist_triangle y c z
      _ ≤ 1 + 1 := add_le_add hyc hcz
      _ = 2 := by norm_num
  have hnonneg : 0 ≤ 12 * (K / L ^ 2) := by positivity
  calc
    |(W y).re - (W z).re| ≤ 12 * (K / L ^ 2) * dist y z := hv y hy z hz
    _ ≤ 12 * (K / L ^ 2) * 2 :=
      mul_le_mul_of_nonneg_left hdiam hnonneg
    _ = 24 * (K / L ^ 2) := by ring

/- A negative radius is harmless. The center is used in the estimate
only after a point of the closed ball has been supplied. -/
private lemma chart_interval
    {L K r : ℝ} {c : E4} {W : E4 → Quat}
    (hK : 0 ≤ K) (hr : r ≤ 1)
    (hv : ∀ y ∈ Metric.closedBall c r, ∀ z ∈ Metric.closedBall c r,
      |(W y).re - (W z).re| ≤ 12 * (K / L ^ 2) * dist y z)
    {z : E4} (hz : z ∈ Metric.closedBall c r) :
    (W z).re ∈ Icc ((W c).re - 24 * (K / L ^ 2))
      ((W c).re + 24 * (K / L ^ 2)) := by
  have hdist : dist z c ≤ r := Metric.mem_closedBall.mp hz
  have hr0 : 0 ≤ r := dist_nonneg.trans hdist
  have hc : c ∈ Metric.closedBall c r := Metric.mem_closedBall_self hr0
  have habs := oscillation_on_chart hK hr hv hz hc
  obtain ⟨hl, hu⟩ := abs_le.mp habs
  constructor
  · calc
      (W c).re - 24 * (K / L ^ 2)
          = (W c).re + -(24 * (K / L ^ 2)) := sub_eq_add_neg _ _
      _ ≤ (W c).re + ((W z).re - (W c).re) := add_le_add le_rfl hl
      _ = (W z).re := by ring
  · calc
      (W z).re = (W c).re + ((W z).re - (W c).re) := by ring
      _ ≤ (W c).re + 24 * (K / L ^ 2) := add_le_add le_rfl hu

private lemma length_one_interval (a d : ℝ) (hd : 0 ≤ d) :
    volume.real (Icc (a - d) (a + d)) = 2 * d := by
  have hle : a - d ≤ a + d := by linarith
  rw [Real.volume_real_Icc_of_le hle]
  ring

private lemma length_of_cover
    {m : ℕ} (a : Fin m → ℝ) {d : ℝ} (hd : 0 ≤ d) :
    volume.real (⋃ i, Icc (a i - d) (a i + d)) ≤ (m : ℝ) * (2 * d) := by
  calc
    volume.real (⋃ i, Icc (a i - d) (a i + d))
        ≤ ∑ i, volume.real (Icc (a i - d) (a i + d)) :=
      measureReal_iUnion_fintype_le (fun i => Icc (a i - d) (a i + d))
    _ = ∑ _i : Fin m, 2 * d :=
      Finset.sum_congr rfl fun i _ => length_one_interval (a i) d hd
    _ = (m : ℝ) * (2 * d) := by simp

private lemma cover_misses_interval
    {m : ℕ} (a : Fin m → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hsmall : (m : ℝ) * (2 * d) < 1 / 4) :
    ¬ Icc (-(1 / 8 : ℝ)) (1 / 8) ⊆ ⋃ i, Icc (a i - d) (a i + d) := by
  intro hsub
  have hc : IsCompact (⋃ i, Icc (a i - d) (a i + d)) :=
    isCompact_iUnion fun _ => isCompact_Icc
  have hlen : volume.real (Icc (-(1 / 8 : ℝ)) (1 / 8)) = 1 / 4 := by
    rw [Real.volume_real_Icc_of_le (by norm_num : -(1 / 8 : ℝ) ≤ 1 / 8)]
    norm_num
  apply (not_le.mpr hsmall)
  calc
    (1 / 4 : ℝ) = volume.real (Icc (-(1 / 8 : ℝ)) (1 / 8)) := hlen.symm
    _ ≤ volume.real (⋃ i, Icc (a i - d) (a i + d)) :=
      measureReal_mono hsub hc.measure_lt_top.ne
    _ ≤ (m : ℝ) * (2 * d) := length_of_cover a hd

private lemma ramp_length_budget
    {m : ℕ} {K L : ℝ} (hL : 0 < L)
    (hsmall : 48 * (m : ℝ) * K < L ^ 2 / 4) :
    (m : ℝ) * (2 * (24 * (K / L ^ 2))) < 1 / 4 := by
  calc
    (m : ℝ) * (2 * (24 * (K / L ^ 2))) =
        (48 * (m : ℝ) * K) / L ^ 2 := by ring
    _ < 1 / 4 := by
      rw [div_lt_iff₀ (pow_pos hL 2)]
      linarith

/- Two failures give ordered witnesses in Y itself. Their lifts need
neither belong to the same chart nor have a continuous selection. -/
private lemma central_interval_in_image
    {X : Type u} [TopologicalSpace X] {Y : Set X} {f : X → ℝ}
    (hY : IsPreconnected Y) (hf : ContinuousOn f Y)
    (hl : ¬ ∀ y ∈ Y, -(1 / 8 : ℝ) ≤ f y)
    (hu : ¬ ∀ y ∈ Y, f y ≤ 1 / 8) :
    Icc (-(1 / 8 : ℝ)) (1 / 8) ⊆ f '' Y := by
  push Not at hl hu
  obtain ⟨x, hx, hx'⟩ := hl
  obtain ⟨y, hy, hy'⟩ := hu
  exact (Icc_subset_Icc hx'.le hy'.le).trans
    (hY.intermediate_value hx hy hf)

private lemma sign_from_cover
    {X : Type u} [TopologicalSpace X] {Y : Set X} {w : X → Quat}
    (hY : IsPreconnected Y) (hf : ContinuousOn (fun y => (w y).re) Y)
    {m : ℕ} (a : Fin m → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hsmall : (m : ℝ) * (2 * d) < 1 / 4)
    (hcover : (fun y => (w y).re) '' Y ⊆ ⋃ i, Icc (a i - d) (a i + d)) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ y ∈ Y, -(1 / 8 : ℝ) ≤ (ε • w y).re := by
  by_cases hl : ∀ y ∈ Y, -(1 / 8 : ℝ) ≤ (w y).re
  · refine ⟨1, Or.inl rfl, ?_⟩
    intro y hy
    rw [one_smul]
    exact hl y hy
  have hu : ∀ y ∈ Y, (w y).re ≤ 1 / 8 := by
    by_contra hbad
    have hcentral := central_interval_in_image hY hf hl hbad
    exact cover_misses_interval a hd hsmall (hcentral.trans hcover)
  refine ⟨-1, Or.inr rfl, ?_⟩
  intro y hy
  rw [Quaternion.re_smul, smul_eq_mul, neg_one_mul]
  exact neg_le_neg (hu y hy)

/-- The finite family controls the real coordinate on the entire end.
The sign is chosen before any interpolation parameter is specified. -/
theorem the_last_connected_end_selects_one_real_quaternion_sign :
    ∀ (X : Type u) [TopologicalSpace X] (Y : Set X) (w : X → Quat),
    IsPreconnected Y → ContinuousOn (fun y => (w y).re) Y →
    ∀ (L K : ℝ), 0 < L → 0 ≤ K →
    ∀ (m : ℕ), 48 * (m : ℝ) * K < L ^ 2 / 4 →
    ∀ (c : Fin m → E4) (ρ : Fin m → ℝ) (O : Fin m → Set E4)
      (W : Fin m → E4 → Quat) (B T A : Fin m → Fin 4 → E4 → Quat),
    (∀ i, IsOpen (O i) ∧ ρ i ≤ 1 ∧
      Metric.closedBall (c i) (ρ i) ⊆ O i ∧ ContDiffOn ℝ 1 (W i) (O i)) →
    (∀ i, ∀ z ∈ Metric.closedBall (c i) (ρ i), ‖W i z‖ ≤ 2 ∧
      ∀ j, ‖(L ^ 2) • T i j z‖ ≤ K ∧ ‖(L ^ 2) • A i j z‖ ≤ K ∧
        fderiv ℝ (W i) z (EuclideanSpace.single j (1 : ℝ)) =
          T i j z - B i j z * W i z + W i z * (B i j z + A i j z)) →
    (∀ y ∈ Y, ∃ i, ∃ z ∈ Metric.closedBall (c i) (ρ i),
      (w y).re = (W i z).re) →
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ y ∈ Y, -(1 / 8 : ℝ) ≤ (ε • w y).re := by
  intro X _inst Y w hY hf L K hL hK m hsmall c ρ O W B T A hreg hrows hlift
  let a : Fin m → ℝ := fun i => (W i (c i)).re
  let d := 24 * (K / L ^ 2)
  have hd : 0 ≤ d := by
    dsimp only [d]
    positivity
  have hbudget : (m : ℝ) * (2 * d) < 1 / 4 :=
    ramp_length_budget hL hsmall
  have hlocal (i : Fin m) :
      ∀ z ∈ Metric.closedBall (c i) (ρ i),
        (W i z).re ∈ Icc (a i - d) (a i + d) := by
    obtain ⟨ho, hr, hsub, hc⟩ := hreg i
    have hv := variation_on_chart hL ho hsub hc (hrows i)
    intro z hz
    exact chart_interval hK hr hv hz
  apply sign_from_cover hY hf a hd hbudget
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨i, z, hz, heq⟩ := hlift y hy
  apply mem_iUnion.mpr
  refine ⟨i, ?_⟩
  change (w y).re ∈ Icc (a i - d) (a i + d)
  rw [heq]
  exact hlocal i z hz

private theorem checkedExpected :
  ∀ (X : Type u) [TopologicalSpace X] (Y : Set X) (w : X → Quat),
    IsPreconnected Y → ContinuousOn (fun y => (w y).re) Y →
    ∀ (L K : ℝ), 0 < L → 0 ≤ K →
    ∀ (m : ℕ), 48 * (m : ℝ) * K < L ^ 2 / 4 →
    ∀ (c : Fin m → E4) (ρ : Fin m → ℝ) (O : Fin m → Set E4)
      (W : Fin m → E4 → Quat) (B T A : Fin m → Fin 4 → E4 → Quat),
    (∀ i, IsOpen (O i) ∧ ρ i ≤ 1 ∧
      Metric.closedBall (c i) (ρ i) ⊆ O i ∧ ContDiffOn ℝ 1 (W i) (O i)) →
    (∀ i, ∀ z ∈ Metric.closedBall (c i) (ρ i), ‖W i z‖ ≤ 2 ∧
      ∀ j, ‖(L ^ 2) • T i j z‖ ≤ K ∧ ‖(L ^ 2) • A i j z‖ ≤ K ∧
        fderiv ℝ (W i) z (EuclideanSpace.single j (1 : ℝ)) =
          T i j z - B i j z * W i z + W i z * (B i j z + A i j z)) →
    (∀ y ∈ Y, ∃ i, ∃ z ∈ Metric.closedBall (c i) (ρ i),
      (w y).re = (W i z).re) →
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ y ∈ Y, -(1 / 8 : ℝ) ≤ (ε • w y).re := the_last_connected_end_selects_one_real_quaternion_sign.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheLastConnectedEndSelectsOneRealQuaternionSign
