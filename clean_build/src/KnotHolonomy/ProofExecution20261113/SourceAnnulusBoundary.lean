import KnotHolonomy.FullContracts20261013.Completion
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.InnerProductSpace.Continuous

/- In-progress implementation; unregistered and unverified. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
run_cmd do let err ← IO.getStderr; err.putStrLn "B70:BEGIN:NOT_PASS"; err.flush
namespace KnotHolonomy.ProofExecution20261113.SourceAnnulusBoundary

run_cmd do let err ← IO.getStderr; err.putStrLn "B70:ARITH:NOT_PASS"; err.flush
private def root (b n : ℝ) : ℝ := -b + Real.sqrt (b ^ 2 + 1 - n ^ 2)

private theorem root_spec (b n : ℝ) (hn : 0 ≤ n) (hn1 : n < 1) :
    0 < root b n ∧ (root b n) ^ 2 + 2 * b * root b n + n ^ 2 = 1 ∧
      0 < root b n + b := by
  have hd : 0 < b ^ 2 + 1 - n ^ 2 := by nlinarith [sq_nonneg b]
  have hs : 0 < Real.sqrt (b ^ 2 + 1 - n ^ 2) := Real.sqrt_pos.2 hd
  have hs2 := Real.sq_sqrt hd.le
  have hn2 : n ^ 2 < 1 := by nlinarith
  have hroot : 0 < -b + Real.sqrt (b ^ 2 + 1 - n ^ 2) := by
    by_contra h
    have hprod : 0 ≤ (b - Real.sqrt (b ^ 2 + 1 - n ^ 2)) *
        (b + Real.sqrt (b ^ 2 + 1 - n ^ 2)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  constructor
  · exact hroot
  constructor
  · dsimp [root]; nlinarith
  · dsimp [root]; linarith

private theorem le_root_of_quadratic (b n s : ℝ) (hn : 0 ≤ n) (hn1 : n < 1)
    (hs : 0 ≤ s) (hq : s ^ 2 + 2 * b * s + n ^ 2 ≤ 1) :
    s ≤ root b n := by
  obtain ⟨hr, hrq, hrb⟩ := root_spec b n hn hn1
  by_contra hnle
  have hsr : 0 < s - root b n := by linarith
  have hsum : 0 < s + root b n + 2 * b := by linarith
  have hprod := mul_pos hsr hsum
  nlinarith

private theorem eq_root_of_quadratic (b n s : ℝ) (hn : 0 ≤ n) (hn1 : n < 1)
    (hs : 0 ≤ s) (hq : s ^ 2 + 2 * b * s + n ^ 2 = 1) :
    s = root b n := by
  obtain ⟨hr, hrq, hrb⟩ := root_spec b n hn hn1
  have hle := le_root_of_quadratic b n s hn hn1 hs hq.le
  by_contra hne
  have hdiff : 0 < root b n - s := sub_pos.mpr (lt_of_le_of_ne hle hne)
  have hr2b : 0 < root b n + 2 * b := by
    by_contra h
    have hp := mul_nonpos_of_nonneg_of_nonpos hr.le (show root b n + 2 * b ≤ 0 by linarith)
    have hn2 : n ^ 2 < 1 := by nlinarith
    nlinarith
  have hsum : 0 < s + root b n + 2 * b := by linarith
  have hprod := mul_pos hdiff hsum
  nlinarith

open scoped RealInnerProductSpace
open KnotHolonomy.Dots.SharedGeometry

private theorem radial_norm_sq (a v : E2) (s : ℝ) (hv : ‖v‖ = 1) :
    ‖a + s • v‖ ^ 2 = ‖a‖ ^ 2 + 2 * (inner ℝ a v) * s + s ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hv]
  simp only [mul_one, sq_abs]
  ring

private def radius (a v : E2) : ℝ := root (inner ℝ a v) ‖a‖

private theorem radius_pos (a v : E2) (ha : ‖a‖ < 1) : 0 < radius a v :=
  (root_spec _ _ (norm_nonneg a) ha).1

private theorem radius_boundary (a v : E2) (ha : ‖a‖ < 1) (hv : ‖v‖ = 1) :
    ‖a + radius a v • v‖ = 1 := by
  have hquad := (root_spec (inner ℝ a v) ‖a‖ (norm_nonneg a) ha).2.1
  have hn := radial_norm_sq a v (radius a v) hv
  dsimp [radius] at hn
  have hnonneg := norm_nonneg (a + radius a v • v)
  dsimp [radius] at hnonneg ⊢
  nlinarith

private theorem radius_upper (a v : E2) (ha : ‖a‖ < 1) (hv : ‖v‖ = 1)
    (s : ℝ) (hs : 0 ≤ s) (hball : ‖a + s • v‖ ≤ 1) : s ≤ radius a v := by
  apply le_root_of_quadratic _ _ _ (norm_nonneg a) ha hs
  have hsq := radial_norm_sq a v s hv
  have hnonneg := norm_nonneg (a + s • v)
  nlinarith

private theorem radius_unique (a v : E2) (ha : ‖a‖ < 1) (hv : ‖v‖ = 1)
    (s : ℝ) (hs : 0 ≤ s) (hball : ‖a + s • v‖ = 1) : s = radius a v := by
  apply eq_root_of_quadratic _ _ _ (norm_nonneg a) ha hs
  have hsq := radial_norm_sq a v s hv
  nlinarith
private theorem radius_lower (a v : E2) (ha : ‖a‖ < 1) (hv : ‖v‖ = 1) :
    1 - ‖a‖ ≤ radius a v := by
  have hr := radius_pos a v ha
  have hb := radius_boundary a v ha hv
  have ht := norm_add_le a (radius a v • v)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hv, mul_one, hb] at ht
  linarith

private theorem segment_in_ball (a v : E2) (ha : ‖a‖ < 1) (hv : ‖v‖ = 1)
    (s : ℝ) (hs : 0 ≤ s) (hupper : s ≤ radius a v) : ‖a + s • v‖ ≤ 1 := by
  have hr := radius_pos a v ha
  have hb := radius_boundary a v ha hv
  have ha' : a ∈ Metric.closedBall (0 : E2) 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using ha.le
  have hb' : a + radius a v • v ∈ Metric.closedBall (0 : E2) 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hb.le
  have ht : s / radius a v ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs hr.le, (div_le_one hr).2 hupper⟩
  have hmem := (convex_closedBall (0 : E2) 1).add_smul_sub_mem ha' hb' ht
  have heq : a + (s / radius a v) • ((a + radius a v • v) - a) = a + s • v := by
    rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ s (ne_of_gt hr)]
  rw [heq] at hmem
  simpa [Metric.mem_closedBall, dist_zero_right] using hmem
private theorem continuous_radius : Continuous (fun av : E2 × E2 => radius av.1 av.2) := by
  unfold radius root
  exact (continuous_inner.comp (continuous_fst.prodMk continuous_snd)).neg.add
    (Real.continuous_sqrt.comp
      (((continuous_inner.comp (continuous_fst.prodMk continuous_snd)).pow 2).add
        continuous_const |>.sub ((continuous_norm.comp continuous_fst).pow 2)))
private def unitDir (x : E2) : E2 := ‖x‖⁻¹ • x

private theorem unitDir_norm (x : E2) (hx : x ≠ 0) : ‖unitDir x‖ = 1 := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  simp [unitDir, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x), hn]

private theorem norm_smul_unitDir (x : E2) (hx : x ≠ 0) : ‖x‖ • unitDir x = x := by
  simp [unitDir, smul_smul, norm_ne_zero_iff.mpr hx]

private theorem unitDir_smul (x : E2) (c : ℝ) (hx : x ≠ 0) (hc : 0 < c) :
    unitDir (c • x) = unitDir x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  simp [unitDir, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_inv_rev,
    smul_smul, ne_of_gt hc, hn]
open Set Function Manifold
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open scoped Topology ContDiff Manifold

private def direction (p : E2) (z : Circle) (t : ℝ) : E2 :=
  unitDir (circlePoint z - t • p)

private def distanceAlong (p : E2) (r : ℝ) (z : Circle) (t : ℝ) : ℝ :=
  r + t * (radius p (direction p z t) - r)

private def sourceVector (p : E2) (r : ℝ) (z : Circle) (t : ℝ) : E2 :=
  p + distanceAlong p r z t • direction p z t

private theorem scaled_center_lt_one (p : E2) (hp : ‖p‖ < 1) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖t • p‖ < 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  have h := mul_nonneg (sub_nonneg.mpr ht.2) (norm_nonneg p)
  nlinarith

private theorem circle_sub_center_ne (p : E2) (hp : ‖p‖ < 1) (z : Circle) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : circlePoint z - t • p ≠ 0 := by
  intro hz
  have heq : circlePoint z = t • p := sub_eq_zero.mp hz
  have hn := congrArg norm heq
  rw [circlePoint_norm] at hn
  have := scaled_center_lt_one p hp t ht
  linarith

private theorem direction_norm (p : E2) (hp : ‖p‖ < 1) (z : Circle) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖direction p z t‖ = 1 :=
  unitDir_norm _ (circle_sub_center_ne p hp z t ht)

private theorem radius_gt_inner (p : E2) (r : ℝ) (v : E2) (hr : 0 < r)
    (hmargin : ‖p‖ + r < 1) (hv : ‖v‖ = 1) : r < radius p v := by
  have hp : ‖p‖ < 1 := by linarith [norm_nonneg p]
  have hl := radius_lower p v hp hv
  linarith

private theorem distance_bounds (p : E2) (r : ℝ) (z : Circle) (t : ℝ)
    (hr : 0 < r) (hmargin : ‖p‖ + r < 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    r ≤ distanceAlong p r z t ∧ distanceAlong p r z t ≤ radius p (direction p z t) := by
  have hp : ‖p‖ < 1 := by linarith [norm_nonneg p]
  have hv := direction_norm p hp z t ht
  have hR := radius_gt_inner p r _ hr hmargin hv
  have hprod := mul_nonneg ht.1 (show 0 ≤ radius p (direction p z t) - r by linarith)
  have hprod' := mul_nonneg (sub_nonneg.mpr ht.2)
    (show 0 ≤ radius p (direction p z t) - r by linarith)
  dsimp [distanceAlong]
  constructor <;> nlinarith

private theorem sourceVector_mem (p : E2) (r : ℝ) (z : Circle) (t : ℝ)
    (hr : 0 < r) (hmargin : ‖p‖ + r < 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    sourceVector p r z t ∈ puncturedDomain p r := by
  have hp : ‖p‖ < 1 := by linarith [norm_nonneg p]
  have hv := direction_norm p hp z t ht
  obtain ⟨hl, hu⟩ := distance_bounds p r z t hr hmargin ht
  have hs : 0 ≤ distanceAlong p r z t := by linarith
  have hball := segment_in_ball p (direction p z t) hp hv _ hs hu
  have hdist : ‖sourceVector p r z t - p‖ = distanceAlong p r z t := by
    simp [sourceVector, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, hv]
  constructor
  · simpa [closedD2, Metric.mem_closedBall, dist_zero_right, sourceVector] using hball
  · intro hm
    have hm' : ‖sourceVector p r z t - p‖ < r := by
      simpa [Metric.mem_ball, dist_eq_norm] using hm
    linarith
run_cmd do let err ← IO.getStderr; err.putStrLn "B70:BIJECTION:NOT_PASS"; err.flush

private def pointDistance (p q : E2) : ℝ := ‖q - p‖
private def pointDirection (p q : E2) : E2 := unitDir (q - p)
private def pointTime (p : E2) (r : ℝ) (q : E2) : ℝ :=
  (pointDistance p q - r) / (radius p (pointDirection p q) - r)
private def pointCircleVector (p : E2) (r : ℝ) (q : E2) : E2 :=
  pointTime p r q • p + radius (pointTime p r q • p) (pointDirection p q) • pointDirection p q

private theorem pointDistance_lower (p : E2) (r : ℝ) (q : puncturedDomain p r) :
    r ≤ pointDistance p q := by
  have hn := q.property.2
  have hn' : ¬ ‖(q : E2) - p‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hn
  exact le_of_not_gt hn'

private theorem point_norm_le (p : E2) (r : ℝ) (q : puncturedDomain p r) : ‖(q : E2)‖ ≤ 1 := by
  simpa [closedD2, Metric.mem_closedBall, dist_zero_right] using q.property.1

private theorem point_ne_center (p : E2) (r : ℝ) (q : puncturedDomain p r) (hr : 0 < r) :
    (q : E2) - p ≠ 0 := by
  have hl := pointDistance_lower p r q
  intro h
  simp [pointDistance, h] at hl
  linarith

private theorem pointDirection_norm (p : E2) (r : ℝ) (q : puncturedDomain p r) (hr : 0 < r) :
    ‖pointDirection p q‖ = 1 := unitDir_norm _ (point_ne_center p r q hr)

private theorem point_reconstruct (p : E2) (r : ℝ) (q : puncturedDomain p r) (hr : 0 < r) :
    p + pointDistance p q • pointDirection p q = (q : E2) := by
  dsimp [pointDistance, pointDirection]
  rw [norm_smul_unitDir _ (point_ne_center p r q hr)]
  abel

private theorem pointDistance_upper (p : E2) (r : ℝ) (q : puncturedDomain p r)
    (hr : 0 < r) (hmargin : ‖p‖ + r < 1) :
    pointDistance p q ≤ radius p (pointDirection p q) := by
  have hp : ‖p‖ < 1 := by linarith [norm_nonneg p]
  apply radius_upper p (pointDirection p q) hp (pointDirection_norm p r q hr)
    (pointDistance p q) (norm_nonneg _)
  rw [point_reconstruct p r q hr]
  exact point_norm_le p r q

private theorem pointTime_mem (p : E2) (r : ℝ) (q : puncturedDomain p r)
    (hr : 0 < r) (hmargin : ‖p‖ + r < 1) : pointTime p r q ∈ Set.Icc (0 : ℝ) 1 := by
  have hR := radius_gt_inner p r (pointDirection p q) hr hmargin (pointDirection_norm p r q hr)
  have hd := pointDistance_lower p r q
  have hu := pointDistance_upper p r q hr hmargin
  dsimp [pointTime]
  exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

private theorem pointCircleVector_norm (p : E2) (r : ℝ) (q : puncturedDomain p r)
    (hr : 0 < r) (hmargin : ‖p‖ + r < 1) : ‖pointCircleVector p r q‖ = 1 := by
  have hp : ‖p‖ < 1 := by linarith [norm_nonneg p]
  have ht := pointTime_mem p r q hr hmargin
  have htp := scaled_center_lt_one p hp (pointTime p r q) ht
  exact radius_boundary _ _ htp (pointDirection_norm p r q hr)

private def circleOfVector (x : E2) (hx : ‖x‖ = 1) : Circle :=
  ⟨Complex.orthonormalBasisOneI.repr.symm x, mem_sphere_zero_iff_norm.mpr (by
    simpa using (Complex.orthonormalBasisOneI.repr.symm.norm_map x).trans hx)⟩

private theorem circlePoint_circleOfVector (x : E2) (hx : ‖x‖ = 1) :
    circlePoint (circleOfVector x hx) = x := by
  exact Complex.orthonormalBasisOneI.repr.apply_symm_apply x

private def inversePoint (p : E2) (r : ℝ) (hr : 0 < r) (hmargin : ‖p‖ + r < 1)
    (q : puncturedDomain p r) : Circle × Completion.ClosedAnnulusTime :=
  (circleOfVector (pointCircleVector p r q) (pointCircleVector_norm p r q hr hmargin),
    ⟨pointTime p r q, pointTime_mem p r q hr hmargin⟩)

private def forwardPoint (p : E2) (r : ℝ) (hr : 0 < r) (hmargin : ‖p‖ + r < 1)
    (zt : Circle × Completion.ClosedAnnulusTime) : puncturedDomain p r :=
  ⟨sourceVector p r zt.1 zt.2, sourceVector_mem p r zt.1 zt.2 hr hmargin zt.2.property⟩
private theorem forward_distance (p : E2) (r : ℝ) (hr : 0 < r) (hmargin : ‖p‖ + r < 1)
    (zt : Circle × Completion.ClosedAnnulusTime) :
    pointDistance p (forwardPoint p r hr hmargin zt) = distanceAlong p r zt.1 zt.2 := by
  have hp : ‖p‖ < 1 := by linarith [norm_nonneg p]
  have hv := direction_norm p hp zt.1 zt.2 zt.2.property
  have hd := (distance_bounds p r zt.1 zt.2 hr hmargin zt.2.property).1
  have hs : 0 ≤ distanceAlong p r zt.1 zt.2 := by linarith
  simp [pointDistance, forwardPoint, sourceVector, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hs, hv]

private theorem forward_direction (p : E2) (r : ℝ) (hr : 0 < r) (hmargin : ‖p‖ + r < 1)
    (zt : Circle × Completion.ClosedAnnulusTime) :
    pointDirection p (forwardPoint p r hr hmargin zt) = direction p zt.1 zt.2 := by
  have hp : ‖p‖ < 1 := by linarith [norm_nonneg p]
  have hv := direction_norm p hp zt.1 zt.2 zt.2.property
  have hvne : direction p zt.1 zt.2 ≠ 0 := by
    intro h
    simp [h] at hv
  have hd := (distance_bounds p r zt.1 zt.2 hr hmargin zt.2.property).1
  have hs : 0 < distanceAlong p r zt.1 zt.2 := by linarith
  simp only [pointDirection, forwardPoint, sourceVector, add_sub_cancel_left]
  rw [unitDir_smul _ _ hvne hs]
  simp [unitDir, hv]

private theorem forward_time (p : E2) (r : ℝ) (hr : 0 < r) (hmargin : ‖p‖ + r < 1)
    (zt : Circle × Completion.ClosedAnnulusTime) :
    pointTime p r (forwardPoint p r hr hmargin zt) = zt.2 := by
  have hp : ‖p‖ < 1 := by linarith [norm_nonneg p]
  have hv := direction_norm p hp zt.1 zt.2 zt.2.property
  have hR := radius_gt_inner p r _ hr hmargin hv
  dsimp [pointTime]
  rw [forward_distance, forward_direction]
  dsimp [distanceAlong]
  field_simp [ne_of_gt (sub_pos.mpr hR)]
  <;> ring

private theorem direction_circle_reconstruct (p : E2) (z : Circle) (t : ℝ)
    (hp : ‖p‖ < 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t • p + radius (t • p) (direction p z t) • direction p z t = circlePoint z := by
  have hne := circle_sub_center_ne p hp z t ht
  have hv := direction_norm p hp z t ht
  have htp := scaled_center_lt_one p hp t ht
  have hnorm : 0 ≤ ‖circlePoint z - t • p‖ := norm_nonneg _
  have hrecon : t • p + ‖circlePoint z - t • p‖ • direction p z t = circlePoint z := by
    dsimp [direction]
    rw [norm_smul_unitDir _ hne]
    abel
  have hbound : ‖t • p + ‖circlePoint z - t • p‖ • direction p z t‖ = 1 := by
    rw [hrecon, circlePoint_norm]
  have heq := radius_unique (t • p) (direction p z t) htp hv _ hnorm hbound
  rw [← heq]
  exact hrecon

private theorem inverse_forward (p : E2) (r : ℝ) (hr : 0 < r) (hmargin : ‖p‖ + r < 1)
    (zt : Circle × Completion.ClosedAnnulusTime) :
    inversePoint p r hr hmargin (forwardPoint p r hr hmargin zt) = zt := by
  have hp : ‖p‖ < 1 := by linarith [norm_nonneg p]
  apply Prod.ext
  · apply KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_injective
    change circlePoint (inversePoint p r hr hmargin (forwardPoint p r hr hmargin zt)).1 = circlePoint zt.1
    dsimp only [inversePoint]
    rw [circlePoint_circleOfVector]
    dsimp [pointCircleVector]
    rw [forward_time, forward_direction]
    exact direction_circle_reconstruct p zt.1 zt.2 hp zt.2.property
  · apply Subtype.ext
    exact forward_time p r hr hmargin zt
private theorem inverse_direction (p : E2) (r : ℝ) (hr : 0 < r) (hmargin : ‖p‖ + r < 1)
    (q : puncturedDomain p r) :
    direction p (inversePoint p r hr hmargin q).1 (inversePoint p r hr hmargin q).2 =
      pointDirection p q := by
  have hp : ‖p‖ < 1 := by linarith [norm_nonneg p]
  have ht := pointTime_mem p r q hr hmargin
  have htp := scaled_center_lt_one p hp (pointTime p r q) ht
  have hv := pointDirection_norm p r q hr
  have hvne : pointDirection p q ≠ 0 := by
    intro h
    simp [h] at hv
  have hR := radius_pos (pointTime p r q • p) (pointDirection p q) htp
  dsimp [direction, inversePoint]
  rw [circlePoint_circleOfVector]
  dsimp [pointCircleVector]
  rw [add_sub_cancel_left]
  rw [unitDir_smul _ _ hvne hR]
  simp [unitDir, hv]

private theorem inverse_distance (p : E2) (r : ℝ) (hr : 0 < r) (hmargin : ‖p‖ + r < 1)
    (q : puncturedDomain p r) :
    distanceAlong p r (inversePoint p r hr hmargin q).1 (inversePoint p r hr hmargin q).2 =
      pointDistance p q := by
  have hR := radius_gt_inner p r (pointDirection p q) hr hmargin (pointDirection_norm p r q hr)
  dsimp [distanceAlong]
  rw [inverse_direction]
  change r + pointTime p r q * (radius p (pointDirection p q) - r) = pointDistance p q
  dsimp [pointTime]
  field_simp [ne_of_gt (sub_pos.mpr hR)]
  <;> ring

private theorem forward_inverse (p : E2) (r : ℝ) (hr : 0 < r) (hmargin : ‖p‖ + r < 1)
    (q : puncturedDomain p r) :
    forwardPoint p r hr hmargin (inversePoint p r hr hmargin q) = q := by
  apply Subtype.ext
  change sourceVector p r _ _ = (q : E2)
  dsimp [sourceVector]
  rw [inverse_distance, inverse_direction]
  exact point_reconstruct p r q hr
run_cmd do let err ← IO.getStderr; err.putStrLn "B70:CONTINUITY:NOT_PASS"; err.flush

private theorem continuous_forward (p : E2) (r : ℝ) (hr : 0 < r) (hmargin : ‖p‖ + r < 1) :
    Continuous (forwardPoint p r hr hmargin) := by
  have hp : ‖p‖ < 1 := by linarith [norm_nonneg p]
  have cz : Continuous (fun zt : Circle × Completion.ClosedAnnulusTime => circlePoint zt.1) :=
    KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_contMDiff.continuous.comp continuous_fst
  have ct : Continuous (fun zt : Circle × Completion.ClosedAnnulusTime => (zt.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have cw : Continuous (fun zt : Circle × Completion.ClosedAnnulusTime =>
      circlePoint zt.1 - (zt.2 : ℝ) • p) := cz.sub (ct.smul continuous_const)
  have cd : Continuous (fun zt : Circle × Completion.ClosedAnnulusTime => direction p zt.1 zt.2) := by
    rw [continuous_iff_continuousAt]
    intro zt
    have hn : ‖circlePoint zt.1 - (zt.2 : ℝ) • p‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (circle_sub_center_ne p hp zt.1 zt.2 zt.2.property)
    exact (cw.continuousAt.norm.inv₀ hn).smul cw.continuousAt
  have cR : Continuous (fun zt : Circle × Completion.ClosedAnnulusTime =>
      radius p (direction p zt.1 zt.2)) := continuous_radius.comp ((continuous_const : Continuous (fun _ : Circle × Completion.ClosedAnnulusTime => p)).prodMk cd)
  have cs : Continuous (fun zt : Circle × Completion.ClosedAnnulusTime =>
      distanceAlong p r zt.1 zt.2) :=
    continuous_const.add (ct.mul (cR.sub continuous_const))
  apply Continuous.subtype_mk
  exact continuous_const.add (cs.smul cd)

private def annulusEquiv (p : E2) (r : ℝ) (hr : 0 < r) (hmargin : ‖p‖ + r < 1) :
    Circle × Completion.ClosedAnnulusTime ≃ puncturedDomain p r where
  toFun := forwardPoint p r hr hmargin
  invFun := inversePoint p r hr hmargin
  left_inv := inverse_forward p r hr hmargin
  right_inv := forward_inverse p r hr hmargin

private def annulusHomeomorph (p : E2) (r : ℝ) (hr : 0 < r) (hmargin : ‖p‖ + r < 1) :
    Circle × Completion.ClosedAnnulusTime ≃ₜ puncturedDomain p r :=
  (show Continuous (annulusEquiv p r hr hmargin) from continuous_forward p r hr hmargin).homeoOfEquivCompactToT2

private theorem sourceVector_zero (p : E2) (r : ℝ) (z : Circle) :
    sourceVector p r z 0 = innerSource p r z := by
  simp [sourceVector, distanceAlong, direction, unitDir, innerSource, circlePoint_norm]

private theorem sourceVector_one (p : E2) (r : ℝ) (z : Circle) (hp : ‖p‖ < 1) :
    sourceVector p r z 1 = circlePoint z := by
  have h := direction_circle_reconstruct p z 1 hp (by constructor <;> norm_num)
  simpa [sourceVector, distanceAlong] using h

private theorem forwardPoint_inner (p : E2) (r : ℝ) (hr : 0 < r) (hmargin : ‖p‖ + r < 1)
    (z : Circle) :
    (forwardPoint p r hr hmargin (z, Completion.closedAnnulusTimeZero) : E2) = innerSource p r z := by
  exact sourceVector_zero p r z

private theorem forwardPoint_outer (p : E2) (r : ℝ) (hr : 0 < r) (hmargin : ‖p‖ + r < 1)
    (z : Circle) :
    (forwardPoint p r hr hmargin (z, Completion.closedAnnulusTimeOne) : E2) = circlePoint z := by
  have hp : ‖p‖ < 1 := by linarith [norm_nonneg p]
  exact sourceVector_one p r z hp

run_cmd do let err ← IO.getStderr; err.putStrLn "B70:WHOLE:NOT_PASS"; err.flush

theorem sourceAnnulusGoal : Completion.SourceAnnulusGoal := by
  intro K d
  let p := (punctureGeometry d).center
  let r := (punctureGeometry d).radius
  have hr : 0 < r := (punctureGeometry d).radius_pos
  have hmargin : ‖p‖ + r < 1 := (punctureGeometry d).margin
  let h := annulusHomeomorph p r hr hmargin
  refine ⟨h.symm, ?_, ?_⟩
  · intro z
    have heq : h (z, Completion.closedAnnulusTimeOne) = outerSourceCircle d z := by
      apply Subtype.ext
      exact forwardPoint_outer p r hr hmargin z
    rw [← heq, Homeomorph.symm_apply_apply]
  · intro z
    have heq : h (z, Completion.closedAnnulusTimeZero) = innerSourceCircle d z := by
      apply Subtype.ext
      exact forwardPoint_inner p r hr hmargin z
    rw [← heq, Homeomorph.symm_apply_apply]

def actualSourceAnnulus (K : Representative) (d : ImmersedDisk K) :
    PuncturedSource d ≃ₜ (Circle × Completion.ClosedAnnulusTime) :=
  Classical.choose (sourceAnnulusGoal K d)

theorem actualSourceAnnulus_full_value : actualSourceAnnulus = fun (K : Representative) (d : ImmersedDisk K) => Classical.choose (sourceAnnulusGoal K d) := by
  rfl

theorem actualSourceAnnulus_boundary : ∀ (K : Representative) (d : ImmersedDisk K), (∀ z : Circle, actualSourceAnnulus K d (outerSourceCircle d z) = (z, Completion.closedAnnulusTimeOne)) ∧ (∀ z : Circle, actualSourceAnnulus K d (innerSourceCircle d z) = (z, Completion.closedAnnulusTimeZero)) := by
  intro K d
  exact Classical.choose_spec (sourceAnnulusGoal K d)

run_cmd do let err ← IO.getStderr; err.putStrLn "B70:SOURCE_EOF:NOT_PASS"; err.flush
end KnotHolonomy.ProofExecution20261113.SourceAnnulusBoundary

















