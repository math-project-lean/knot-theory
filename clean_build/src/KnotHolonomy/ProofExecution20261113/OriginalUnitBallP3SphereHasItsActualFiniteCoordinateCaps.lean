import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereTraceHasItsActualChordCapKernel
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
open Set Function Metric
open scoped InnerProductSpace BigOperators ContDiff Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1500000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereHasItsActualFiniteCoordinateCaps

private abbrev E4 := S4StereographicMetric.E4
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S := ↥(Metric.sphere (0 : E4) 1)

private abbrev angle (x y : S) : ℝ := Real.arccos (inner ℝ (x : E4) (y : E4))
private def sgn (s : Bool) : ℝ := if s then 1 else -1
private def cap (i : Fin 4) (s : Bool) : Set S := {x : S | 1 / 4 < sgn s * (x : E4) i}
private def domain : Set E3 := {z : E3 | ‖z‖ ^ 2 < 15 / 16}
private def project (i : Fin 4) (x : E4) : E3 := WithLp.toLp 2 (fun j : Fin 3 => x (i.succAbove j))
private def lift (i : Fin 4) (s : Bool) (z : E3) : E4 :=
  WithLp.toLp 2 (i.insertNth (sgn s * Real.sqrt (1 - ‖z‖ ^ 2)) (fun j : Fin 3 => z j))

private theorem sphere_norm (x : S) : ‖(x : E4)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp x.property

private theorem sgn_mul_sgn (s : Bool) : sgn s * sgn s = 1 := by
  cases s <;> norm_num [sgn]

private theorem sgn_abs (s : Bool) : |sgn s| = 1 := by
  cases s <;> norm_num [sgn]

private theorem sgn_square (s : Bool) (a : ℝ) : (sgn s * a) ^ 2 = a ^ 2 := by
  rw [mul_pow, pow_two (sgn s), sgn_mul_sgn, one_mul]

private theorem split_norm (i : Fin 4) (x : E4) :
    ‖x‖ ^ 2 = (x i) ^ 2 + ‖project i x‖ ^ 2 := by
  calc
    _ = ∑ j : Fin 4, (x j) ^ 2 := EuclideanSpace.real_norm_sq_eq _
    _ = (x i) ^ 2 + ∑ j : Fin 3, (x (i.succAbove j)) ^ 2 :=
      Fin.sum_univ_succAbove (fun j => (x j) ^ 2) i
    _ = _ := congrArg (fun q : ℝ => (x i) ^ 2 + q) (EuclideanSpace.real_norm_sq_eq (project i x)).symm

private theorem split_dist (i : Fin 4) (x y : E4) :
    dist x y ^ 2 = (x i - y i) ^ 2 + dist (project i x) (project i y) ^ 2 := by
  have hp : project i (x - y) = project i x - project i y := by
    apply WithLp.ofLp_injective 2
    funext j
    change (x - y) (i.succAbove j) = (project i x - project i y) j
    simp only [project, PiLp.sub_apply]
  rw [dist_eq_norm_sub x y, dist_eq_norm_sub (project i x) (project i y),
    split_norm i (x-y), hp, PiLp.sub_apply]

private theorem project_distance (i : Fin 4) (x y : E4) :
    dist (project i x) (project i y) ≤ dist x y :=
  (sq_le_sq₀ dist_nonneg dist_nonneg).mp (by
    rw [split_dist i x y]
    linarith only [sq_nonneg (x i - y i)])

private theorem coordinate_distance (i : Fin 4) (x y : E4) :
    |x i - y i| ≤ dist x y :=
  (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp (by
    rw [sq_abs, split_dist i x y]
    linarith only [sq_nonneg (dist (project i x) (project i y))])

private theorem cap_open (i : Fin 4) (s : Bool) : IsOpen (cap i s) := by
  exact isOpen_lt continuous_const
    (continuous_const.mul ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val))

private theorem lift_same (i : Fin 4) (s : Bool) (z : E3) :
    lift i s z i = sgn s * Real.sqrt (1 - ‖z‖ ^ 2) := by
  simp only [lift, PiLp.toLp_apply, Fin.insertNth_apply_same]

private theorem lift_other (i : Fin 4) (s : Bool) (z : E3) (j : Fin 3) :
    lift i s z (i.succAbove j) = z j := by
  simp only [lift, PiLp.toLp_apply, Fin.insertNth_apply_succAbove]

private theorem lift_smooth (i : Fin 4) (s : Bool) : ContDiffOn ℝ ∞ (lift i s) domain := by
  have hrad : ContDiff ℝ ∞ (fun z : E3 => 1 - ‖z‖ ^ 2) :=
    contDiff_const.sub (contDiff_norm_sq ℝ)
  have hroot : ContDiffOn ℝ ∞ (fun z : E3 => Real.sqrt (1 - ‖z‖ ^ 2)) domain := by
    apply hrad.contDiffOn.sqrt
    intro z hz
    change ‖z‖ ^ 2 < (15 : ℝ) / 16 at hz
    exact ne_of_gt (by linarith)
  apply contDiffOn_piLp'
  intro k
  rcases eq_or_ne k i with rfl | hk
  · have h : ContDiffOn ℝ ∞ (fun z : E3 => sgn s * Real.sqrt (1 - ‖z‖ ^ 2)) domain :=
      contDiffOn_const.mul hroot
    simpa only [lift_same] using h
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    have h : ContDiffOn ℝ ∞ (fun z : E3 => z j) domain := contDiffOn_piLp_apply 2
    simpa only [lift_other] using h

private theorem project_lift (i : Fin 4) (s : Bool) (z : E3) : project i (lift i s z) = z := by
  apply WithLp.ofLp_injective 2
  funext j
  exact lift_other i s z j

private theorem lift_on_domain (i : Fin 4) (s : Bool) (z : E3) (hz : z ∈ domain) :
    ‖lift i s z‖ = 1 ∧ project i (lift i s z) = z ∧ 1 / 4 < sgn s * lift i s z i := by
  have hz' : ‖z‖ ^ 2 < (15 : ℝ) / 16 := hz
  have hbase : 0 ≤ 1 - ‖z‖ ^ 2 := by linarith
  have hsq : Real.sqrt (1 - ‖z‖ ^ 2) ^ 2 = 1 - ‖z‖ ^ 2 := Real.sq_sqrt hbase
  have hnorm : ‖lift i s z‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [split_norm i, lift_same, project_lift, sgn_square, hsq]
    ring
  refine ⟨hnorm, project_lift i s z, ?_⟩
  rw [lift_same, ← mul_assoc, sgn_mul_sgn, one_mul]
  apply (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
  rw [hsq]
  linarith only [hz']

private theorem lift_on_cap (i : Fin 4) (s : Bool) (x : S) (hx : x ∈ cap i s) :
    project i (x : E4) ∈ domain ∧ lift i s (project i (x : E4)) = (x : E4) := by
  have hx' : 1 / 4 < sgn s * (x : E4) i := hx
  have hx0 := (show (0 : ℝ) < 1 / 4 by norm_num).trans hx'
  have hsplit := split_norm i (x : E4)
  rw [sphere_norm] at hsplit
  have hcoord := (sq_lt_sq₀ (by norm_num) hx0.le).2 hx'
  rw [sgn_square] at hcoord
  have hD : project i (x : E4) ∈ domain := by
    change ‖project i (x : E4)‖ ^ 2 < 15 / 16
    nlinarith only [hcoord, hsplit]
  have hroot : Real.sqrt (1 - ‖project i (x : E4)‖ ^ 2) = sgn s * (x : E4) i := by
    have hrad : 1 - ‖project i (x : E4)‖ ^ 2 = (sgn s * (x : E4) i) ^ 2 := by
      rw [sgn_square]
      nlinarith only [hsplit]
    rw [hrad, Real.sqrt_sq hx0.le]
  refine ⟨hD, ?_⟩
  apply WithLp.ofLp_injective 2
  funext j
  change lift i s (project i (x : E4)) j = (x : E4) j
  rcases eq_or_ne j i with rfl | hj
  · rw [lift_same, hroot, ← mul_assoc, sgn_mul_sgn, one_mul]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    exact lift_other i s _ k

private theorem signed_coordinate_distance (i : Fin 4) (s : Bool) (x y : E4) :
    |sgn s * x i - sgn s * y i| = |x i - y i| := by
  rw [← mul_sub, abs_mul, sgn_abs, one_mul]

private theorem chord_le_project (i : Fin 4) (s : Bool)
    (x y : S) (hx : x ∈ cap i s) (hy : y ∈ cap i s) :
    dist (x : E4) (y : E4) ≤ 5 * dist (project i (x : E4)) (project i (y : E4)) := by
  let p := project i (x : E4)
  let q := project i (y : E4)
  let a := sgn s * (x : E4) i
  let b := sgn s * (y : E4) i
  have ha : 1 / 4 < a := hx
  have hb : 1 / 4 < b := hy
  have hsx : (1 : ℝ) = a ^ 2 + ‖p‖ ^ 2 := by
    simpa only [a, p, sgn_square, sphere_norm, one_pow] using split_norm i (x : E4)
  have hsy : (1 : ℝ) = b ^ 2 + ‖q‖ ^ 2 := by
    simpa only [b, q, sgn_square, sphere_norm, one_pow] using split_norm i (y : E4)
  have hp : ‖p‖ ≤ 1 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by
    nlinarith only [hsx, sq_nonneg a])
  have hq : ‖q‖ ≤ 1 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by
    nlinarith only [hsy, sq_nonneg b])
  have hsum : (1 : ℝ) / 2 ≤ a + b := by linarith only [ha,hb]
  have hdif : |‖q‖ - ‖p‖| ≤ dist p q := by
    rw [abs_sub_comm, dist_eq_norm_sub]
    exact abs_norm_sub_norm_le p q
  have hab : |a - b| ≤ 4 * dist p q := by
    have h : (1/2 : ℝ) * |a-b| ≤ 2 * dist p q := by
      calc
        _ ≤ (a+b) * |a-b| := mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
        _ = |(a+b)*(a-b)| := by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ a+b)]
        _ = |(‖q‖ + ‖p‖) * (‖q‖ - ‖p‖)| := by
          congr 1
          nlinarith only [hsx,hsy]
        _ = (‖q‖ + ‖p‖) * |‖q‖ - ‖p‖| := by
          rw [abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        _ ≤ 2 * dist p q := mul_le_mul (by linarith only [hp,hq]) hdif (abs_nonneg _) (by norm_num)
    linarith only [h]
  have hcoord : |(x : E4) i - (y : E4) i| ≤ 4 * dist p q := by
    rw [← signed_coordinate_distance i s]
    exact hab
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg (by norm_num) dist_nonneg)).mp
  have h2 := (sq_le_sq₀ (abs_nonneg ((x : E4) i - (y : E4) i))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (dist_nonneg : 0 ≤ dist p q))).2 hcoord
  rw [sq_abs] at h2
  have heq := split_dist i (x : E4) (y : E4)
  change dist (x : E4) (y : E4) ^ 2 = ((x : E4) i - (y : E4) i) ^ 2 + dist p q ^ 2 at heq
  change dist (x : E4) (y : E4) ^ 2 ≤ (5 * dist p q) ^ 2
  nlinarith only [h2, heq, sq_nonneg (dist p q)]

private theorem angle_le_twice_chord (x y : S) : angle x y ≤ 2 * dist (x : E4) (y : E4) := by
  let z := inner ℝ (x : E4) (y : E4)
  let θ := angle x y
  have hz : |z| ≤ 1 := by
    simpa only [z, sphere_norm, mul_one] using abs_real_inner_le_norm (x : E4) (y : E4)
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθπ : θ ≤ Real.pi := Real.arccos_le_pi _
  have hsin : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hθ0]) (by linarith only [hθ0,hθπ])
  have hcos : Real.cos θ = z := Real.cos_arccos (abs_le.mp hz).1 (abs_le.mp hz).2
  have hhalf : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring]
    exact Real.cos_two_mul_eq_one_sub _
  have hds : dist (x : E4) (y : E4) = 2 * Real.sin (θ / 2) := by
    apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (by norm_num) hsin)).mp
    rw [dist_eq_norm_sub, norm_sub_pow_two_real, sphere_norm, sphere_norm]
    change (1 : ℝ) ^ 2 - 2 * z + 1 ^ 2 = _
    nlinarith only [hcos,hhalf]
  have hbound : θ / Real.pi ≤ Real.sin (θ / 2) := by
    calc
      θ / Real.pi = 2 / Real.pi * (θ / 2) := by ring
      _ ≤ _ := Real.mul_le_sin (by linarith only [hθ0]) (by linarith only [hθπ])
  calc
    θ ≤ Real.sin (θ / 2) * Real.pi := (div_le_iff₀ Real.pi_pos).1 hbound
    _ ≤ Real.sin (θ / 2) * 4 := mul_le_mul_of_nonneg_left Real.pi_le_four hsin
    _ = 2 * dist (x : E4) (y : E4) := by rw [hds]; ring

private theorem large_signed_coordinate (x : S) : ∃ (i : Fin 4) (s : Bool), 1 / 2 ≤ sgn s * (x : E4) i := by
  have hi : ∃ i : Fin 4, 1 / 2 ≤ |(x : E4) i| := by
    by_contra h
    have ha (i : Fin 4) : |(x : E4) i| < 1 / 2 :=
      lt_of_not_ge (fun hi => h ⟨i,hi⟩)
    have hs (i : Fin 4) : ((x : E4) i) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      simpa only [sq_abs] using (sq_lt_sq₀ (abs_nonneg ((x : E4) i))
        (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 (ha i)
    have hbad : (1 : ℝ) < 1 := by
      calc
        (1 : ℝ) = ∑ i : Fin 4, ((x : E4) i) ^ 2 := by
          rw [← EuclideanSpace.real_norm_sq_eq, sphere_norm, one_pow]
        _ < ∑ _i : Fin 4, (1 / 2 : ℝ) ^ 2 :=
          Finset.sum_lt_sum (fun i _ => (hs i).le) ⟨0, Finset.mem_univ _, hs 0⟩
        _ = 1 := by norm_num
    exact (lt_irrefl 1) hbad
  obtain ⟨i, hi⟩ := hi
  by_cases hn : 0 ≤ (x : E4) i
  · refine ⟨i, true, ?_⟩
    simpa [sgn, abs_of_nonneg hn] using hi
  · refine ⟨i, false, ?_⟩
    have hneg : (x : E4) i < 0 := lt_of_not_ge hn
    simpa [sgn, abs_of_neg hneg] using hi


theorem the_same_unit_ball_p3_sphere_has_its_actual_finite_coordinate_caps :
  let E4 := S4StereographicMetric.E4
  let E3 := EuclideanSpace ℝ (Fin 3)
  let S := ↥(Metric.sphere (0 : E4) 1)
  let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4))
  let sign := fun s : Bool => if s then (1 : ℝ) else -1
  let cap := fun (i : Fin 4) (s : Bool) => {x : S | 1 / 4 < sign s * (x : E4) i}
  let D := {z : E3 | ‖z‖ ^ 2 < 15 / 16}
  let P := fun (i : Fin 4) (x : E4) => (WithLp.toLp 2 (fun j : Fin 3 => x (i.succAbove j)) : E3)
  let Φ := fun (i : Fin 4) (s : Bool) (z : E3) =>
    (WithLp.toLp 2 (i.insertNth (sign s * Real.sqrt (1 - ‖z‖ ^ 2)) (fun j : Fin 3 => z j)) : E4)
  (∀ i s, IsOpen (cap i s) ∧ ContDiffOn ℝ ∞ (Φ i s) D) ∧
  (∀ i (x y : E4), dist (P i x) (P i y) ≤ dist x y) ∧
  (∀ i s (x : S), x ∈ cap i s → P i (x : E4) ∈ D ∧
    Φ i s (P i (x : E4)) = (x : E4)) ∧
  (∀ i s (z : E3), z ∈ D → ‖Φ i s z‖ = 1 ∧ P i (Φ i s z) = z ∧
    1 / 4 < sign s * Φ i s z i) ∧
  (∀ i s (x y : S), x ∈ cap i s → y ∈ cap i s →
    dist (P i (x : E4)) (P i (y : E4)) ≤ dS x y ∧
    dS x y ≤ 10 * dist (P i (x : E4)) (P i (y : E4))) ∧
  ∀ x y : S, dS x y < 1 / 4 → ∃ (i : Fin 4) (s : Bool),
    1 / 2 ≤ sign s * (x : E4) i ∧ x ∈ cap i s ∧ y ∈ cap i s := by
  dsimp only
  have hAngle :
      ∀ x y : S, dist (x : E4) (y : E4) ≤ angle x y :=
    OriginalUnitBallP3SphereTraceHasItsActualChordCapKernel.the_same_original_sphere_trace_has_its_actual_chord_cap_kernel.1
  refine ⟨fun i s => ⟨cap_open i s, lift_smooth i s⟩, project_distance,
    lift_on_cap, lift_on_domain, ?_, ?_⟩
  · intro i s x y hx hy
    refine ⟨(project_distance i (x : E4) (y : E4)).trans (hAngle x y), ?_⟩
    calc
      angle x y ≤ 2 * dist (x : E4) (y : E4) := angle_le_twice_chord x y
      _ ≤ 2 * (5 * dist (project i (x : E4)) (project i (y : E4))) :=
        mul_le_mul_of_nonneg_left (chord_le_project i s x y hx hy) (by norm_num)
      _ = 10 * dist (project i (x : E4)) (project i (y : E4)) := by ring
  · intro x y hxy
    obtain ⟨i, s, hi⟩ := large_signed_coordinate x
    refine ⟨i, s, hi, ?_, ?_⟩
    · change 1 / 4 < sgn s * (x : E4) i
      linarith only [hi]
    · have hdiff : sgn s * (x : E4) i - sgn s * (y : E4) i ≤ dist (x : E4) (y : E4) := by
        calc
          _ ≤ |sgn s * (x : E4) i - sgn s * (y : E4) i| := le_abs_self _
          _ = |(x : E4) i - (y : E4) i| := signed_coordinate_distance i s _ _
          _ ≤ _ := coordinate_distance i _ _
      change 1 / 4 < sgn s * (y : E4) i
      change angle x y < 1 / 4 at hxy
      linarith only [hi, hdiff, hAngle x y, hxy]

#print axioms the_same_unit_ball_p3_sphere_has_its_actual_finite_coordinate_caps

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereHasItsActualFiniteCoordinateCaps
