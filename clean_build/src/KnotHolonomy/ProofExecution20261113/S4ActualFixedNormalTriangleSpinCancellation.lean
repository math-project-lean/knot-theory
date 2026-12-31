import KnotHolonomy.ProofExecution20261113.S4FixedSurfaceSpinHeatCoefficients
import KnotHolonomy.ProofExecution20261113.S4SameNormalProjectedConnectionTrace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

noncomputable section
open Set Function Filter KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory Module Manifold
open scoped BigOperators Pointwise ContDiff InnerProductSpace _root_.Topology Interval Manifold Matrix ComplexConjugate Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4ActualFixedNormalTriangleSpinCancellation


private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B720:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_71d47bacb6b1_B720_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

set_option backward.isDefEq.respectTransparency false

private abbrev Mat := S4AmbientClifford.M
private abbrev G := S4AmbientClifford.G
private abbrev normal3 : E5 := EuclideanSpace.single 3 (1 : ℝ)
private abbrev normal4 : E5 := EuclideanSpace.single 4 (1 : ℝ)

private def planeDirection (t : ℝ) : E5 := Real.cos t • normal3 + Real.sin t • normal4

private def shortTransport (p q : S4) : Mat :=
  (Real.sqrt (2 * (1 + inner ℝ (p : E5) (q : E5))))⁻¹ •
    ((1 : Mat) + G (q : E5) * G (p : E5))

private theorem sphere_norm (p : S4) : ‖(p : E5)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp p.property

private theorem sphere_inner_self (p : S4) : inner ℝ (p : E5) (p : E5) = 1 := by
  rw [real_inner_self_eq_norm_sq, sphere_norm]
  norm_num

private theorem cliff_add (x y : E5) : G (x + y) = G x + G y := by
  change (∑ i : Fin 5, (((x + y) i : ℝ) : ℂ) • S4AmbientClifford.gam i) = _
  simp [G, S4AmbientClifford.G, add_smul, Finset.sum_add_distrib]

private theorem cliff_smul (c : ℝ) (x : E5) : G (c • x) = c • G x := by
  change (∑ i : Fin 5, (((c • x) i : ℝ) : ℂ) • S4AmbientClifford.gam i) = _
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul,
    G, S4AmbientClifford.G, Finset.smul_sum]
  rfl

private theorem transport_at_same_vertex (p : S4) : shortTransport p p = (1 : Mat) := by
  unfold shortTransport
  rw [sphere_inner_self, (S4AmbientClifford.ambient_clifford.2.2 p).1]
  have hRoot : Real.sqrt (2 * (1 + 1)) = 2 := by norm_num
  rw [hRoot, ← two_smul ℝ (1 : Mat), smul_smul]
  norm_num

private theorem transport_in_half_angles (p q : S4) (v : E5) (s : ℝ)
    (hv : inner ℝ (p : E5) v = 0) (hs : 0 ≤ s) (hsπ : s < Real.pi)
    (hq : (q : E5) = Real.cos s • (p : E5) + Real.sin s • v) :
    shortTransport p q = Real.cos (s / 2) • (1 : Mat) +
      Real.sin (s / 2) • (G v * G (p : E5)) := by
  let c := Real.cos (s / 2)
  let t := Real.sin (s / 2)
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcos : Real.cos s = 2 * c ^ 2 - 1 := by
    simpa only [show 2 * (s / 2) = s by ring] using Real.cos_two_mul (s / 2)
  have hsin : Real.sin s = 2 * t * c := by
    simpa only [show 2 * (s / 2) = s by ring] using Real.sin_two_mul (s / 2)
  have hRoot : Real.sqrt (2 * (1 + Real.cos s)) = 2 * c := by
    rw [show 2 * (1 + Real.cos s) = (2 * c) ^ 2 by rw [hcos]; ring,
      Real.sqrt_sq (by positivity)]
  have hScalarCos : (2 * c)⁻¹ * (1 + Real.cos s) = c := by
    rw [hcos]
    field_simp [hc.ne']
    ring
  have hScalarSin : (2 * c)⁻¹ * Real.sin s = t := by
    rw [hsin]
    field_simp [hc.ne']
  have hInner : inner ℝ (p : E5) (q : E5) = Real.cos s := by
    rw [hq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      sphere_inner_self, hv, mul_one, mul_zero, add_zero]
  have hProd : G (q : E5) * G (p : E5) =
      Real.cos s • (1 : Mat) + Real.sin s • (G v * G (p : E5)) := by
    rw [hq, cliff_add, cliff_smul, cliff_smul, add_mul, smul_mul_assoc, smul_mul_assoc,
      (S4AmbientClifford.ambient_clifford.2.2 p).1]
  have hNumerator : (1 : Mat) + (Real.cos s • (1 : Mat) + Real.sin s • (G v * G (p : E5))) =
      (1 + Real.cos s) • (1 : Mat) + Real.sin s • (G v * G (p : E5)) := by
    rw [add_smul, one_smul]
    abel
  unfold shortTransport
  rw [hInner, hRoot, hProd, hNumerator, smul_add, smul_smul, smul_smul, hScalarCos, hScalarSin]

run_cmd recordBoundary "ACTUAL_SHORT_TRANSPORT_IDENTITY_AND_HALF_ANGLES"

private theorem short_arc_of_distinct_positive (a b : S4) (hab : a ≠ b)
    (hPos : 0 < inner ℝ (a : E5) (b : E5)) :
    ∃ (v : E5) (s : ℝ), ‖v‖ = 1 ∧ inner ℝ (a : E5) v = 0 ∧
      0 < s ∧ s < Real.pi / 2 ∧ (b : E5) = Real.cos s • (a : E5) + Real.sin s • v := by
  let u := inner ℝ (a : E5) (b : E5)
  have hlt : u < 1 := (real_inner_le_one_of_norm_eq_one (sphere_norm a) (sphere_norm b)).lt_of_ne
    (fun h => hab (Subtype.ext ((inner_eq_one_iff_of_norm_eq_one (sphere_norm a) (sphere_norm b)).mp h)))
  let s := Real.arccos u
  have hs : 0 < s := Real.arccos_pos.mpr hlt
  have hsHalf : s < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hPos
  have hcos : Real.cos s = u := Real.cos_arccos (by linarith) hlt.le
  have hsin : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs (by linarith [Real.pi_pos])
  let w : E5 := (b : E5) - Real.cos s • (a : E5)
  let v := (Real.sin s)⁻¹ • w
  have hw : inner ℝ (a : E5) w = 0 := by
    change inner ℝ (a : E5) ((b : E5) - Real.cos s • (a : E5)) = 0
    rw [inner_sub_right, real_inner_smul_right, sphere_inner_self, mul_one, hcos]
    exact sub_self u
  have hShape : ‖w‖ ^ 2 = Real.sin s ^ 2 := by
    change ‖(b : E5) - Real.cos s • (a : E5)‖ ^ 2 = _
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, sphere_norm a, sphere_norm b,
      mul_one, sq_abs, real_inner_smul_right, real_inner_comm (a : E5) (b : E5)]
    change 1 ^ 2 - 2 * (Real.cos s * u) + Real.cos s ^ 2 = Real.sin s ^ 2
    rw [← hcos]
    nlinarith only [Real.sin_sq_add_cos_sq s]
  have hwNorm : ‖w‖ = Real.sin s :=
    (sq_eq_sq₀ (norm_nonneg _) hsin.le).mp hShape
  refine ⟨v, s, ?_, ?_, hs, hsHalf, ?_⟩
  · dsimp only [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsin), hwNorm, inv_mul_cancel₀ hsin.ne']
  · dsimp only [v]
    rw [real_inner_smul_right, hw, mul_zero]
  · dsimp only [v, w]
    rw [smul_smul, mul_inv_cancel₀ hsin.ne', one_smul]
    abel

private theorem planar_orthogonal (t : ℝ) (w : E5)
    (h3 : inner ℝ normal3 w = 0) (h4 : inner ℝ normal4 w = 0) :
    inner ℝ (planeDirection t) w = 0 := by
  simp [planeDirection, inner_add_left, real_inner_smul_left, h3, h4]

private theorem planeDirection_norm (t : ℝ) : ‖planeDirection t‖ = 1 := by
  have hs : ‖planeDirection t‖ ^ 2 = (1 : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [planeDirection, Fin.sum_univ_succ]
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hs

private theorem rotated_normal_triangle_point (p x : S4)
    (hp : p ∈ RoundS4CyclicGeometry.axis) (ρ φ θ : ℝ)
    (hx : (x : E5) = Real.cos ρ • (p : E5) + Real.sin ρ • planeDirection φ) :
    (RoundS4CyclicGeometry.sphereRotate (-θ) x : E5) =
      Real.cos ρ • (p : E5) + Real.sin ρ • planeDirection (φ - θ) := by
  have hp3 : (p : E5) 3 = 0 := hp.1
  have hp4 : (p : E5) 4 = 0 := hp.2
  change RoundS4CyclicGeometry.ambientRotate (-θ) (x : E5) = _
  rw [hx]
  ext i
  fin_cases i <;>
    simp [RoundS4CyclicGeometry.ambientRotate, planeDirection, hp3, hp4,
      Real.cos_sub, Real.sin_sub] <;> ring

private theorem radial_point_inner (p x : S4) (ρ φ : ℝ)
    (hp3 : inner ℝ normal3 (p : E5) = 0) (hp4 : inner ℝ normal4 (p : E5) = 0)
    (hx : (x : E5) = Real.cos ρ • (p : E5) + Real.sin ρ • planeDirection φ) :
    inner ℝ (p : E5) (x : E5) = Real.cos ρ := by
  have h : inner ℝ (p : E5) (planeDirection φ) = 0 :=
    (real_inner_comm _ _).trans (planar_orthogonal φ _ hp3 hp4)
  rw [hx, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    sphere_inner_self, h, mul_one, mul_zero, add_zero]

private theorem radial_pair_positive (p x x' : S4) (ρ φ ψ : ℝ)
    (hρ : 0 ≤ ρ) (hρhi : ρ < Real.pi / 4)
    (hp3 : inner ℝ normal3 (p : E5) = 0) (hp4 : inner ℝ normal4 (p : E5) = 0)
    (hx : (x : E5) = Real.cos ρ • (p : E5) + Real.sin ρ • planeDirection φ)
    (hx' : (x' : E5) = Real.cos ρ • (p : E5) + Real.sin ρ • planeDirection ψ) :
    0 < inner ℝ (x : E5) (x' : E5) := by
  have hφ := planar_orthogonal φ _ hp3 hp4
  have hψ : inner ℝ (p : E5) (planeDirection ψ) = 0 :=
    (real_inner_comm _ _).trans (planar_orthogonal ψ _ hp3 hp4)
  have hxy : inner ℝ (x : E5) (x' : E5) =
      Real.cos ρ ^ 2 + Real.sin ρ ^ 2 * inner ℝ (planeDirection φ) (planeDirection ψ) := by
    rw [hx, hx']
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      sphere_inner_self, hφ, hψ, mul_one, mul_zero, zero_add, add_zero]
    ring
  have hbound := neg_one_le_real_inner_of_norm_eq_one (planeDirection_norm φ) (planeDirection_norm ψ)
  have hLower := mul_le_mul_of_nonneg_left hbound (sq_nonneg (Real.sin ρ))
  have hCos : 0 < Real.cos (2 * ρ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  rw [Real.cos_two_mul] at hCos
  rw [hxy]
  nlinarith only [hLower, hCos, Real.sin_sq_add_cos_sq ρ]

run_cmd recordBoundary "SAME_FIXED_AXIS_ROTATION_AND_POSITIVE_SHORT_TRIANGLE"

private theorem cliff_anticommute_of_orthogonal (x y : E5) (h : inner ℝ x y = 0) :
    G x * G y = -(G y * G x) := by
  have hPolar : G x * G y + G y * G x =
      ((2 : ℂ) * (inner ℝ x y : ℂ)) • (1 : Mat) := by
    have hG := S4AmbientClifford.ambient_clifford.1 x y
    simpa [PiLp.inner_apply, Real.inner_apply, map_sum, mul_comm] using hG
  apply eq_neg_iff_add_eq_zero.mpr
  rw [hPolar, h]
  simp

private theorem transport_intertwines_fixed_tangent (a b : S4) (w : E5)
    (ha : inner ℝ (a : E5) w = 0) (hb : inner ℝ (b : E5) w = 0) :
    shortTransport a b * (G (a : E5) * G w) =
      (G (b : E5) * G w) * shortTransport a b := by
  let P := G (a : E5)
  let Q := G (b : E5)
  let W := G w
  have hP : P * P = 1 := (S4AmbientClifford.ambient_clifford.2.2 a).1
  have hQ : Q * Q = 1 := (S4AmbientClifford.ambient_clifford.2.2 b).1
  have hPw : P * W = -(W * P) := cliff_anticommute_of_orthogonal _ _ ha
  have hQw : Q * W = -(W * Q) := cliff_anticommute_of_orthogonal _ _ hb
  have hProduct : (Q * P) * W = W * (Q * P) := by
    rw [mul_assoc, hPw, mul_neg, ← mul_assoc, hQw, neg_mul, neg_neg, mul_assoc]
  have hInter : ((1 : Mat) + Q * P) * P = Q * ((1 : Mat) + Q * P) := by
    calc
      _ = P + Q * (P * P) := by noncomm_ring
      _ = P + Q := by rw [hP, mul_one]
      _ = Q + (Q * Q) * P := by rw [hQ, one_mul, add_comm]
      _ = _ := by noncomm_ring
  have hMoveP : shortTransport a b * P = Q * shortTransport a b := by
    change (Real.sqrt (2 * (1 + inner ℝ (a : E5) (b : E5))))⁻¹ •
        ((1 : Mat) + Q * P) * P =
      Q * ((Real.sqrt (2 * (1 + inner ℝ (a : E5) (b : E5))))⁻¹ • ((1 : Mat) + Q * P))
    rw [smul_mul_assoc, mul_smul_comm, hInter]
  have hMoveW : shortTransport a b * W = W * shortTransport a b := by
    change (Real.sqrt (2 * (1 + inner ℝ (a : E5) (b : E5))))⁻¹ •
        ((1 : Mat) + Q * P) * W =
      W * ((Real.sqrt (2 * (1 + inner ℝ (a : E5) (b : E5))))⁻¹ • ((1 : Mat) + Q * P))
    have hWProduct : ((1 : Mat) + Q * P) * W = W * ((1 : Mat) + Q * P) := by
      simp only [add_mul, mul_add, one_mul, mul_one, hProduct]
    rw [smul_mul_assoc, mul_smul_comm, hWProduct]
  change shortTransport a b * (P * W) = (Q * W) * shortTransport a b
  rw [← mul_assoc, hMoveP, mul_assoc, hMoveW, ← mul_assoc]

private theorem close_triangle_intertwiner (A B C P Q R : Mat)
    (hA : A * P = Q * A) (hB : B * Q = R * B) (hC : C * R = P * C) :
    (C * B * A) * P = P * (C * B * A) := by
  calc
    _ = C * (B * (A * P)) := by noncomm_ring
    _ = C * ((B * Q) * A) := by rw [hA, mul_assoc]
    _ = (C * R) * B * A := by rw [hB]; noncomm_ring
    _ = _ := by rw [hC]; noncomm_ring

run_cmd recordBoundary "UNTOUCHED_TANGENT_CLIFFORD_INTERTWINER_AROUND_TRIANGLE"

theorem the_actual_short_normal_triangle_gives_zero_twisted_u0_supertrace :
  let M := S4AmbientClifford.M;
  let K := Matrix (Fin 2) (Fin 2) ℂ;
  let G := S4AmbientClifford.G;
  let transport := fun (p q : S4) =>
    (Real.sqrt (2 * (1 + inner ℝ (p : E5) (q : E5))))⁻¹ •
      ((1 : M) + G (q : E5) * G (p : E5));
  (∀ p : S4, transport p p = (1 : M)) ∧
  (∀ (p q : S4) (v : E5) (s : ℝ),
    ‖v‖ = 1 → inner ℝ (p : E5) v = 0 → 0 ≤ s → s < Real.pi →
    (q : E5) = Real.cos s • (p : E5) + Real.sin s • v →
    transport p q = Real.cos (s / 2) • (1 : M) +
      Real.sin (s / 2) • (G v * G (p : E5))) ∧
  ∀ (p : S4) (e : Fin 4 → TangentSpace (𝓡 4) p),
    p ∈ RoundS4CyclicGeometry.axis →
    S4OutwardNativeOrientation.ambientColumn p (e 2) = EuclideanSpace.single 3 (1 : ℝ) →
    S4OutwardNativeOrientation.ambientColumn p (e 3) = EuclideanSpace.single 4 (1 : ℝ) →
    (∀ i j, S4StereographicMetric.roundInner p (e i) (e j) = if i = j then 1 else 0) →
  ∀ (ρ φ θ : ℝ), 0 ≤ ρ → ρ < Real.pi / 4 →
  let n := Real.cos φ • (EuclideanSpace.single 3 (1 : ℝ) : E5) +
    Real.sin φ • (EuclideanSpace.single 4 (1 : ℝ) : E5);
  ∀ x : S4, (x : E5) = Real.cos ρ • (p : E5) + Real.sin ρ • n →
  let x' := RoundS4CyclicGeometry.sphereRotate (-θ) x;
  let H := transport x' p * transport x x' * transport p x;
  let c := fun i : Fin 4 => S4NativeClifford.nativeClifford p (e i);
  let grade := -(c 0 * c 1 * c 2 * c 3);
  0 < inner ℝ (p : E5) (x : E5) ∧
  0 < inner ℝ (p : E5) (x' : E5) ∧
  0 < inner ℝ (x : E5) (x' : E5) ∧
  (∀ (a b : S4), a ∈ ({p,x,x'} : Set S4) → b ∈ ({p,x,x'} : Set S4) →
    (a = b ∧ transport a b = (1 : M)) ∨
    ∃ (v : E5) (s : ℝ),
      ‖v‖ = 1 ∧ inner ℝ (a : E5) v = 0 ∧ 0 < s ∧ s < Real.pi / 2 ∧
      (b : E5) = Real.cos s • (a : E5) + Real.sin s • v ∧
      transport a b = Real.cos (s / 2) • (1 : M) +
        Real.sin (s / 2) • (G v * G (a : E5))) ∧
  H * c 0 = c 0 * H ∧
  ∀ B : K, Matrix.trace (Matrix.kronecker grade (1 : K) *
    Matrix.kronecker (S4AmbientClifford.U θ * H) B) = 0 := by
  intro M K G₀ transport
  refine ⟨transport_at_same_vertex, ?_, ?_⟩
  · intro p q v s _ hv hs hsπ hq
    exact transport_in_half_angles p q v s hv hs hsπ hq
  intro p e hp he2 he3 he ρ φ θ hρ hρhi n x hx x' H c grade
  have hxExact : (x : E5) = Real.cos ρ • (p : E5) + Real.sin ρ • planeDirection φ := hx
  have hxRot : (x' : E5) = Real.cos ρ • (p : E5) + Real.sin ρ • planeDirection (φ - θ) :=
    rotated_normal_triangle_point p x hp ρ φ θ hxExact
  have hp3 : inner ℝ normal3 (p : E5) = 0 := by
    rw [EuclideanSpace.inner_single_left]
    simp [show (p : E5) 3 = 0 from hp.1]
  have hp4 : inner ℝ normal4 (p : E5) = 0 := by
    rw [EuclideanSpace.inner_single_left]
    simp [show (p : E5) 4 = 0 from hp.2]
  have hCos : 0 < Real.cos ρ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hpx : 0 < inner ℝ (p : E5) (x : E5) := by
    rw [radial_point_inner p x ρ φ hp3 hp4 hxExact]
    exact hCos
  have hpx' : 0 < inner ℝ (p : E5) (x' : E5) := by
    rw [radial_point_inner p x' ρ (φ - θ) hp3 hp4 hxRot]
    exact hCos
  have hxx' : 0 < inner ℝ (x : E5) (x' : E5) :=
    radial_pair_positive p x x' ρ φ (φ - θ) hρ hρhi hp3 hp4 hxExact hxRot
  have hPair (a b : S4) (ha : a ∈ ({p, x, x'} : Set S4)) (hb : b ∈ ({p, x, x'} : Set S4)) :
      0 < inner ℝ (a : E5) (b : E5) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first
      | assumption
      | rw [sphere_inner_self]; norm_num
      | rw [real_inner_comm]; assumption
  refine ⟨hpx, hpx', hxx', ?_, ?_⟩
  · intro a b ha hb
    by_cases hEq : a = b
    · subst b
      exact Or.inl ⟨rfl, transport_at_same_vertex a⟩
    · obtain ⟨v, s, hv, horth, hs, hsHalf, hq⟩ :=
        short_arc_of_distinct_positive a b hEq (hPair a b ha hb)
      exact Or.inr ⟨v, s, hv, horth, hs, hsHalf, hq,
        transport_in_half_angles a b v s horth hs.le (by linarith [Real.pi_pos]) hq⟩
  let w := S4OutwardNativeOrientation.ambientColumn p (e 0)
  have hpw : inner ℝ (p : E5) w = 0 := by
    have hMem : w ∈ (ℝ ∙ (p : E5))ᗮ := by
      change mvfderiv (𝓡 4) ((↑) : S4 → E5) p (e 0) ∈ (ℝ ∙ (p : E5))ᗮ
      rw [← range_mvfderiv_subtypeVal (n := 4) p]
      exact ⟨e 0, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hMem
  have hw3 : inner ℝ normal3 w = 0 := by
    have h := he 2 0
    change inner ℝ (S4OutwardNativeOrientation.ambientColumn p (e 2)) w =
      (if (2 : Fin 4) = 0 then 1 else 0) at h
    rw [he2] at h
    simpa using h
  have hw4 : inner ℝ normal4 w = 0 := by
    have h := he 3 0
    change inner ℝ (S4OutwardNativeOrientation.ambientColumn p (e 3)) w =
      (if (3 : Fin 4) = 0 then 1 else 0) at h
    rw [he3] at h
    simpa using h
  have hxw : inner ℝ (x : E5) w = 0 := by
    rw [hxExact, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hpw, planar_orthogonal φ w hw3 hw4, mul_zero, mul_zero, add_zero]
  have hx'w : inner ℝ (x' : E5) w = 0 := by
    rw [hxRot, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hpw, planar_orthogonal (φ - θ) w hw3 hw4, mul_zero, mul_zero, add_zero]
  have hH : H * c 0 = c 0 * H :=
    close_triangle_intertwiner (shortTransport p x) (shortTransport x x') (shortTransport x' p)
      (G (p : E5) * G w) (G (x : E5) * G w) (G (x' : E5) * G w)
      (transport_intertwines_fixed_tangent p x w hpw hxw)
      (transport_intertwines_fixed_tangent x x' w hxw hx'w)
      (transport_intertwines_fixed_tangent x' p w hx'w hpw)
  run_tac do liftM (recordBoundary "ACTUAL_CYCLIC_SPIN_HOLONOMY_COMMUTES")
  exact ⟨hH, fun B =>
    S4FixedSurfaceSpinHeatCoefficients.fixed_surface_parallel_tangent_u0_supertrace_zero
      p e hp he2 he3 he θ H B hH⟩

run_cmd recordBoundary "ACTUAL_TWISTED_U0_SUPERTRACE_ZERO"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ActualFixedNormalTriangleSpinCancellation
