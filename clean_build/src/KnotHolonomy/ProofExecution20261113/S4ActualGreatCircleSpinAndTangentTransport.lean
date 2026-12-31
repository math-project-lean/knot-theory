import KnotHolonomy.ProofExecution20261113.S4OriginalSpinRotationCovariant
import KnotHolonomy.ProofExecution20261113.S4SameNormalProjectedConnectionTrace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
open Set Function Filter KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory Module Manifold
open scoped BigOperators Pointwise ContDiff InnerProductSpace _root_.Topology Interval Manifold Matrix ComplexConjugate Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.S4ActualGreatCircleSpinAndTangentTransport

private def recordBoundary (stage : String) : IO Unit := do
  IO.eprintln s!"B718:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "BEGIN"

private abbrev Mat := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ

private def step (K : Mat) (a b : ℝ) : Mat := a • (1 : Mat) + b • K

private def rotation (K : Mat) (θ t : ℝ) : Mat :=
  step K (Real.cos (t * θ / 2)) (Real.sin (t * θ / 2))

private theorem skew_inverse (K : Mat) (hK : K * K = -1) (a b : ℝ)
    (hab : a ^ 2 + b ^ 2 = 1) :
    step K a (-b) * step K a b = 1 ∧ step K a b * step K a (-b) = 1 := by
  have hl : step K a (-b) * step K a b = (a ^ 2 + b ^ 2) • (1 : Mat) := by
    simp only [step, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      mul_one, one_mul, hK, smul_neg]
    first | module
  have hr : step K a b * step K a (-b) = (a ^ 2 + b ^ 2) • (1 : Mat) := by
    simp only [step, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      mul_one, one_mul, hK, smul_neg]
    first | module
  simpa only [hab, one_smul] using And.intro hl hr

private theorem rotation_unitary (K : Mat) (hKK : K * K = -1) (hKstar : Kᴴ = -K)
    (θ t : ℝ) : (rotation K θ t)ᴴ * rotation K θ t = 1 ∧
      rotation K θ t * (rotation K θ t)ᴴ = 1 := by
  let x := t * θ / 2
  have hsq : Real.cos x ^ 2 + Real.sin x ^ 2 = 1 := by
    rw [add_comm, Real.sin_sq_add_cos_sq]
  have hAdj : (rotation K θ t)ᴴ = step K (Real.cos x) (-Real.sin x) := by
    simp only [rotation, step, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      star_trivial, Matrix.conjTranspose_one, hKstar, smul_neg, neg_smul, x]
  rw [hAdj]
  exact skew_inverse K hKK _ _ hsq

private theorem rotation_initial (K : Mat) (θ : ℝ) : rotation K θ 0 = 1 := by
  simp [rotation, step]

private theorem rotation_deriv (K : Mat) (hK : K * K = -1) (θ t : ℝ) :
    HasDerivAt (rotation K θ) ((θ / 2) • (K * rotation K θ t)) t := by
  have hRate : HasDerivAt (fun s : ℝ => s * θ / 2) (θ / 2) t := by
    simpa only [one_mul, id_eq] using ((hasDerivAt_id t).mul_const θ).div_const 2
  have hc := ((Real.hasDerivAt_cos (t * θ / 2)).comp t hRate).smul_const (1 : Mat)
  have hs := ((Real.hasDerivAt_sin (t * θ / 2)).comp t hRate).smul_const K
  have hd : HasDerivAt (rotation K θ)
      ((-Real.sin (t * θ / 2) * (θ / 2)) • (1 : Mat) +
        (Real.cos (t * θ / 2) * (θ / 2)) • K) t := hc.add hs
  have hval : (θ / 2) • (K * rotation K θ t) =
      (-Real.sin (t * θ / 2) * (θ / 2)) • (1 : Mat) +
        (Real.cos (t * θ / 2) * (θ / 2)) • K := by
    simp only [rotation, step, mul_add, mul_smul_comm, mul_one, hK, smul_neg, smul_add]
    first | module
  rwa [hval]

private theorem rotation_commutes (K : Mat) (θ t : ℝ) :
    K * rotation K θ t = rotation K θ t * K := by
  simp only [rotation, step, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    mul_one, one_mul]

private def matrixMul : Mat →L[ℝ] Mat →L[ℝ] Mat :=
  (LinearMap.mk₂ ℝ (fun A B : Mat => A * B)
    add_mul smul_mul_assoc mul_add (fun c A B => by rw [mul_smul_comm])).toContinuousBilinearMap

private theorem rotation_unique (K : Mat) (hK : K * K = -1) (θ : ℝ)
    (W : ℝ → Mat) (hW0 : W 0 = 1)
    (hW : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt W ((θ / 2) • (K * W t)) (Icc (0 : ℝ) 1) t) :
    EqOn W (rotation K θ) (Icc (0 : ℝ) 1) := by
  let R := rotation K (-θ)
  let F := fun t : ℝ => R t * W t
  have hDeriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt F 0 (Icc (0 : ℝ) 1) t := by
    have h := matrixMul.hasDerivWithinAt_of_bilinear
      (rotation_deriv K hK (-θ) t).hasDerivWithinAt (hW t ht)
    change HasDerivWithinAt F
      (R t * ((θ / 2) • (K * W t)) + ((-θ / 2) • (K * R t)) * W t) _ _ at h
    have hz : R t * ((θ / 2) • (K * W t)) + ((-θ / 2) • (K * R t)) * W t = 0 := by
      rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc (R t) K (W t),
        ← rotation_commutes K (-θ) t, ← add_smul]
      rw [show θ / 2 + -θ / 2 = 0 by ring, zero_smul]
    rwa [hz] at h
  have hF0 : F 0 = 1 := by simp [F, R, rotation_initial, hW0]
  intro t ht
  have hConst : F t = F 0 :=
    (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun s hs => (hDeriv s hs).differentiableWithinAt)
      (fun s hs => by
        rw [(hDeriv s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc_zero_one s hs)]
        simp)
      ht (by simp)
  have hInv : rotation K θ t * R t = 1 := by
    have hsq : Real.cos (t * θ / 2) ^ 2 + Real.sin (t * θ / 2) ^ 2 = 1 := by
      rw [add_comm, Real.sin_sq_add_cos_sq]
    change rotation K θ t * rotation K (-θ) t = 1
    simpa only [rotation, mul_neg, neg_div, Real.cos_neg, Real.sin_neg] using
      (skew_inverse K hK _ _ hsq).2
  calc
    W t = rotation K θ t * F t := by rw [show F t = R t * W t from rfl, ← mul_assoc, hInv, one_mul]
    _ = rotation K θ t := by rw [hConst, hF0, mul_one]

run_cmd recordBoundary "MATRIX_ODE_UNITARITY_AND_UNIQUENESS"

private theorem gamma_frame_algebra (P V : Mat)
    (hP : P * P = 1) (hV : V * V = 1) (hPV : P * V = -(V * P)) :
    let K := V * P;
    K * K = -1 ∧ P * K = -V ∧ V * K = P ∧ K * P = V ∧ K * V = -P := by
  have hPK : P * (V * P) = -V := by
    rw [← mul_assoc, hPV, neg_mul, mul_assoc, hP, mul_one]
  have hVK : V * (V * P) = P := by rw [← mul_assoc, hV, one_mul]
  have hKP : V * P * P = V := by rw [mul_assoc, hP, mul_one]
  have hKV : V * P * V = -P := by rw [mul_assoc, hPV, mul_neg, hVK]
  have hKK : V * P * (V * P) = -1 := by rw [mul_assoc, hPK, mul_neg, hV]
  exact ⟨hKK, hPK, hVK, hKP, hKV⟩

private theorem gamma_velocity_product (P V : Mat)
    (hP : P * P = 1) (hV : V * V = 1) (hPV : P * V = -(V * P))
    (c s : ℝ) (hc : c ^ 2 + s ^ 2 = 1) :
    (c • P + s • V) * ((-s) • P + c • V) = -(V * P) := by
  calc
    _ = -((c ^ 2 + s ^ 2) • (V * P)) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        hP, hV, hPV, smul_neg]
      first | module
    _ = _ := by rw [hc, one_smul]

private theorem rotation_intertwines (P V : Mat)
    (hP : P * P = 1) (hV : V * V = 1) (hPV : P * V = -(V * P)) (θ t : ℝ) :
    let R := rotation (V * P) θ t;
    let c := Real.cos (t * θ);
    let s := Real.sin (t * θ);
    R * P = (c • P + s • V) * R ∧ R * V = (c • V - s • P) * R := by
  intro R c s
  let a := Real.cos (t * θ / 2)
  let b := Real.sin (t * θ / 2)
  have hR : R = step (V * P) a b := rfl
  have hsq : a ^ 2 + b ^ 2 = 1 := by
    rw [add_comm]; exact Real.sin_sq_add_cos_sq _
  have hDouble : t * θ = 2 * (t * θ / 2) := by ring
  have hc : c = a ^ 2 - b ^ 2 := by
    change Real.cos (t * θ) = _
    rw [hDouble, Real.cos_two_mul]
    change 2 * a ^ 2 - 1 = a ^ 2 - b ^ 2
    linear_combination hsq
  have hs : s = 2 * b * a := by
    change Real.sin (t * θ) = _
    rw [hDouble, Real.sin_two_mul]
  have h1 : c * a + s * b = a := by
    rw [hc, hs]; linear_combination a * hsq
  have h2 : s * a - c * b = b := by
    rw [hc, hs]; linear_combination b * hsq
  obtain ⟨_, hPK, hVK, hKP, hKV⟩ := gamma_frame_algebra P V hP hV hPV
  constructor
  · calc
      R * P = a • P + b • V := by
        rw [hR]; simp only [step, add_mul, smul_mul_assoc, one_mul, hKP]
      _ = (c * a + s * b) • P + (s * a - c * b) • V := by rw [h1, h2]
      _ = _ := by
        rw [hR]
        simp only [step, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
          mul_one, hPK, hVK, smul_neg]
        first | module
  · calc
      R * V = a • V - b • P := by
        rw [hR]; simp only [step, add_mul, smul_mul_assoc, one_mul, hKV, smul_neg, sub_eq_add_neg]
      _ = (c * a + s * b) • V - (s * a - c * b) • P := by rw [h1, h2]
      _ = _ := by
        rw [hR]
        simp only [step, sub_mul, mul_add, smul_mul_assoc, mul_smul_comm,
          mul_one, hPK, hVK, smul_neg]
        first | module

private theorem rotation_commutes_orthogonal (P V Q : Mat)
    (hPQ : P * Q = -(Q * P)) (hVQ : V * Q = -(Q * V)) (θ t : ℝ) :
    rotation (V * P) θ t * Q = Q * rotation (V * P) θ t := by
  have hKQ : V * P * Q = Q * (V * P) := by
    rw [mul_assoc, hPQ, mul_neg, ← mul_assoc, hVQ, neg_mul, neg_neg, mul_assoc]
  simp only [rotation, step, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, hKQ]

run_cmd recordBoundary "CLIFFORD_TWO_PLANE_MATRIX_ALGEBRA"

private theorem angle_derivs (θ t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.cos (s * θ)) (-Real.sin (t * θ) * θ) t ∧
    HasDerivAt (fun s : ℝ => Real.sin (s * θ)) (Real.cos (t * θ) * θ) t := by
  have h : HasDerivAt (fun s : ℝ => s * θ) θ t := by
    simpa only [one_mul, id_eq] using (hasDerivAt_id t).mul_const θ
  exact ⟨h.cos, h.sin⟩

private def position (p v : E5) (θ t : ℝ) : E5 :=
  Real.cos (t * θ) • p + Real.sin (t * θ) • v

private def direction (p v : E5) (θ t : ℝ) : E5 :=
  (-Real.sin (t * θ)) • p + Real.cos (t * θ) • v

private theorem position_deriv (p v : E5) (θ t : ℝ) :
    HasDerivAt (position p v θ) (θ • direction p v θ t) t := by
  obtain ⟨hc, hs⟩ := angle_derivs θ t
  have h := (hc.smul_const p).add (hs.smul_const v)
  change HasDerivAt (position p v θ)
    ((-Real.sin (t * θ) * θ) • p + (Real.cos (t * θ) * θ) • v) t at h
  convert h using 1
  unfold direction
  first | module

private theorem direction_deriv (p v : E5) (θ t : ℝ) :
    HasDerivAt (direction p v θ) ((-θ) • position p v θ t) t := by
  obtain ⟨hc, hs⟩ := angle_derivs θ t
  have h := (hs.neg.smul_const p).add (hc.smul_const v)
  change HasDerivAt (direction p v θ)
    ((-(Real.cos (t * θ) * θ)) • p + (-Real.sin (t * θ) * θ) • v) t at h
  convert h using 1
  unfold position
  first | module

private theorem track_deriv (p v w : E5) (θ m t : ℝ) :
    HasDerivAt (fun s : ℝ => w - m • v +
      m • (Real.cos (s * θ) • v - Real.sin (s * θ) • p))
      ((-(θ * m)) • position p v θ t) t := by
  have h := ((direction_deriv p v θ t).const_smul m).const_add (w - m • v)
  have hFunc (s : ℝ) : Real.cos (s * θ) • v - Real.sin (s * θ) • p = direction p v θ s := by
    unfold direction
    rw [neg_smul, sub_eq_add_neg, add_comm]
  simp_rw [hFunc]
  convert h using 1
  first | module

private theorem position_orthogonal (p v : E5)
    (hpp : inner ℝ p p = 1) (hvv : inner ℝ v v = 1)
    (hpv : inner ℝ p v = 0) (θ t : ℝ) :
    inner ℝ (position p v θ t) (position p v θ t) = 1 ∧
      inner ℝ (position p v θ t) (direction p v θ t) = 0 := by
  have hvp : inner ℝ v p = 0 := (real_inner_comm p v).trans hpv
  constructor
  · simp only [position, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hpp, hvv, hpv, hvp]
    nlinarith [Real.sin_sq_add_cos_sq (t * θ)]
  · simp only [position, direction, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hpp, hvv, hpv, hvp]
    ring

private theorem orthogonal_track_piece (p v w : E5)
    (hvv : inner ℝ v v = 1) (hpv : inner ℝ p v = 0) (hpw : inner ℝ p w = 0) :
    let q := w - inner ℝ v w • v;
    inner ℝ p q = 0 ∧ inner ℝ v q = 0 := by
  simp only [inner_sub_right, real_inner_smul_right, hpw, hpv, hvv, mul_zero, mul_one, sub_self, and_self]

run_cmd recordBoundary "NATIVE_SPHERE_POSITION_DERIVATIVES"

private def plusP (G : E5 →ₗ[ℝ] Mat) (p : S4) : Mat :=
  (1 / 2 : ℂ) • (1 + G (p : E5))

private def minusP (G : E5 →ₗ[ℝ] Mat) (p : S4) : Mat :=
  (1 / 2 : ℂ) • (1 - G (p : E5))

private def nativeC (G : E5 →ₗ[ℝ] Mat)
    (column : (p : S4) → TangentSpace (𝓡 4) p → E5)
    (p : S4) (u : TangentSpace (𝓡 4) p) : Mat :=
  G (p : E5) * G (column p u)

private def grassmann (G : E5 →ₗ[ℝ] Mat)
    (column : (p : S4) → TangentSpace (𝓡 4) p → E5)
    (p : S4) (u : TangentSpace (𝓡 4) p) : Mat :=
  (1 / 2 : ℂ) • nativeC G column p u

private theorem half_real_smul (θ : ℝ) (K : Mat) :
    (1 / 2 : ℂ) • (θ • (-K)) = (-(θ / 2) : ℝ) • K := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.neg_apply, Complex.real_smul]
  push_cast
  ring

private theorem great_circle_core
    (G : E5 →ₗ[ℝ] Mat)
    (hHerm : ∀ x : E5, (G x)ᴴ = G x)
    (hAnti : ∀ x y : E5, inner ℝ x y = 0 → G x * G y = -(G y * G x))
    (hSquare : ∀ x : E5, ‖x‖ = 1 → G x * G x = 1)
    (project : (p : S4) → E5 →L[ℝ] TangentSpace (𝓡 4) p)
    (column : (p : S4) → TangentSpace (𝓡 4) p → E5)
    (hProject : ∀ (p : S4) (z : E5), column p (project p z) =
      z - (inner ℝ (p : E5) z) • (p : E5))
    (hInverse : ∀ (p : S4) (u : TangentSpace (𝓡 4) p), project p (column p u) = u) :
  ∀ (p : S4) (v : E5) (θ : ℝ),
    ‖v‖ = 1 → inner ℝ (p : E5) v = 0 →
  let pos := fun t : ℝ => Real.cos (t * θ) • (p : E5) + Real.sin (t * θ) • v;
  let vel := fun t : ℝ => θ • (-(Real.sin (t * θ)) • (p : E5) + Real.cos (t * θ) • v);
  let spin := fun t : ℝ =>
    Real.cos (t * θ / 2) • (1 : Mat) + Real.sin (t * θ / 2) • (G v * G (p : E5));
  ∃ γ : ℝ → S4,
    (∀ t, (γ t : E5) = pos t) ∧ γ 0 = p ∧
    (∀ t, HasDerivAt (fun s : ℝ => (γ s : E5)) (vel t) t) ∧
    let u := fun t : ℝ => project (γ t) (vel t);
    let Λ := fun t : ℝ => grassmann G column (γ t) (u t);
    (∀ t, column (γ t) (u t) = vel t) ∧
    (∀ t, Λ t = (-(θ / 2) : ℝ) • (G v * G (p : E5))) ∧
    spin 0 = (1 : Mat) ∧
    (∀ t, HasDerivAt spin (-(Λ t * spin t)) t) ∧
    (∀ t, (spin t)ᴴ * spin t = (1 : Mat) ∧ spin t * (spin t)ᴴ = (1 : Mat)) ∧
    (∀ t, spin t * plusP G p = plusP G (γ t) * spin t ∧
      spin t * minusP G p = minusP G (γ t) * spin t) ∧
    (∀ W : ℝ → Mat, W 0 = (1 : Mat) →
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W (-(Λ t * W t)) (Icc (0 : ℝ) 1) t) →
      EqOn W spin (Icc (0 : ℝ) 1)) ∧
    ∀ w : E5, inner ℝ (p : E5) w = 0 →
    let m := inner ℝ v w;
    let tran := fun t : ℝ => w - m • v +
      m • (Real.cos (t * θ) • v - Real.sin (t * θ) • (p : E5));
    let Wnat := fun t : ℝ => project (γ t) (tran t);
    let wp := project p w;
    tran 0 = w ∧
    (∀ t, column (γ t) (Wnat t) = tran t ∧
      HasDerivAt tran ((-(θ * m) : ℝ) • (γ t : E5)) t ∧
      project (γ t) ((-(θ * m) : ℝ) • (γ t : E5)) = 0) ∧
    (∀ t, spin t * nativeC G column p wp =
      nativeC G column (γ t) (Wnat t) * spin t) ∧
    (inner ℝ v w = 0 → ∀ t, tran t = w) := by
  intro p v θ hv hpv pos vel spin
  let P := G (p : E5)
  let V := G v
  let K := V * P
  have hp : ‖(p : E5)‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
  have hpp : inner ℝ (p : E5) (p : E5) = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hP : P * P = 1 := hSquare (p : E5) hp
  have hV : V * V = 1 := hSquare v hv
  have hPV : P * V = -(V * P) := hAnti _ _ hpv
  have hKK : K * K = -1 := (gamma_frame_algebra P V hP hV hPV).1
  have hKAdj : Kᴴ = -K := by
    change (G v * G (p : E5))ᴴ = -(G v * G (p : E5))
    rw [Matrix.conjTranspose_mul, hHerm, hHerm]
    exact hPV
  have hPosSelf (t : ℝ) : inner ℝ (pos t) (pos t) = 1 :=
    (position_orthogonal (p : E5) v hpp hvv hpv θ t).1
  let γ (t : ℝ) : S4 := ⟨pos t, mem_sphere_zero_iff_norm.mpr (by
    have hn := real_inner_self_eq_norm_sq (pos t)
    rw [hPosSelf t] at hn
    nlinarith [norm_nonneg (pos t)])⟩
  have hγ (t : ℝ) : (γ t : E5) = pos t := rfl
  have hγ0 : γ 0 = p := by
    apply Subtype.ext
    change pos 0 = (p : E5)
    simp [pos]
  have hγderiv (t : ℝ) : HasDerivAt (fun s : ℝ => (γ s : E5)) (vel t) t :=
    position_deriv (p : E5) v θ t
  let u (t : ℝ) := project (γ t) (vel t)
  let Λ (t : ℝ) := grassmann G column (γ t) (u t)
  have hRead (q : S4) (z : E5) (hz : inner ℝ (q : E5) z = 0) : column q (project q z) = z := by
    rw [hProject, hz, zero_smul, sub_zero]
  have hNormal (q : S4) (b : ℝ) : project q (b • (q : E5)) = 0 := by
    have hqq : inner ℝ (q : E5) (q : E5) = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp q.property, one_pow]
    have hZeroColumn : column q (project q (b • (q : E5))) = 0 := by
      rw [hProject, real_inner_smul_right, hqq, mul_one, sub_self]
    have h := congrArg (project q) hZeroColumn
    rwa [hInverse, map_zero] at h
  have hU (t : ℝ) : column (γ t) (u t) = vel t := by
    apply hRead
    change inner ℝ (position (p : E5) v θ t) (θ • direction (p : E5) v θ t) = 0
    rw [real_inner_smul_right, (position_orthogonal (p : E5) v hpp hvv hpv θ t).2, mul_zero]
  have hPosG (t : ℝ) : G (γ t : E5) =
      Real.cos (t * θ) • P + Real.sin (t * θ) • V := by
    rw [hγ]
    dsimp only [pos]
    rw [map_add, map_smul, map_smul]
  have hΛ (t : ℝ) : Λ t = (-(θ / 2) : ℝ) • K := by
    change (1 / 2 : ℂ) • (G (γ t : E5) * G (column (γ t) (u t))) = _
    rw [hU, hPosG]
    dsimp only [vel]
    rw [map_smul, map_add, map_smul, map_smul, mul_smul_comm]
    have hsq : Real.cos (t * θ) ^ 2 + Real.sin (t * θ) ^ 2 = 1 := by
      rw [add_comm, Real.sin_sq_add_cos_sq]
    rw [gamma_velocity_product P V hP hV hPV _ _ hsq]
    exact half_real_smul θ K
  have hSpin (t : ℝ) : HasDerivAt spin (-(Λ t * spin t)) t := by
    rw [hΛ, smul_mul_assoc, neg_smul, neg_neg]
    exact rotation_deriv K hKK θ t
  have hRotP (t : ℝ) : spin t * P = G (γ t : E5) * spin t := by
    rw [hPosG]
    exact (rotation_intertwines P V hP hV hPV θ t).1
  have hRotV (t : ℝ) : spin t * V =
      (Real.cos (t * θ) • V - Real.sin (t * θ) • P) * spin t :=
    (rotation_intertwines P V hP hV hPV θ t).2
  refine ⟨γ, hγ, hγ0, hγderiv, hU, hΛ, rotation_initial K θ, hSpin,
    rotation_unitary K hKK hKAdj θ, ?_, ?_, ?_⟩
  · intro t
    constructor
    · simp only [plusP, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul]
      rw [hRotP]
    · simp only [minusP, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, one_mul]
      rw [hRotP]
  · intro W hW0 hW
    apply rotation_unique K hKK θ W hW0
    intro t ht
    have hd : HasDerivWithinAt W (-(Λ t * W t)) (Icc (0 : ℝ) 1) t := hW t ht
    rwa [hΛ, smul_mul_assoc, neg_smul, neg_neg] at hd
  · intro w hpw m tran Wnat wp
    let q := w - m • v
    have hq : inner ℝ (p : E5) q = 0 ∧ inner ℝ v q = 0 :=
      orthogonal_track_piece (p : E5) v w hvv hpv hpw
    have hTrack (t : ℝ) : tran t = q + m • direction (p : E5) v θ t := by
      dsimp only [tran, q, direction]
      rw [neg_smul, sub_eq_add_neg (Real.cos (t * θ) • v), add_comm
        (-(Real.sin (t * θ) • (p : E5)))]
    have hReadTrack (t : ℝ) : column (γ t) (Wnat t) = tran t := by
      apply hRead
      rw [hγ, hTrack, inner_add_right, real_inner_smul_right]
      change inner ℝ (position (p : E5) v θ t) q +
        m * inner ℝ (position (p : E5) v θ t) (direction (p : E5) v θ t) = 0
      rw [(position_orthogonal (p : E5) v hpp hvv hpv θ t).2, mul_zero, add_zero]
      simp only [position, inner_add_left, real_inner_smul_left, hq.1, hq.2, mul_zero, add_zero]
    have hTrackG (t : ℝ) : G (tran t) = G q +
        m • (Real.cos (t * θ) • V - Real.sin (t * θ) • P) := by
      dsimp only [tran, q]
      simp only [map_add, map_sub, map_smul]
      rfl
    have hWsplit : G w = G q + m • V := by
      dsimp only [q, V]
      rw [map_sub, map_smul, sub_add_cancel]
    have hRotQ (t : ℝ) : spin t * G q = G q * spin t :=
      rotation_commutes_orthogonal P V (G q) (hAnti _ _ hq.1) (hAnti _ _ hq.2) θ t
    have hRotW (t : ℝ) : spin t * G w = G (tran t) * spin t := by
      calc
        spin t * G w = spin t * G q + m • (spin t * V) := by
          rw [hWsplit, mul_add, mul_smul_comm]
        _ = G q * spin t + m • ((Real.cos (t * θ) • V -
            Real.sin (t * θ) • P) * spin t) := by
          rw [hRotQ, hRotV]
        _ = G (tran t) * spin t := by
          rw [hTrackG, add_mul, smul_mul_assoc]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [tran]
    · intro t
      exact ⟨hReadTrack t, track_deriv (p : E5) v w θ m t, hNormal (γ t) _⟩
    · intro t
      change spin t * (P * G (column p wp)) =
        (G (γ t : E5) * G (column (γ t) (Wnat t))) * spin t
      rw [show column p wp = w from hRead p w hpw, hReadTrack, ← mul_assoc,
        hRotP, mul_assoc, hRotW, ← mul_assoc]
    · intro hm t
      simp [tran, m, hm]

run_cmd recordBoundary "SAME_FULL_GREAT_CIRCLE_SPIN_AND_TANGENT_TRANSPORT"

private def gammaLinear : E5 →ₗ[ℝ] Mat where
  toFun := S4AmbientClifford.G
  map_add' x y := by
    simp [S4AmbientClifford.G, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp [S4AmbientClifford.G, Finset.smul_sum, smul_smul, Complex.ofReal_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ext j k
    simp [Complex.real_smul, Complex.ofReal_mul]

private theorem polar_clifford (x y : E5) :
    gammaLinear x * gammaLinear y + gammaLinear y * gammaLinear x =
      ((2 : ℂ) * (inner ℝ x y : ℂ)) • (1 : Mat) := by
  have h := S4AmbientClifford.ambient_clifford.1 x y
  simpa [gammaLinear, PiLp.inner_apply, Real.inner_apply, map_sum, mul_comm] using h

private theorem ambient_anticommutes (x y : E5) (h : inner ℝ x y = 0) :
    gammaLinear x * gammaLinear y = -(gammaLinear y * gammaLinear x) := by
  apply eq_neg_iff_add_eq_zero.mpr
  rw [polar_clifford, h]
  simp

private theorem ambient_unit_square (x : E5) (h : ‖x‖ = 1) :
    gammaLinear x * gammaLinear x = 1 := by
  have hi : inner ℝ x x = 1 := by rw [real_inner_self_eq_norm_sq, h, one_pow]
  have hh := polar_clifford x x
  rw [hi] at hh
  have htwo : (2 : ℂ) • (gammaLinear x * gammaLinear x) = (2 : ℂ) • (1 : Mat) := by
    rw [two_smul]
    simpa using hh
  have hs := congrArg (fun Q : Mat => (1 / 2 : ℂ) • Q) htwo
  simpa only [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] using hs

theorem the_original_spin_and_levi_civita_transport_follow_the_same_great_circle :
  let M := S4AmbientClifford.M;
  let G := S4AmbientClifford.G;
  ∀ (p : S4) (v : E5) (θ : ℝ),
    ‖v‖ = 1 → inner ℝ (p : E5) v = 0 →
  let pos := fun t : ℝ => Real.cos (t * θ) • (p : E5) + Real.sin (t * θ) • v;
  let vel := fun t : ℝ => θ • (-(Real.sin (t * θ)) • (p : E5) + Real.cos (t * θ) • v);
  let spin := fun t : ℝ =>
    Real.cos (t * θ / 2) • (1 : M) + Real.sin (t * θ / 2) • (G v * G (p : E5));
  ∃ γ : ℝ → S4,
    (∀ t, (γ t : E5) = pos t) ∧ γ 0 = p ∧
    (∀ t, HasDerivAt (fun s : ℝ => (γ s : E5)) (vel t) t) ∧
    let u := fun t : ℝ => S4NativeProjectedConnection.tangentProjection (γ t) (vel t);
    let Λ := fun t : ℝ => S4GrassmannConnection.connectionForm (γ t) (u t);
    (∀ t, S4OutwardNativeOrientation.ambientColumn (γ t) (u t) = vel t) ∧
    (∀ t, Λ t = (-(θ / 2) : ℝ) • (G v * G (p : E5))) ∧
    spin 0 = (1 : M) ∧
    (∀ t, HasDerivAt spin (-(Λ t * spin t)) t) ∧
    (∀ t, (spin t)ᴴ * spin t = (1 : M) ∧ spin t * (spin t)ᴴ = (1 : M)) ∧
    (∀ t, spin t * S4AmbientClifford.Pplus p = S4AmbientClifford.Pplus (γ t) * spin t ∧
      spin t * S4AmbientClifford.Pminus p = S4AmbientClifford.Pminus (γ t) * spin t) ∧
    (∀ W : ℝ → M, W 0 = (1 : M) →
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W (-(Λ t * W t)) (Icc (0 : ℝ) 1) t) →
      EqOn W spin (Icc (0 : ℝ) 1)) ∧
    ∀ w : E5, inner ℝ (p : E5) w = 0 →
    let m := inner ℝ v w;
    let tran := fun t : ℝ => w - m • v +
      m • (Real.cos (t * θ) • v - Real.sin (t * θ) • (p : E5));
    let Wnat := fun t : ℝ => S4NativeProjectedConnection.tangentProjection (γ t) (tran t);
    let wp := S4NativeProjectedConnection.tangentProjection p w;
    tran 0 = w ∧
    (∀ t, S4OutwardNativeOrientation.ambientColumn (γ t) (Wnat t) = tran t ∧
      HasDerivAt tran ((-(θ * m) : ℝ) • (γ t : E5)) t ∧
      S4NativeProjectedConnection.tangentProjection (γ t) ((-(θ * m) : ℝ) • (γ t : E5)) = 0) ∧
    (∀ t, spin t * S4NativeClifford.nativeClifford p wp =
      S4NativeClifford.nativeClifford (γ t) (Wnat t) * spin t) ∧
    (inner ℝ v w = 0 → ∀ t, tran t = w) := by
  exact great_circle_core gammaLinear S4AmbientClifford.ambient_clifford.2.1
    ambient_anticommutes ambient_unit_square S4NativeProjectedConnection.tangentProjection
    S4OutwardNativeOrientation.ambientColumn S4NativeProjectedConnection.projection_values.1
    S4NativeProjectedConnection.projection_values.2

run_cmd recordBoundary "EXACT_ORIGINAL_CLIFFORD_GRASSMANN_AND_PROJECTED_CONNECTION"

end KnotHolonomy.ProofExecution20261113.S4ActualGreatCircleSpinAndTangentTransport
