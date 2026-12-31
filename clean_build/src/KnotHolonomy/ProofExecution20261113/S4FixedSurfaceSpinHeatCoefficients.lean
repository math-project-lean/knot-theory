import KnotHolonomy.ProofExecution20261113.S4ProjectedFiniteSpinCurvatureContraction
import KnotHolonomy.ProofExecution20261113.S4FixedSurfaceNormalHeatLocalization
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4FixedSurfaceSpinHeatCoefficients

open Set Filter MeasureTheory Manifold KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology Manifold BigOperators Matrix Matrix.Norms.Elementwise

private abbrev SMat := S4AmbientClifford.M
private abbrev KMat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev W8Mat := Matrix ((Fin 2 ⊕ Fin 2) × Fin 2) ((Fin 2 ⊕ Fin 2) × Fin 2) ℂ

private theorem kronecker_mul_kronecker (A₁ A₂ : SMat) (B₁ B₂ : KMat) :
    Matrix.kronecker A₁ B₁ * Matrix.kronecker A₂ B₂ =
      Matrix.kronecker (A₁ * A₂) (B₁ * B₂) :=
  (Matrix.mul_kronecker_mul A₁ A₂ B₁ B₂).symm

private theorem trace_kronecker_eq (A : SMat) (B : KMat) :
    Matrix.trace (Matrix.kronecker A B) = Matrix.trace A * Matrix.trace B :=
  Matrix.trace_kronecker A B

private theorem G_single_one (k : Fin 5) :
    S4AmbientClifford.G (EuclideanSpace.single k (1 : ℝ)) = S4AmbientClifford.gam k := by
  simp only [S4AmbientClifford.G, EuclideanSpace.single, PiLp.single_apply]
  rw [Finset.sum_eq_single k]
  · simp only [↓reduceIte, Complex.ofReal_one, one_smul]
  · intro b _ hbk
    simp only [hbk, ↓reduceIte, Complex.ofReal_zero, zero_smul]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

private theorem clifford_sq (p : S4StereographicMetric.S4)
    (e : Fin 4 → TangentSpace (𝓡 4) p)
    (he : ∀ i j, S4StereographicMetric.roundInner p (e i) (e j) = if i = j then 1 else 0)
    (i : Fin 4) :
    S4NativeClifford.nativeClifford p (e i) * S4NativeClifford.nativeClifford p (e i) =
      -(1 : SMat) := by
  have h := (S4NativeClifford.native_clifford_contract.2.1 p (e i) (e i)).1
  rw [he i i] at h
  simp only [↓reduceIte, Complex.ofReal_one, mul_one] at h
  calc
    S4NativeClifford.nativeClifford p (e i) * S4NativeClifford.nativeClifford p (e i)
        = (1 / 2 : ℂ) • (S4NativeClifford.nativeClifford p (e i) *
              S4NativeClifford.nativeClifford p (e i) +
            S4NativeClifford.nativeClifford p (e i) *
              S4NativeClifford.nativeClifford p (e i)) := by
          first | module
    _ = (1 / 2 : ℂ) • ((-2 : ℂ) • (1 : SMat)) := by rw [h]
    _ = -(1 : SMat) := by
          rw [smul_smul]
          norm_num

private theorem clifford_anti (p : S4StereographicMetric.S4)
    (e : Fin 4 → TangentSpace (𝓡 4) p)
    (he : ∀ i j, S4StereographicMetric.roundInner p (e i) (e j) = if i = j then 1 else 0)
    {i j : Fin 4} (hij : i ≠ j) :
    S4NativeClifford.nativeClifford p (e i) * S4NativeClifford.nativeClifford p (e j) =
      -(S4NativeClifford.nativeClifford p (e j) * S4NativeClifford.nativeClifford p (e i)) := by
  have h := (S4NativeClifford.native_clifford_contract.2.1 p (e i) (e j)).1
  rw [he i j] at h
  simp only [hij, ↓reduceIte, Complex.ofReal_zero, mul_zero, zero_smul] at h
  exact eq_neg_of_add_eq_zero_left h

private theorem trace_zero_of_anticomm_sq_neg_one (A X : SMat)
    (hA : A * A = -(1 : SMat)) (hAX : A * X = -(X * A)) :
    Matrix.trace X = 0 := by
  have htr : Matrix.trace X = -Matrix.trace X := by
    calc
      Matrix.trace X = -Matrix.trace (A * (A * X)) := by
        conv_rhs => rw [← mul_assoc, hA, neg_mul, one_mul, Matrix.trace_neg, neg_neg]
      _ = -Matrix.trace ((A * X) * A) := by rw [Matrix.trace_mul_comm]
      _ = Matrix.trace (X * (A * A)) := by
        rw [hAX, neg_mul, Matrix.trace_neg, neg_neg, mul_assoc]
      _ = -Matrix.trace X := by rw [hA, mul_neg, mul_one, Matrix.trace_neg]
  have h2 : (2 : ℂ) * Matrix.trace X = 0 := by linear_combination htr
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private theorem gamma_anticomm_c (p : S4StereographicMetric.S4)
    (e : Fin 4 → TangentSpace (𝓡 4) p)
    (he : ∀ i j, S4StereographicMetric.roundInner p (e i) (e j) = if i = j then 1 else 0)
    (i : Fin 4) :
    let c := fun k : Fin 4 => S4NativeClifford.nativeClifford p (e k)
    let γ := -(c 0 * c 1 * c 2 * c 3)
    γ * c i = -(c i * γ) := by
  intro c γ
  have h10 : c 1 * c 0 = -(c 0 * c 1) := clifford_anti p e he (by decide)
  have h20 : c 2 * c 0 = -(c 0 * c 2) := clifford_anti p e he (by decide)
  have h30 : c 3 * c 0 = -(c 0 * c 3) := clifford_anti p e he (by decide)
  have h21 : c 2 * c 1 = -(c 1 * c 2) := clifford_anti p e he (by decide)
  have h31 : c 3 * c 1 = -(c 1 * c 3) := clifford_anti p e he (by decide)
  have h32 : c 3 * c 2 = -(c 2 * c 3) := clifford_anti p e he (by decide)
  dsimp only [γ]
  fin_cases i
  · calc
      -(c 0 * c 1 * c 2 * c 3) * c 0 = -(c 0 * c 1 * c 2 * (c 3 * c 0)) := by noncomm_ring
      _ = c 0 * c 1 * (c 2 * c 0) * c 3 := by rw [h30]; noncomm_ring
      _ = -(c 0 * (c 1 * c 0) * c 2 * c 3) := by rw [h20]; noncomm_ring
      _ = -(c 0 * -(c 0 * c 1 * c 2 * c 3)) := by rw [h10]; noncomm_ring
  · calc
      -(c 0 * c 1 * c 2 * c 3) * c 1 = -(c 0 * c 1 * c 2 * (c 3 * c 1)) := by noncomm_ring
      _ = c 0 * c 1 * (c 2 * c 1) * c 3 := by rw [h31]; noncomm_ring
      _ = -((c 0 * c 1) * c 1 * c 2 * c 3) := by rw [h21]; noncomm_ring
      _ = -(c 1 * -(c 0 * c 1 * c 2 * c 3)) := by
        have hstep : c 1 * (c 0 * c 1 * c 2 * c 3) = (c 1 * c 0) * c 1 * c 2 * c 3 := by
          noncomm_ring
        rw [mul_neg, hstep, h10]
        noncomm_ring
  · calc
      -(c 0 * c 1 * c 2 * c 3) * c 2 = -(c 0 * c 1 * c 2 * (c 3 * c 2)) := by noncomm_ring
      _ = c 0 * (c 1 * c 2) * c 2 * c 3 := by rw [h32]; noncomm_ring
      _ = -((c 0 * c 2) * c 1 * c 2 * c 3) := by
        have h12 : c 1 * c 2 = -(c 2 * c 1) := clifford_anti p e he (by decide)
        rw [h12]; noncomm_ring
      _ = -(c 2 * -(c 0 * c 1 * c 2 * c 3)) := by
        have h02 : c 0 * c 2 = -(c 2 * c 0) := clifford_anti p e he (by decide)
        rw [h02]; noncomm_ring
  · calc
      -(c 0 * c 1 * c 2 * c 3) * c 3 = -(c 0 * c 1 * (c 2 * c 3) * c 3) := by noncomm_ring
      _ = c 0 * (c 1 * c 3) * c 2 * c 3 := by
        have h23 : c 2 * c 3 = -(c 3 * c 2) := clifford_anti p e he (by decide)
        rw [h23]; noncomm_ring
      _ = -((c 0 * c 3) * c 1 * c 2 * c 3) := by
        have h13 : c 1 * c 3 = -(c 3 * c 1) := clifford_anti p e he (by decide)
        rw [h13]; noncomm_ring
      _ = -(c 3 * -(c 0 * c 1 * c 2 * c 3)) := by
        have h03 : c 0 * c 3 = -(c 3 * c 0) := clifford_anti p e he (by decide)
        rw [h03]; noncomm_ring

private theorem gamma_trace (p : S4StereographicMetric.S4)
    (e : Fin 4 → TangentSpace (𝓡 4) p)
    (he : ∀ i j, S4StereographicMetric.roundInner p (e i) (e j) = if i = j then 1 else 0) :
    let c := fun k : Fin 4 => S4NativeClifford.nativeClifford p (e k)
    Matrix.trace (-(c 0 * c 1 * c 2 * c 3)) = 0 := by
  intro c
  have h0 : c 0 * -(c 0 * c 1 * c 2 * c 3) = -(-(c 0 * c 1 * c 2 * c 3) * c 0) := by
    have h := gamma_anticomm_c p e he 0
    dsimp only at h
    rw [h, neg_neg]
  exact trace_zero_of_anticomm_sq_neg_one (c 0) (-(c 0 * c 1 * c 2 * c 3))
    (clifford_sq p e he 0) h0

private theorem gamma_pair_trace (p : S4StereographicMetric.S4)
    (e : Fin 4 → TangentSpace (𝓡 4) p)
    (he : ∀ i j, S4StereographicMetric.roundInner p (e i) (e j) = if i = j then 1 else 0)
    (i j : Fin 4) :
    let c := fun k : Fin 4 => S4NativeClifford.nativeClifford p (e k)
    Matrix.trace (-(c 0 * c 1 * c 2 * c 3) * (c i * c j)) = 0 := by
  intro c
  by_cases hij : i = j
  · subst hij
    rw [clifford_sq p e he i, mul_neg, mul_one, Matrix.trace_neg, gamma_trace p e he, neg_zero]
  · have ⟨k, hki, hkj⟩ : ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by
      fin_cases i <;> fin_cases j <;>
        first
        | exact ⟨0, by decide, by decide⟩
        | exact ⟨1, by decide, by decide⟩
        | exact ⟨2, by decide, by decide⟩
    let γ : SMat := -(c 0 * c 1 * c 2 * c 3)
    have hcomm : c k * (γ * (c i * c j)) = -((γ * (c i * c j)) * c k) := by
      have h1 : c k * γ = -(γ * c k) := by
        have h := gamma_anticomm_c p e he k
        dsimp only at h
        change γ * c k = -(c k * γ) at h
        rw [h, neg_neg]
      have h2 : c k * c i = -(c i * c k) := clifford_anti p e he hki
      have h3 : c k * c j = -(c j * c k) := clifford_anti p e he hkj
      calc
        c k * (γ * (c i * c j)) = (c k * γ) * c i * c j := by noncomm_ring
        _ = -(γ * (c k * c i) * c j) := by rw [h1]; noncomm_ring
        _ = γ * c i * (c k * c j) := by rw [h2]; noncomm_ring
        _ = -((γ * (c i * c j)) * c k) := by rw [h3]; noncomm_ring
    exact trace_zero_of_anticomm_sq_neg_one (c k) (γ * (c i * c j))
      (clifford_sq p e he k) hcomm

private theorem gamma_four_trace (p : S4StereographicMetric.S4)
    (e : Fin 4 → TangentSpace (𝓡 4) p)
    (he : ∀ i j, S4StereographicMetric.roundInner p (e i) (e j) = if i = j then 1 else 0) :
    let c := fun k : Fin 4 => S4NativeClifford.nativeClifford p (e k)
    Matrix.trace (-(c 0 * c 1 * c 2 * c 3) * (c 0 * c 1 * c 2 * c 3)) = -4 := by
  intro c
  have h10 : c 1 * c 0 = -(c 0 * c 1) := clifford_anti p e he (by decide)
  have h20 : c 2 * c 0 = -(c 0 * c 2) := clifford_anti p e he (by decide)
  have h30 : c 3 * c 0 = -(c 0 * c 3) := clifford_anti p e he (by decide)
  have h21 : c 2 * c 1 = -(c 1 * c 2) := clifford_anti p e he (by decide)
  have h31 : c 3 * c 1 = -(c 1 * c 3) := clifford_anti p e he (by decide)
  have h32 : c 3 * c 2 = -(c 2 * c 3) := clifford_anti p e he (by decide)
  have hsq : (c 0 * c 1 * c 2 * c 3) * (c 0 * c 1 * c 2 * c 3) = (1 : SMat) := by
    calc
      (c 0 * c 1 * c 2 * c 3) * (c 0 * c 1 * c 2 * c 3)
          = c 0 * c 1 * c 2 * (c 3 * c 0) * c 1 * c 2 * c 3 := by noncomm_ring
      _ = -(c 0 * c 1 * (c 2 * c 0) * c 3 * c 1 * c 2 * c 3) := by rw [h30]; noncomm_ring
      _ = c 0 * (c 1 * c 0) * c 2 * c 3 * c 1 * c 2 * c 3 := by rw [h20]; noncomm_ring
      _ = -((c 0 * c 0) * c 1 * c 2 * (c 3 * c 1) * c 2 * c 3) := by rw [h10]; noncomm_ring
      _ = -(c 1 * (c 2 * c 1) * c 3 * c 2 * c 3) := by
            rw [clifford_sq p e he 0, h31]; noncomm_ring
      _ = (c 1 * c 1) * c 2 * (c 3 * c 2) * c 3 := by rw [h21]; noncomm_ring
      _ = (c 2 * c 2) * (c 3 * c 3) := by rw [clifford_sq p e he 1, h32]; noncomm_ring
      _ = 1 := by rw [clifford_sq p e he 2, clifford_sq p e he 3]; noncomm_ring
  rw [neg_mul, hsq, Matrix.trace_neg, Matrix.trace_one]
  norm_num

theorem fixed_axis_actual_spin_lift_formula :
  let S := S4StereographicMetric.S4;
  let M := S4AmbientClifford.M;
  ∀ (p : S) (e : Fin 4 → TangentSpace (𝓡 4) p),
    p ∈ RoundS4CyclicGeometry.axis →
    S4OutwardNativeOrientation.ambientColumn p (e 2) = EuclideanSpace.single 3 (1 : ℝ) →
    S4OutwardNativeOrientation.ambientColumn p (e 3) = EuclideanSpace.single 4 (1 : ℝ) →
    (∀ i j, S4StereographicMetric.roundInner p (e i) (e j) = if i = j then 1 else 0) →
    let c := fun i : Fin 4 => S4NativeClifford.nativeClifford p (e i);
    ∀ θ : ℝ,
      S4AmbientClifford.U θ =
        (Real.cos (θ / 2) : ℂ) • (1 : M) + (Real.sin (θ / 2) : ℂ) • (c 2 * c 3) ∧
      S4AmbientClifford.U θ * c 0 = c 0 * S4AmbientClifford.U θ ∧
      S4AmbientClifford.U θ * c 1 = c 1 * S4AmbientClifford.U θ := by
  intro _S _M p e _hp he2 he3 he c θ
  have hc2 : c 2 = S4AmbientClifford.G p.1 * S4AmbientClifford.gam 3 := by
    dsimp only [c]
    rw [S4NativeClifford.nativeClifford, he2, G_single_one]
  have hc3 : c 3 = S4AmbientClifford.G p.1 * S4AmbientClifford.gam 4 := by
    dsimp only [c]
    rw [S4NativeClifford.nativeClifford, he3, G_single_one]
  have hGp_sq : S4AmbientClifford.G p.1 * S4AmbientClifford.G p.1 = (1 : SMat) :=
    (S4AmbientClifford.ambient_clifford.2.2 p).1
  have hGp_anti3 : S4AmbientClifford.gam 3 * S4AmbientClifford.G p.1 =
      -(S4AmbientClifford.G p.1 * S4AmbientClifford.gam 3) := by
    have hgrade := (S4NativeClifford.native_clifford_contract.2.1 p (e 2) (e 2)).2.2.1
    change S4AmbientClifford.G p.1 * c 2 = -(c 2 * S4AmbientClifford.G p.1) at hgrade
    rw [hc2] at hgrade
    have hleft := congrArg (fun X : SMat => S4AmbientClifford.G p.1 * X) hgrade
    calc
      S4AmbientClifford.gam 3 * S4AmbientClifford.G p.1
          = (S4AmbientClifford.G p.1 * S4AmbientClifford.G p.1) *
              (S4AmbientClifford.gam 3 * S4AmbientClifford.G p.1) := by
            rw [hGp_sq, one_mul]
      _ = -(S4AmbientClifford.G p.1 *
              (-(S4AmbientClifford.G p.1 * S4AmbientClifford.gam 3 * S4AmbientClifford.G p.1))) := by
            noncomm_ring
      _ = -(S4AmbientClifford.G p.1 *
              (S4AmbientClifford.G p.1 * (S4AmbientClifford.G p.1 * S4AmbientClifford.gam 3))) := by
            rw [← hleft]
      _ = -((S4AmbientClifford.G p.1 * S4AmbientClifford.G p.1) *
              (S4AmbientClifford.G p.1 * S4AmbientClifford.gam 3)) := by
            noncomm_ring
      _ = -(S4AmbientClifford.G p.1 * S4AmbientClifford.gam 3) := by
            rw [hGp_sq, one_mul]
  have hc23 : c 2 * c 3 = -(S4AmbientClifford.gam 3 * S4AmbientClifford.gam 4) := by
    rw [hc2, hc3]
    calc
      (S4AmbientClifford.G p.1 * S4AmbientClifford.gam 3) *
          (S4AmbientClifford.G p.1 * S4AmbientClifford.gam 4)
          = S4AmbientClifford.G p.1 *
              (S4AmbientClifford.gam 3 * S4AmbientClifford.G p.1) *
              S4AmbientClifford.gam 4 := by noncomm_ring
      _ = -((S4AmbientClifford.G p.1 * S4AmbientClifford.G p.1) *
              (S4AmbientClifford.gam 3 * S4AmbientClifford.gam 4)) := by
            rw [hGp_anti3]; noncomm_ring
      _ = -(S4AmbientClifford.gam 3 * S4AmbientClifford.gam 4) := by
            rw [hGp_sq, one_mul]
  have hU : S4AmbientClifford.U θ =
      (Real.cos (θ / 2) : ℂ) • (1 : SMat) + (Real.sin (θ / 2) : ℂ) • (c 2 * c 3) := by
    rw [hc23, smul_neg, ← sub_eq_add_neg]
    rfl
  have hcomm_c : ∀ k : Fin 4, k ≠ 2 → k ≠ 3 →
      S4AmbientClifford.U θ * c k = c k * S4AmbientClifford.U θ := by
    intro k hk2 hk3
    have h2k : c 2 * c k = -(c k * c 2) := clifford_anti p e he hk2.symm
    have h3k : c 3 * c k = -(c k * c 3) := clifford_anti p e he hk3.symm
    have h23k : (c 2 * c 3) * c k = c k * (c 2 * c 3) := by
      calc
        (c 2 * c 3) * c k = c 2 * (c 3 * c k) := by noncomm_ring
        _ = -((c 2 * c k) * c 3) := by rw [h3k]; noncomm_ring
        _ = c k * (c 2 * c 3) := by rw [h2k]; noncomm_ring
    rw [hU, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, h23k]
  exact ⟨hU, hcomm_c 0 (by decide) (by decide), hcomm_c 1 (by decide) (by decide)⟩

theorem fixed_surface_parallel_tangent_u0_supertrace_zero :
  let S := S4StereographicMetric.S4;
  let M := S4AmbientClifford.M;
  let K := Matrix (Fin 2) (Fin 2) ℂ;
  ∀ (p : S) (e : Fin 4 → TangentSpace (𝓡 4) p),
    p ∈ RoundS4CyclicGeometry.axis →
    S4OutwardNativeOrientation.ambientColumn p (e 2) = EuclideanSpace.single 3 (1 : ℝ) →
    S4OutwardNativeOrientation.ambientColumn p (e 3) = EuclideanSpace.single 4 (1 : ℝ) →
    (∀ i j, S4StereographicMetric.roundInner p (e i) (e j) = if i = j then 1 else 0) →
    let c := fun i : Fin 4 => S4NativeClifford.nativeClifford p (e i);
    let γ := -(c 0 * c 1 * c 2 * c 3);
    ∀ (θ : ℝ) (H : M) (B : K), H * c 0 = c 0 * H →
      Matrix.trace (Matrix.kronecker γ (1 : K) *
        Matrix.kronecker (S4AmbientClifford.U θ * H) B) = 0 := by
  intro _S _M _K p e hp he2 he3 he c γ θ H B hH
  rw [kronecker_mul_kronecker, one_mul, trace_kronecker_eq]
  have hUc0 : S4AmbientClifford.U θ * c 0 = c 0 * S4AmbientClifford.U θ :=
    (fixed_axis_actual_spin_lift_formula p e hp he2 he3 he θ).2.1
  have hγc0 : c 0 * γ = -(γ * c 0) := by
    have h := gamma_anticomm_c p e he 0
    dsimp only at h
    change γ * c 0 = -(c 0 * γ) at h
    rw [h, neg_neg]
  have hanti : c 0 * (γ * (S4AmbientClifford.U θ * H)) =
      -((γ * (S4AmbientClifford.U θ * H)) * c 0) := by
    calc
      c 0 * (γ * (S4AmbientClifford.U θ * H))
          = (c 0 * γ) * (S4AmbientClifford.U θ * H) := by noncomm_ring
      _ = -(γ * (c 0 * S4AmbientClifford.U θ) * H) := by rw [hγc0]; noncomm_ring
      _ = -(γ * S4AmbientClifford.U θ * (c 0 * H)) := by rw [← hUc0]; noncomm_ring
      _ = -((γ * (S4AmbientClifford.U θ * H)) * c 0) := by rw [← hH]; noncomm_ring
  have htr : Matrix.trace (γ * (S4AmbientClifford.U θ * H)) = 0 :=
    trace_zero_of_anticomm_sq_neg_one (c 0) (γ * (S4AmbientClifford.U θ * H))
      (clifford_sq p e he 0) hanti
  rw [htr, zero_mul]

theorem fixed_surface_u1_same_actual_curvature_supertrace :
  let S := S4StereographicMetric.S4;
  let K := Matrix (Fin 2) (Fin 2) ℂ;
  let W₈ := Matrix ((Fin 2 ⊕ Fin 2) × Fin 2) ((Fin 2 ⊕ Fin 2) × Fin 2) ℂ;
  ∀ (p : S) (e : Fin 4 → TangentSpace (𝓡 4) p),
    p ∈ RoundS4CyclicGeometry.axis →
    S4OutwardNativeOrientation.ambientColumn p (e 2) = EuclideanSpace.single 3 (1 : ℝ) →
    S4OutwardNativeOrientation.ambientColumn p (e 3) = EuclideanSpace.single 4 (1 : ℝ) →
    (∀ i j, S4StereographicMetric.roundInner p (e i) (e j) = if i = j then 1 else 0) →
    let c := fun i : Fin 4 => S4NativeClifford.nativeClifford p (e i);
    let γ := -(c 0 * c 1 * c 2 * c 3);
    let U := S4AmbientClifford.U;
    ∀ (θ : ℝ) (T : K) (F : Fin 4 → Fin 4 → K),
      let EF := ∑ i : Fin 4, ∑ j : Fin 4,
        if i < j then Matrix.kronecker (c i * c j) (F i j) else (0 : W₈);
      Matrix.trace (γ * U θ) = 0 ∧
      (∀ i j : Fin 4, i < j →
        Matrix.trace (γ * U θ * (-(c i * c j))) =
          if i = 0 ∧ j = 1 then 4 * (Real.sin (θ / 2) : ℂ) else 0) ∧
      Matrix.trace (Matrix.kronecker γ (1 : K) * Matrix.kronecker (U θ) T *
        (-(1 : W₈) - EF)) =
          4 * (Real.sin (θ / 2) : ℂ) * Matrix.trace (T * F 0 1) := by
  intro _S _K _W8 p e hp he2 he3 he c γ U θ T F EF
  have hU : U θ =
      (Real.cos (θ / 2) : ℂ) • (1 : SMat) + (Real.sin (θ / 2) : ℂ) • (c 2 * c 3) :=
    (fixed_axis_actual_spin_lift_formula p e hp he2 he3 he θ).1
  have h1 : Matrix.trace (γ * U θ) = 0 := by
    rw [hU, mul_add, Matrix.trace_add, mul_smul_comm, mul_smul_comm,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, mul_one,
      gamma_trace p e he, gamma_pair_trace p e he 2 3, mul_zero, mul_zero, add_zero]
  have h20 : c 2 * c 0 = -(c 0 * c 2) := clifford_anti p e he (by decide)
  have h30 : c 3 * c 0 = -(c 0 * c 3) := clifford_anti p e he (by decide)
  have h21 : c 2 * c 1 = -(c 1 * c 2) := clifford_anti p e he (by decide)
  have h31 : c 3 * c 1 = -(c 1 * c 3) := clifford_anti p e he (by decide)
  have h32 : c 3 * c 2 = -(c 2 * c 3) := clifford_anti p e he (by decide)
  have hd23_01 : Matrix.trace (γ * ((c 2 * c 3) * (c 0 * c 1))) = -4 := by
    have hprod : (c 2 * c 3) * (c 0 * c 1) = c 0 * c 1 * c 2 * c 3 := by
      calc
        (c 2 * c 3) * (c 0 * c 1) = c 2 * (c 3 * c 0) * c 1 := by noncomm_ring
        _ = -((c 2 * c 0) * (c 3 * c 1)) := by rw [h30]; noncomm_ring
        _ = -(c 0 * (c 2 * c 1) * c 3) := by rw [h20, h31]; noncomm_ring
        _ = c 0 * c 1 * c 2 * c 3 := by rw [h21]; noncomm_ring
    rw [hprod]
    exact gamma_four_trace p e he
  have hd23_02 : Matrix.trace (γ * ((c 2 * c 3) * (c 0 * c 2))) = 0 := by
    have hprod : (c 2 * c 3) * (c 0 * c 2) = c 0 * c 3 := by
      calc
        (c 2 * c 3) * (c 0 * c 2) = c 2 * (c 3 * c 0) * c 2 := by noncomm_ring
        _ = -((c 2 * c 0) * (c 3 * c 2)) := by rw [h30]; noncomm_ring
        _ = -(c 0 * (c 2 * c 2) * c 3) := by rw [h20, h32]; noncomm_ring
        _ = c 0 * c 3 := by rw [clifford_sq p e he 2]; noncomm_ring
    rw [hprod]
    exact gamma_pair_trace p e he 0 3
  have hd23_03 : Matrix.trace (γ * ((c 2 * c 3) * (c 0 * c 3))) = 0 := by
    have hprod : (c 2 * c 3) * (c 0 * c 3) = c 2 * c 0 := by
      calc
        (c 2 * c 3) * (c 0 * c 3) = c 2 * (c 3 * c 0) * c 3 := by noncomm_ring
        _ = -(c 2 * c 0 * (c 3 * c 3)) := by rw [h30]; noncomm_ring
        _ = c 2 * c 0 := by rw [clifford_sq p e he 3]; noncomm_ring
    rw [hprod]
    exact gamma_pair_trace p e he 2 0
  have hd23_12 : Matrix.trace (γ * ((c 2 * c 3) * (c 1 * c 2))) = 0 := by
    have hprod : (c 2 * c 3) * (c 1 * c 2) = c 1 * c 3 := by
      calc
        (c 2 * c 3) * (c 1 * c 2) = c 2 * (c 3 * c 1) * c 2 := by noncomm_ring
        _ = -((c 2 * c 1) * (c 3 * c 2)) := by rw [h31]; noncomm_ring
        _ = -(c 1 * (c 2 * c 2) * c 3) := by rw [h21, h32]; noncomm_ring
        _ = c 1 * c 3 := by rw [clifford_sq p e he 2]; noncomm_ring
    rw [hprod]
    exact gamma_pair_trace p e he 1 3
  have hd23_13 : Matrix.trace (γ * ((c 2 * c 3) * (c 1 * c 3))) = 0 := by
    have hprod : (c 2 * c 3) * (c 1 * c 3) = c 2 * c 1 := by
      calc
        (c 2 * c 3) * (c 1 * c 3) = c 2 * (c 3 * c 1) * c 3 := by noncomm_ring
        _ = -(c 2 * c 1 * (c 3 * c 3)) := by rw [h31]; noncomm_ring
        _ = c 2 * c 1 := by rw [clifford_sq p e he 3]; noncomm_ring
    rw [hprod]
    exact gamma_pair_trace p e he 2 1
  have hd23_23 : Matrix.trace (γ * ((c 2 * c 3) * (c 2 * c 3))) = 0 := by
    have hprod : (c 2 * c 3) * (c 2 * c 3) = -(1 : SMat) := by
      calc
        (c 2 * c 3) * (c 2 * c 3) = c 2 * (c 3 * c 2) * c 3 := by noncomm_ring
        _ = -((c 2 * c 2) * (c 3 * c 3)) := by rw [h32]; noncomm_ring
        _ = -(1 : SMat) := by rw [clifford_sq p e he 2, clifford_sq p e he 3]; noncomm_ring
    rw [hprod, mul_neg, mul_one, Matrix.trace_neg, gamma_trace p e he, neg_zero]
  have h2 : ∀ i j : Fin 4, i < j →
      Matrix.trace (γ * U θ * (-(c i * c j))) =
        if i = 0 ∧ j = 1 then 4 * (Real.sin (θ / 2) : ℂ) else 0 := by
    intro i j hij
    have hdecomp : Matrix.trace (γ * U θ * (-(c i * c j))) =
        -((Real.sin (θ / 2) : ℂ) * Matrix.trace (γ * ((c 2 * c 3) * (c i * c j)))) := by
      rw [hU, mul_neg, Matrix.trace_neg, mul_add, add_mul, Matrix.trace_add,
        mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, mul_one,
        mul_assoc γ (c 2 * c 3) (c i * c j),
        gamma_pair_trace p e he i j, mul_zero, zero_add]
    rw [hdecomp]
    fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · split_ifs with hc
      · change -((Real.sin (θ / 2) : ℂ) * Matrix.trace (γ * ((c 2 * c 3) * (c 0 * c 1)))) =
          4 * (Real.sin (θ / 2) : ℂ)
        rw [hd23_01]
        ring
      · exact absurd ⟨rfl, rfl⟩ hc
    · split_ifs with hc
      · exact absurd hc (by decide)
      · change -((Real.sin (θ / 2) : ℂ) * Matrix.trace (γ * ((c 2 * c 3) * (c 0 * c 2)))) = 0
        rw [hd23_02, mul_zero, neg_zero]
    · split_ifs with hc
      · exact absurd hc (by decide)
      · change -((Real.sin (θ / 2) : ℂ) * Matrix.trace (γ * ((c 2 * c 3) * (c 0 * c 3)))) = 0
        rw [hd23_03, mul_zero, neg_zero]
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · split_ifs with hc
      · exact absurd hc (by decide)
      · change -((Real.sin (θ / 2) : ℂ) * Matrix.trace (γ * ((c 2 * c 3) * (c 1 * c 2)))) = 0
        rw [hd23_12, mul_zero, neg_zero]
    · split_ifs with hc
      · exact absurd hc (by decide)
      · change -((Real.sin (θ / 2) : ℂ) * Matrix.trace (γ * ((c 2 * c 3) * (c 1 * c 3)))) = 0
        rw [hd23_13, mul_zero, neg_zero]
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · split_ifs with hc
      · exact absurd hc (by decide)
      · change -((Real.sin (θ / 2) : ℂ) * Matrix.trace (γ * ((c 2 * c 3) * (c 2 * c 3)))) = 0
        rw [hd23_23, mul_zero, neg_zero]
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
  have h3 : Matrix.trace (Matrix.kronecker γ (1 : KMat) * Matrix.kronecker (U θ) T *
      (-(1 : W8Mat) - EF)) = 4 * (Real.sin (θ / 2) : ℂ) * Matrix.trace (T * F 0 1) := by
    rw [kronecker_mul_kronecker, one_mul, mul_sub, Matrix.trace_sub,
      mul_neg, mul_one, Matrix.trace_neg, trace_kronecker_eq, h1, zero_mul, neg_zero, zero_sub]
    dsimp only [EF]
    rw [Finset.mul_sum, Matrix.trace_sum, ← Finset.sum_neg_distrib]
    have hinner : ∀ i : Fin 4,
        -Matrix.trace (Matrix.kronecker (γ * U θ) T *
          ∑ j : Fin 4, if i < j then Matrix.kronecker (c i * c j) (F i j) else (0 : W8Mat)) =
        ∑ j : Fin 4,
          if i = 0 ∧ j = 1 then 4 * (Real.sin (θ / 2) : ℂ) * Matrix.trace (T * F 0 1) else 0 := by
      intro i
      rw [Finset.mul_sum, Matrix.trace_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i < j
      · simp only [hij, ↓reduceIte]
        rw [kronecker_mul_kronecker, trace_kronecker_eq, ← neg_mul, ← Matrix.trace_neg, ← mul_neg]
        rw [h2 i j hij]
        by_cases h01 : i = 0 ∧ j = 1
        · rcases h01 with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte]
        · simp only [h01, ↓reduceIte, zero_mul]
      · have hnot01 : ¬(i = 0 ∧ j = 1) := by
          rintro ⟨rfl, rfl⟩
          exact hij (by decide)
        simp only [hij, hnot01, ↓reduceIte, mul_zero, Matrix.trace_zero, neg_zero]
    simp_rw [hinner]
    rw [Finset.sum_eq_single (0 : Fin 4)]
    · rw [Finset.sum_eq_single (1 : Fin 4)]
      · simp only [and_self, ↓reduceIte]
      · intro j _ hj1
        simp only [hj1, and_false, ↓reduceIte]
      · intro h1m
        exact (h1m (Finset.mem_univ 1)).elim
    · intro i _ hi0
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [hi0, false_and, ↓reduceIte]
    · intro h0m
      exact (h0m (Finset.mem_univ 0)).elim
  exact ⟨h1, h2, h3⟩

theorem fixed_surface_original_ordered_line_curvature_trace :
  let K := Matrix (Fin 2) (Fin 2) ℂ;
  ∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
    let d := fun θ : ℝ => !![Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ)), 0;
      0, Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ))];
    let g := d (2 * Real.pi / (ν : ℝ));
    ∀ (F : K), g * F = F * g → Matrix.trace F = 0 →
      g 0 0 ≠ g 1 1 ∧ F = Matrix.diagonal ![F 0 0, -(F 0 0)] ∧
      ∀ θ : ℝ, Matrix.trace (d θ * F) =
        (Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ)) -
          Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ))) * F 0 0 := by
  intro K
  dsimp only [K]
  intro ν ell hell0 hellν F hcomm htr
  let d : ℝ → KMat := fun θ => !![Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ)), 0;
    0, Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ))]
  let g : KMat := d (2 * Real.pi / (ν : ℝ))
  change g * F = F * g at hcomm
  change g 0 0 ≠ g 1 1 ∧ F = Matrix.diagonal ![F 0 0, -(F 0 0)] ∧
    ∀ θ : ℝ, Matrix.trace (d θ * F) =
      (Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ)) -
        Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ))) * F 0 0
  have hg00 : g 0 0 = Complex.exp (-Complex.I * (ell : ℂ) * ((2 * Real.pi / (ν : ℝ) : ℝ) : ℂ)) :=
    rfl
  have hg01 : g 0 1 = 0 := rfl
  have hg10 : g 1 0 = 0 := rfl
  have hg11 : g 1 1 = Complex.exp (Complex.I * (ell : ℂ) * ((2 * Real.pi / (ν : ℝ) : ℝ) : ℂ)) :=
    rfl
  have hgne : g 0 0 ≠ g 1 1 := by
    intro heq
    rw [hg00, hg11] at heq
    have hν_pos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast (lt_trans hell0 hellν)
    let φ : ℝ := (2 * (ell : ℝ)) * (2 * Real.pi / (ν : ℝ))
    have hφ_pos : 0 < φ := by
      have h2ell : (0 : ℝ) < 2 * (ell : ℝ) := by exact_mod_cast hell0
      dsimp only [φ]
      positivity
    have hφ_lt : φ < 2 * Real.pi := by
      have h2ell_lt : 2 * (ell : ℝ) < (ν : ℝ) := by exact_mod_cast hellν
      dsimp only [φ]
      rw [show (2 * (ell : ℝ)) * (2 * Real.pi / (ν : ℝ)) =
          ((2 * (ell : ℝ)) / (ν : ℝ)) * (2 * Real.pi) by ring]
      have hfrac : (2 * (ell : ℝ)) / (ν : ℝ) < 1 := (div_lt_one hν_pos).mpr h2ell_lt
      nlinarith [Real.pi_pos]
    have hexp1 : Complex.exp ((φ : ℂ) * Complex.I) = 1 := by
      have hmul := congrArg
        (fun z : ℂ => z * Complex.exp (Complex.I * (ell : ℂ) * ((2 * Real.pi / (ν : ℝ) : ℝ) : ℂ)))
        heq.symm
      simp only [← Complex.exp_add] at hmul
      have harg_rhs :
          -Complex.I * (ell : ℂ) * ((2 * Real.pi / (ν : ℝ) : ℝ) : ℂ) +
            Complex.I * (ell : ℂ) * ((2 * Real.pi / (ν : ℝ) : ℝ) : ℂ) = 0 := by ring
      have harg_lhs :
          Complex.I * (ell : ℂ) * ((2 * Real.pi / (ν : ℝ) : ℝ) : ℂ) +
            Complex.I * (ell : ℂ) * ((2 * Real.pi / (ν : ℝ) : ℝ) : ℂ) =
            (φ : ℂ) * Complex.I := by
        dsimp only [φ]
        push_cast
        ring
      rw [harg_lhs, harg_rhs, Complex.exp_zero] at hmul
      exact hmul
    have hcos : Real.cos φ = 1 := by
      have hre := congrArg Complex.re hexp1
      rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
      exact hre
    have hφ0 : φ = 0 :=
      (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) hφ_lt).mp hcos
    linarith
  have hF11 : F 1 1 = -(F 0 0) := by
    have ht := htr
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at ht
    linear_combination ht
  have hF01 : F 0 1 = 0 := by
    have h01 := congrArg (fun M : KMat => M 0 1) hcomm
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hg01, zero_mul, mul_zero,
      add_zero, zero_add] at h01
    have hfac : (g 0 0 - g 1 1) * F 0 1 = 0 := by linear_combination h01
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hgne)
  have hF10 : F 1 0 = 0 := by
    have h10 := congrArg (fun M : KMat => M 1 0) hcomm
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hg10, zero_mul, mul_zero,
      add_zero, zero_add] at h10
    have hfac : (g 1 1 - g 0 0) * F 1 0 = 0 := by linear_combination h10
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hgne.symm)
  have hF_diag : F = Matrix.diagonal ![F 0 0, -(F 0 0)] := by
    ext i j
    fin_cases i <;> fin_cases j
    · change F 0 0 = Matrix.diagonal ![F 0 0, -(F 0 0)] 0 0
      rw [Matrix.diagonal_apply_eq]
      rfl
    · change F 0 1 = Matrix.diagonal ![F 0 0, -(F 0 0)] 0 1
      rw [Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1)]
      exact hF01
    · change F 1 0 = Matrix.diagonal ![F 0 0, -(F 0 0)] 1 0
      rw [Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0)]
      exact hF10
    · change F 1 1 = Matrix.diagonal ![F 0 0, -(F 0 0)] 1 1
      rw [Matrix.diagonal_apply_eq]
      exact hF11
  refine ⟨hgne, hF_diag, ?_⟩
  intro θ
  have hd00 : d θ 0 0 = Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ)) := rfl
  have hd01 : d θ 0 1 = 0 := rfl
  have hd10 : d θ 1 0 = 0 := rfl
  have hd11 : d θ 1 1 = Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ)) := rfl
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
    hd00, hd01, hd10, hd11, hF01, hF10, hF11]
  ring

theorem round_nonidentity_matrix_heat_trace_coefficient.{u} :
  let S := S4StereographicMetric.S4;
  let M := S4AmbientClifford.M;
  let K := Matrix (Fin 2) (Fin 2) ℂ;
  let W₈ := Matrix ((Fin 2 ⊕ Fin 2) × Fin 2) ((Fin 2 ⊕ Fin 2) × Fin 2) ℂ;
  let W := ℝ × ℝ;
  let radius := fun (z : W) => Real.sqrt (z.1 ^ 2 + z.2 ^ 2);
  ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ],
    ∀ (ν ell r N : ℕ) (ε : ℝ), 0 < 2 * ell → 2 * ell < ν → 0 < r → r < ν → 1 ≤ N →
      0 < ε → ε < Real.pi / 2 →
    let θ := 2 * Real.pi * (r : ℝ) / (ν : ℝ);
    let s := Real.sin (θ / 2);
    let phase := fun (z : W) => 4 * (Real.arcsin (|s| * Real.sin (radius z))) ^ 2;
    let weighted := fun (t : ℝ) (a : X × W → ℂ) =>
      ∫ x, (if radius x.2 < ε then (Real.exp (- phase x.2 / (4 * t)) : ℂ) * a x else 0)
        ∂(μ.prod (volume : Measure W));
    let d := fun θ : ℝ => !![Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ)), 0;
      0, Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ))];
    ∀ (p : X → S) (e : ∀ x, Fin 4 → TangentSpace (𝓡 4) (p x)),
      (∀ x, p x ∈ RoundS4CyclicGeometry.axis) →
      (∀ x, S4OutwardNativeOrientation.ambientColumn (p x) (e x 2) = EuclideanSpace.single 3 (1 : ℝ)) →
      (∀ x, S4OutwardNativeOrientation.ambientColumn (p x) (e x 3) = EuclideanSpace.single 4 (1 : ℝ)) →
      (∀ x i j, S4StereographicMetric.roundInner (p x) (e x i) (e x j) = if i = j then 1 else 0) →
    let c := fun x (i : Fin 4) => S4NativeClifford.nativeClifford (p x) (e x i);
    let γ := fun x : X => -(c x 0 * c x 1 * c x 2 * c x 3);
    ∀ (F : X → Fin 4 → Fin 4 → K) (H : X × W → M) (B : X × W → K)
      (A : ℕ → X × W → ℂ) (m : ℤ) (remainder : ℝ → ℂ),
      (∀ x, d (2 * Real.pi / (ν : ℝ)) * F x 0 1 = F x 0 1 * d (2 * Real.pi / (ν : ℝ))) →
      (∀ x, Matrix.trace (F x 0 1) = 0) →
      (∀ z : X × W, H z * c z.1 0 = c z.1 0 * H z) →
      (∀ z : X × W, A 0 z = Matrix.trace (Matrix.kronecker (γ z.1) (1 : K) *
        Matrix.kronecker (S4AmbientClifford.U θ * H z) (B z))) →
      (∀ x : X, let EF := ∑ i : Fin 4, ∑ j : Fin 4,
        if i < j then Matrix.kronecker (c x i * c x j) (F x i j) else (0 : W₈);
        A 1 (x, (0 : W)) = Matrix.trace (Matrix.kronecker (γ x) (1 : K) *
          Matrix.kronecker (S4AmbientClifford.U θ) (d θ) * (-(1 : W₈) - EF))) →
      (∀ j, let a := A j; Measurable a ∧ (∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ z, ‖a z‖ ≤ M₀) ∧
        (∀ x : X, ContinuousAt (fun z : W => a (x, z)) (0 : W))) →
      Integrable (fun x => F x 0 1 0 0) μ →
      (Complex.I / (2 * (Real.pi : ℂ))) * (∫ x, F x 0 1 0 0 ∂μ) = (m : ℂ) →
      Tendsto remainder (𝓝[Set.Ioi 0] 0) (𝓝 0) →
      Tendsto (fun t : ℝ => remainder t + ∑ j ∈ Finset.Icc 0 N,
        (t : ℂ) ^ j / ((4 * (Real.pi : ℂ)) ^ 2 * (t : ℂ) ^ 2) * weighted t (A j))
        (𝓝[Set.Ioi 0] 0)
        (𝓝 (-(m : ℂ) * (Real.sin ((ell : ℝ) * θ) : ℂ) / (s : ℂ))) := by
  intro _S _M _K _W8 W radius X _ μ _ ν ell r N ε hell0 hellν hr0 hrν hN hε0 hεpi
    θ s phase weighted d p e hp he2 he3 he c γ F H B A m remainder
    hcomm htr hH hA0_eq hA1_eq hA hF_int hm hrem
  have hs : Real.sin (θ / 2) ≠ 0 := by
    have hν_pos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast (lt_trans hr0 hrν)
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr0
    have hr_lt : (r : ℝ) < (ν : ℝ) := by exact_mod_cast hrν
    have hθ2_eq : θ / 2 = Real.pi * ((r : ℝ) / (ν : ℝ)) := by
      dsimp only [θ]
      ring
    have hθ2_pos : 0 < θ / 2 := by
      rw [hθ2_eq]
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    have hθ2_lt : θ / 2 < Real.pi := by
      rw [hθ2_eq]
      have hfrac : (r : ℝ) / (ν : ℝ) < 1 := (div_lt_one hν_pos).mpr hr_lt
      nlinarith [Real.pi_pos]
    exact (Real.sin_pos_of_pos_of_lt_pi hθ2_pos hθ2_lt).ne'
  have hA0_zero : ∀ z : X × W, A 0 z = 0 := by
    intro z
    rw [hA0_eq z]
    exact fixed_surface_parallel_tangent_u0_supertrace_zero (p z.1) (e z.1)
      (hp z.1) (he2 z.1) (he3 z.1) (he z.1) θ (H z) (B z) (hH z)
  have hweighted0 : ∀ t : ℝ, weighted t (A 0) = 0 := by
    intro t
    dsimp only [weighted]
    have hfun : (fun x : X × W =>
        if radius x.2 < ε then (Real.exp (- phase x.2 / (4 * t)) : ℂ) * A 0 x else 0) =
        fun _ => (0 : ℂ) := by
      funext x
      rw [hA0_zero x, mul_zero, ite_self]
    rw [hfun, integral_zero]
  have hIcc : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : (0 : ℕ) ∉ Finset.Icc 1 N := by
    simp only [Finset.mem_Icc]
    omega
  have hfun_eq :
      (fun t : ℝ => remainder t + ∑ j ∈ Finset.Icc 0 N,
        (t : ℂ) ^ j / ((4 * (Real.pi : ℂ)) ^ 2 * (t : ℂ) ^ 2) * weighted t (A j)) =
      (fun t : ℝ => remainder t + ∑ j ∈ Finset.Icc 1 N,
        (t : ℂ) ^ j / ((4 * (Real.pi : ℂ)) ^ 2 * (t : ℂ) ^ 2) * weighted t (A j)) := by
    funext t
    rw [hIcc, Finset.sum_insert hnotmem, hweighted0 t, mul_zero, zero_add]
  have hA1_formula : ∀ x : X,
      A 1 (x, (0 : W)) =
        (4 * (s : ℂ)) *
          (Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ)) -
            Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ))) * F x 0 1 0 0 := by
    intro x
    have h3 := (fixed_surface_u1_same_actual_curvature_supertrace (p x) (e x)
      (hp x) (he2 x) (he3 x) (he x) θ (d θ) (F x)).2.2
    have h4 := (fixed_surface_original_ordered_line_curvature_trace ν ell hell0 hellν
      (F x 0 1) (hcomm x) (htr x)).2.2 θ
    have hA1x := hA1_eq x
    dsimp only at hA1x
    rw [hA1x, h3, h4]
    dsimp only [s]
    ring
  rw [hfun_eq]
  exact S4FixedSurfaceNormalHeatLocalization.round_nonidentity_fixed_surface_coefficient.{u}
    X μ θ ε ell N hs hε0 hεpi hN A (fun x => F x 0 1 0 0) m remainder hA hF_int hm hA1_formula hrem

end KnotHolonomy.ProofExecution20261113.S4FixedSurfaceSpinHeatCoefficients
