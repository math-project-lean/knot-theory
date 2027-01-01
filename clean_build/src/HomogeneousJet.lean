import RadialTaylor
import Mathlib.LinearAlgebra.Pi

noncomputable section

open scoped BigOperators ContDiff

namespace Knot036.Gaussian

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 900000

def homogeneous (k : ℕ) (f : (Fin 4 → ℝ) → ℝ) : Poly :=
  ∑ σ : Fin k → Fin 4,
    MvPolynomial.C ((k.factorial : ℝ)⁻¹ *
      iteratedFDeriv ℝ k f 0 (fun j => Pi.single (σ j) 1)) *
    ∏ j : Fin k, MvPolynomial.X (σ j)

theorem homogeneous_eval (k : ℕ) (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    MvPolynomial.eval x (homogeneous k f) =
      (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k f 0 (fun _ => x) := by
  classical
  let A := iteratedFDeriv ℝ k f 0
  let e (i : Fin 4) : Fin 4 → ℝ := Pi.single i 1
  have hSingle (i : Fin 4) : x i • e i = Pi.single i (x i) := by
    let L := LinearMap.single ℝ (fun _ : Fin 4 => ℝ) i
    change x i • L 1 = L (x i)
    rw [← map_smul, smul_eq_mul, mul_one]
  have hBasis : (∑ i, x i • e i) = x := by
    simp only [hSingle]
    exact LinearMap.sum_single_apply (φ := fun _ : Fin 4 => ℝ) x
  have hExpand : A (fun _ => x) =
      ∑ σ : Fin k → Fin 4, (∏ j, x (σ j)) * A (fun j => e (σ j)) := by
    calc
      _ = A (fun _ => ∑ i, x i • e i) := by rw [hBasis]
      _ = ∑ σ : Fin k → Fin 4, A (fun j => x (σ j) • e (σ j)) :=
        A.map_sum (fun (_ : Fin k) i => x i • e i)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro σ _
        simpa only [smul_eq_mul] using
          A.map_smul_univ (fun j => x (σ j)) (fun j => e (σ j))
  change MvPolynomial.eval x (homogeneous k f) = (k.factorial : ℝ)⁻¹ * A (fun _ => x)
  simp only [homogeneous, map_sum, map_mul, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X]
  rw [hExpand, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  change ((k.factorial : ℝ)⁻¹ * A (fun j => e (σ j))) * (∏ j, x (σ j)) =
    (k.factorial : ℝ)⁻¹ * ((∏ j, x (σ j)) * A (fun j => e (σ j)))
  ring

theorem homogeneous_zero (f : (Fin 4 → ℝ) → ℝ) :
    homogeneous 0 f = MvPolynomial.C (f 0) := by
  classical
  let σ₀ : Fin 0 → Fin 4 := fun i => Fin.elim0 i
  have hσ : (Finset.univ : Finset (Fin 0 → Fin 4)) = {σ₀} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact funext (fun i => Fin.elim0 i)
  rw [homogeneous, hσ, Finset.sum_singleton]
  simp [iteratedFDeriv_zero_apply]

theorem homogeneous_scaled (k : ℕ) (f : (Fin 4 → ℝ) → ℝ) (h : ℝ) (hh : 0 < h)
    (x : Fin 4 → ℝ) :
    h ^ k * MvPolynomial.eval (fun j => x j / h) (homogeneous k f) =
      (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k f 0 (fun _ => x) := by
  let A := iteratedFDeriv ℝ k f 0
  let y : Fin 4 → ℝ := fun j => x j / h
  have hy : y = h⁻¹ • x := by
    funext j
    change x j / h = h⁻¹ * x j
    rw [div_eq_mul_inv, mul_comm]
  have hScale : A (fun _ => y) = (h⁻¹) ^ k * A (fun _ => x) := by
    rw [hy]
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
      A.map_smul_univ (fun _ : Fin k => h⁻¹) (fun _ => x)
  change h ^ k * MvPolynomial.eval y (homogeneous k f) =
    (k.factorial : ℝ)⁻¹ * A (fun _ => x)
  calc
    _ = h ^ k * ((k.factorial : ℝ)⁻¹ * A (fun _ => y)) :=
      congrArg (fun t : ℝ => h ^ k * t) (homogeneous_eval k f y)
    _ = (h ^ k * (h⁻¹) ^ k) * ((k.factorial : ℝ)⁻¹ * A (fun _ => x)) := by
      rw [hScale]
      ring
    _ = _ := by rw [← mul_pow, mul_inv_cancel₀ hh.ne', one_pow, one_mul]

theorem scaled_radial_taylor (f : (Fin 4 → ℝ) → ℝ) (U : Set (Fin 4 → ℝ))
    (hU : IsOpen U) (h0 : 0 ∈ U) (hConv : Convex ℝ U) (hf : ContDiffOn ℝ ∞ f U)
    (n : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hBound : ∀ z ∈ U, ‖iteratedFDeriv ℝ (n + 1) f z‖ ≤ M)
    (h : ℝ) (hh : 0 < h) (x : Fin 4 → ℝ) (hx : x ∈ U) :
    |f x - ∑ k ∈ Finset.range (n + 1),
        h ^ k * MvPolynomial.eval (fun j => x j / h) (homogeneous k f)| ≤
      M * ∑ j, |x j| ^ (n + 1) := by
  have hSum : (∑ k ∈ Finset.range (n + 1),
      h ^ k * MvPolynomial.eval (fun j => x j / h) (homogeneous k f)) =
      ∑ k ∈ Finset.range (n + 1),
        (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k f 0 (fun _ => x) :=
    Finset.sum_congr rfl (fun k _ => homogeneous_scaled k f h hh x)
  rw [hSum]
  exact radial_taylor f U hU h0 hConv hf n M hM hBound x hx

#print axioms homogeneous
#print axioms homogeneous_eval
#print axioms homogeneous_zero
#print axioms homogeneous_scaled
#print axioms scaled_radial_taylor

end Knot036.Gaussian
end
