import MatrixTransport
import FinitePart

noncomputable section

open Filter MeasureTheory Topology
open scoped BigOperators

namespace Knot036.Gaussian

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 900000

variable {I : Type*} [Fintype I]

def diagonalCoeff (P : ℕ → KernelMatrix I) (k : ℕ) : ℝ :=
  ∑ u, MvPolynomial.eval (0 : Fin 4 → ℝ) (P k u u)

def diagonalBundle (P : ℕ → KernelMatrix I) (h : ℝ) : ℝ :=
  ∑ u, bundle 5 (fun k => P k u u) h 0

private theorem scaled_at_origin (k : ℕ) (q : Poly) (h : ℝ) :
    scaled k q h 0 = h ^ k / h ^ 4 * MvPolynomial.eval (0 : Fin 4 → ℝ) q := by
  have hz : (fun j : Fin 4 => (0 : Fin 4 → ℝ) j / h) = 0 := by
    funext j
    simp
  unfold scaled
  rw [hz]
  simp [packet, bell]

private theorem diagonalBundle_powers (P : ℕ → KernelMatrix I) (h : ℝ) :
    diagonalBundle P h = ∑ k ∈ Finset.range 6, (h ^ k / h ^ 4) * diagonalCoeff P k := by
  simp only [diagonalBundle, bundle, scaled_at_origin]
  rw [Finset.sum_comm (s := (Finset.univ : Finset I)) (t := Finset.range 6)]
  simp only [diagonalCoeff, Finset.mul_sum]

private theorem six_term_laurent (c : ℕ → ℝ) (h : ℝ) (hh : h ≠ 0) :
    (∑ k ∈ Finset.range 6, (h ^ k / h ^ 4) * c k) =
      (∑ j ∈ Finset.range 5, c (4 - j) / h ^ j) + h * c 5 := by
  norm_num [Finset.sum_range_succ] <;> field_simp [hh] <;> ring

theorem diagonalBundle_expansion (P : ℕ → KernelMatrix I) (h : ℝ) (hh : 0 < h) :
    diagonalBundle P h =
      (∑ j ∈ Finset.range 5, diagonalCoeff P (4 - j) / h ^ j) + h * diagonalCoeff P 5 := by
  rw [diagonalBundle_powers]
  exact six_term_laurent (diagonalCoeff P) h (ne_of_gt hh)

section Integral

variable {α : Type*} [MeasurableSpace α]

def integratedDiagonalCoeff (μ : Measure α) (P : α → ℕ → KernelMatrix I) (ρ : α → ℝ)
    (k : ℕ) : ℝ :=
  ∫ x, ρ x * diagonalCoeff (P x) k ∂μ

def integratedDiagonalBundle (μ : Measure α) (P : α → ℕ → KernelMatrix I) (ρ : α → ℝ)
    (h : ℝ) : ℝ :=
  ∫ x, ρ x * diagonalBundle (P x) h ∂μ

theorem integratedDiagonalBundle_expansion (μ : Measure α) (P : α → ℕ → KernelMatrix I)
    (ρ : α → ℝ) (hi : ∀ k ≤ 5, Integrable (fun x => ρ x * diagonalCoeff (P x) k) μ)
    (h : ℝ) (hh : 0 < h) :
    integratedDiagonalBundle μ P ρ h =
      (∑ j ∈ Finset.range 5, integratedDiagonalCoeff μ P ρ (4 - j) / h ^ j) +
        h * integratedDiagonalCoeff μ P ρ 5 := by
  calc
    _ = ∫ x, ∑ k ∈ Finset.range 6, (h ^ k / h ^ 4) * (ρ x * diagonalCoeff (P x) k) ∂μ := by
      apply integral_congr_ae
      apply ae_of_all μ
      intro x
      change ρ x * diagonalBundle (P x) h = _
      rw [diagonalBundle_powers, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    _ = ∑ k ∈ Finset.range 6, ∫ x, (h ^ k / h ^ 4) * (ρ x * diagonalCoeff (P x) k) ∂μ :=
      integral_finsetSum _ (fun k hk =>
        (hi k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).const_mul (h ^ k / h ^ 4))
    _ = _ := by
      simpa only [integral_const_mul, integratedDiagonalCoeff] using
        six_term_laurent (integratedDiagonalCoeff μ P ρ) h (ne_of_gt hh)

end Integral

theorem signed_diagonal_finite_part {J Ω : Type*} {l : Filter Ω} [l.NeBot]
    (s : Finset J) (w : J → ℝ) (F : J → ℝ → ℝ) (c : J → ℕ → ℝ)
    (hexp : ∀ u ∈ s, ∀ h : ℝ, 0 < h →
      F u h = (∑ j ∈ Finset.range 5, c u (4 - j) / h ^ j) + h * c u 5)
    (h : Ω → ℝ) (hpos : ∀ᶠ z in l, 0 < h z) (hh : Tendsto h l (𝓝 0)) {L : ℝ}
    (hlim : Tendsto (fun z => ∑ u ∈ s, w u * F u (h z)) l (𝓝 L)) :
    (∑ u ∈ s, w u * c u 4) = L := by
  let A : ℕ → ℝ := fun j => ∑ u ∈ s, w u * c u (4 - j)
  let B := ∑ u ∈ s, w u * c u 5
  have hcombine (t : ℝ) (ht : 0 < t) :
      (∑ u ∈ s, w u * F u t) = (∑ j ∈ Finset.range 5, A j / t ^ j) + t * B := by
    have hpole : (∑ u ∈ s, w u * (∑ j ∈ Finset.range 5, c u (4 - j) / t ^ j)) =
        ∑ j ∈ Finset.range 5, A j / t ^ j := by
      simp only [A, Finset.mul_sum, Finset.sum_div]
      rw [Finset.sum_comm (s := s) (t := Finset.range 5)]
      simp only [div_eq_mul_inv, mul_assoc]
    have htail : (∑ u ∈ s, w u * (t * c u 5)) = t * B := by
      simp only [B, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun u _ => by ring)
    calc
      _ = ∑ u ∈ s, w u * ((∑ j ∈ Finset.range 5, c u (4 - j) / t ^ j) + t * c u 5) :=
        Finset.sum_congr rfl (fun u hu => congrArg (fun r => w u * r) (hexp u hu t ht))
      _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, hpole, htail]
  have heq : (fun z => (∑ u ∈ s, w u * F u (h z)) -
      ∑ j ∈ Finset.range 5, A j / (h z) ^ j) =ᶠ[l] fun z => h z * B := by
    filter_upwards [hpos] with z hz
    rw [hcombine (h z) hz]
    ring
  have htail : Tendsto (fun z => h z * B) l (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul] using hh.mul_const B
  have hne : ∀ᶠ z in l, h z ≠ 0 := hpos.mono (fun _ hz => ne_of_gt hz)
  have hf := (Knot036.ShortIndex.finite_part h hh hne _ hlim A 4 (htail.congr' heq.symm)).1
  simpa only [A, Nat.sub_zero] using hf

theorem diagonalBundle_finite_part {Ω : Type*} {l : Filter Ω} [l.NeBot]
    (P : ℕ → KernelMatrix I) (h : Ω → ℝ)
    (hpos : ∀ᶠ z in l, 0 < h z) (hh : Tendsto h l (𝓝 0)) {L : ℝ}
    (hlim : Tendsto (fun z => diagonalBundle P (h z)) l (𝓝 L)) :
    diagonalCoeff P 4 = L := by
  simpa only [Finset.sum_singleton, one_mul] using
    signed_diagonal_finite_part ({()} : Finset Unit) (fun _ => 1)
      (fun _ => diagonalBundle P) (fun _ => diagonalCoeff P)
      (fun _ _ t ht => diagonalBundle_expansion P t ht) h hpos hh
      (by simpa only [Finset.sum_singleton, one_mul] using hlim)

theorem integratedDiagonalBundle_finite_part {α Ω : Type*} [MeasurableSpace α]
    {l : Filter Ω} [l.NeBot] (μ : Measure α) (P : α → ℕ → KernelMatrix I) (ρ : α → ℝ)
    (hi : ∀ k ≤ 5, Integrable (fun x => ρ x * diagonalCoeff (P x) k) μ)
    (h : Ω → ℝ) (hpos : ∀ᶠ z in l, 0 < h z) (hh : Tendsto h l (𝓝 0)) {L : ℝ}
    (hlim : Tendsto (fun z => integratedDiagonalBundle μ P ρ (h z)) l (𝓝 L)) :
    integratedDiagonalCoeff μ P ρ 4 = L := by
  simpa only [Finset.sum_singleton, one_mul] using
    signed_diagonal_finite_part ({()} : Finset Unit) (fun _ => 1)
      (fun _ => integratedDiagonalBundle μ P ρ) (fun _ => integratedDiagonalCoeff μ P ρ)
      (fun _ _ t ht => integratedDiagonalBundle_expansion μ P ρ hi t ht) h hpos hh
      (by simpa only [Finset.sum_singleton, one_mul] using hlim)

#print axioms diagonalCoeff
#print axioms diagonalBundle
#print axioms diagonalBundle_expansion
#print axioms integratedDiagonalCoeff
#print axioms integratedDiagonalBundle
#print axioms integratedDiagonalBundle_expansion
#print axioms signed_diagonal_finite_part
#print axioms diagonalBundle_finite_part
#print axioms integratedDiagonalBundle_finite_part

end Knot036.Gaussian
end
