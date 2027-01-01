import HomogeneousJet
import JetResidual

noncomputable section

open scoped BigOperators ContDiff

namespace Knot036.Gaussian

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1200000

variable {I : Type*}

def smoothJet
    (A : I → I → Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ)
    (B : I → I → Fin 4 → (Fin 4 → ℝ) → ℝ)
    (C : I → I → (Fin 4 → ℝ) → ℝ) : Jet I where
  second r i b j k := homogeneous (r + 1) (A i b j k)
  first r i b j := homogeneous r (B i b j)
  potential r i b := homogeneous r (C i b)

variable
  (A : I → I → Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ)
  (B : I → I → Fin 4 → (Fin 4 → ℝ) → ℝ)
  (C : I → I → (Fin 4 → ℝ) → ℝ)
  (U : Set (Fin 4 → ℝ)) (hU : IsOpen U) (h0 : 0 ∈ U) (hConv : Convex ℝ U)
  (L : ℝ) (hL : 0 ≤ L) (h : ℝ) (hh : 0 < h) (x : Fin 4 → ℝ) (hx : x ∈ U)

include hU h0 hConv hL hh hx

theorem smoothJet_second_remainder (i b : I) (j k : Fin 4)
    (hA0 : A i b j k 0 = 0) (hA : ContDiffOn ℝ ∞ (A i b j k) U)
    (hBound : ∀ z ∈ U, ‖iteratedFDeriv ℝ 6 (A i b j k) z‖ ≤ L) :
    |A i b j k x - (smoothJet A B C).secondApprox h x i b j k| ≤
      L * ∑ l, |x l| ^ 6 := by
  let q (r : ℕ) := h ^ r * MvPolynomial.eval (fun l => x l / h) (homogeneous r (A i b j k))
  have hZero : q 0 = 0 := by
    simp [q, homogeneous_zero, hA0]
  have hSum : (∑ r ∈ Finset.range (5 + 1), q r) = (smoothJet A B C).secondApprox h x i b j k := by
    rw [Finset.sum_range_succ', hZero, add_zero] <;> rfl
  have hTaylor := scaled_radial_taylor (A i b j k) U hU h0 hConv hA 5 L hL hBound h hh x hx
  change |A i b j k x - ∑ r ∈ Finset.range (5 + 1), q r| ≤ L * ∑ l, |x l| ^ 6 at hTaylor
  rw [hSum] at hTaylor
  exact hTaylor

theorem smoothJet_first_remainder (i b : I) (j : Fin 4)
    (hB : ContDiffOn ℝ ∞ (B i b j) U)
    (hBound : ∀ z ∈ U, ‖iteratedFDeriv ℝ 5 (B i b j) z‖ ≤ L) :
    |B i b j x - (smoothJet A B C).firstApprox h x i b j| ≤
      L * ∑ l, |x l| ^ 5 :=
  scaled_radial_taylor (B i b j) U hU h0 hConv hB 4 L hL hBound h hh x hx

theorem smoothJet_potential_remainder (i b : I)
    (hC : ContDiffOn ℝ ∞ (C i b) U)
    (hBound : ∀ z ∈ U, ‖iteratedFDeriv ℝ 4 (C i b) z‖ ≤ L) :
    |C i b x - (smoothJet A B C).potentialApprox h x i b| ≤
      L * ∑ l, |x l| ^ 4 := by
  let q (r : ℕ) := if r = 0 then 0 else
    h ^ (r - 1) * MvPolynomial.eval (fun l => x l / h) (homogeneous (r - 1) (C i b))
  have hSum : (smoothJet A B C).potentialApprox h x i b =
      ∑ r ∈ Finset.range 4,
        h ^ r * MvPolynomial.eval (fun l => x l / h) (homogeneous r (C i b)) := by
    change (∑ r ∈ Finset.range (4 + 1), q r) = _
    rw [Finset.sum_range_succ', show q 0 = 0 by simp [q], add_zero] <;>
      (apply Finset.sum_congr rfl; intro r _; simp [q])
  rw [hSum]
  exact scaled_radial_taylor (C i b) U hU h0 hConv hC 3 L hL hBound h hh x hx

omit hh hx

variable [Fintype I]

theorem smooth_column (a : I → ℝ)
    (hA0 : ∀ i b j k, A i b j k 0 = 0)
    (hA : ∀ i b j k, ContDiffOn ℝ ∞ (A i b j k) U)
    (hB : ∀ i b j, ContDiffOn ℝ ∞ (B i b j) U)
    (hC : ∀ i b, ContDiffOn ℝ ∞ (C i b) U)
    (hBoundA : ∀ i b j k, ∀ z ∈ U, ‖iteratedFDeriv ℝ 6 (A i b j k) z‖ ≤ L)
    (hBoundB : ∀ i b j, ∀ z ∈ U, ‖iteratedFDeriv ℝ 5 (B i b j) z‖ ≤ L)
    (hBoundC : ∀ i b, ∀ z ∈ U, ‖iteratedFDeriv ℝ 4 (C i b) z‖ ≤ L) :
    ∃ p : ℕ → I → Poly, solved 5 (smoothJet A B C).correct a p ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ (h : ℝ), 0 < h → h ≤ 1 → ∀ x ∈ U, ∀ i : I,
        |actualHeat (fun i b j k => A i b j k x) (fun i b j => B i b j x)
          (fun i b => C i b x) p h x i| ≤ M * Real.exp (-(∑ l, (x l / h) ^ 2) / 8) := by
  classical
  let J := smoothJet A B C
  obtain ⟨p, hp⟩ := finite_transport J.correct a 5
  choose R hR using fun i : I => J.actualHeat_decay p i L hL ⟨a, hp⟩
  refine ⟨p, hp, ∑ i, R i, Finset.sum_nonneg (fun i _ => (hR i).1), ?_⟩
  intro h hh hle x hx i
  have hRow := (hR i).2 h hh hle x
    (fun i b j k => A i b j k x) (fun i b j => B i b j x) (fun i b => C i b x)
    (fun b j k => smoothJet_second_remainder A B C U hU h0 hConv L hL h hh x hx i b j k
      (hA0 i b j k) (hA i b j k) (hBoundA i b j k))
    (fun b j => smoothJet_first_remainder A B C U hU h0 hConv L hL h hh x hx i b j
      (hB i b j) (hBoundB i b j))
    (fun b => smoothJet_potential_remainder A B C U hU h0 hConv L hL h hh x hx i b
      (hC i b) (hBoundC i b))
  exact hRow.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun b _ => (hR b).1) (Finset.mem_univ i)) (Real.exp_nonneg _))

#print axioms smoothJet
#print axioms smoothJet_second_remainder
#print axioms smoothJet_first_remainder
#print axioms smoothJet_potential_remainder
#print axioms smooth_column

end Knot036.Gaussian
end
