import TaylorColumn

noncomputable section

open scoped BigOperators

namespace Knot036.Gaussian

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 900000

variable {I : Type*} [Fintype I]

def Jet.term (J : Jet I) (r : ℕ) (p : I → Poly) (m : ℕ) (h : ℝ)
    (x : Fin 4 → ℝ) (i : I) : ℝ :=
  ∑ b, (-(h ^ (r + 1)) * (∑ j, ∑ k,
      MvPolynomial.eval (fun l => x l / h) (J.second r i b j k) *
        (scaled m (grad j (grad k (p b))) h x / h ^ 2)) +
    h ^ r * (∑ j, MvPolynomial.eval (fun l => x l / h) (J.first r i b j) *
      (scaled m (grad j (p b)) h x / h)) +
    (if r = 0 then 0 else h ^ (r - 1) *
      MvPolynomial.eval (fun l => x l / h) (J.potential (r - 1) i b) * scaled m (p b) h x))

private theorem term_scale (m r : ℕ) (h a b c : ℝ) (hh : h ≠ 0) :
    -(h ^ (r + 1)) * (h ^ m / h ^ 4 / h ^ 2 * a) +
        h ^ r * (h ^ m / h ^ 4 / h * b) +
        (if r = 0 then 0 else h ^ (r - 1) * (h ^ m / h ^ 4) * c) =
      h ^ (m + r + 1) * ((-(2 : ℝ)) * a + 2 * b + (if r = 0 then 0 else 2 * c)) /
        (2 * h ^ 6) := by
  by_cases hr : r = 0
  · subst r
    simp only [if_true, Nat.add_zero, pow_zero, pow_one, one_mul, add_zero]
    rw [pow_succ h m]
    field_simp [hh] <;> ring
  · simp only [if_neg hr]
    have hm : m + r + 1 = m + (r - 1) + 2 := by omega
    have h₁ : h ^ r = h ^ (r - 1) * h := by
      rw [← pow_succ, show r - 1 + 1 = r by omega]
    have h₂ : h ^ (r + 1) = h ^ (r - 1) * h ^ 2 := by
      rw [show r + 1 = r - 1 + 2 by omega, pow_add]
    rw [hm, pow_add h (m + (r - 1)) 2, pow_add h m (r - 1), h₁, h₂]
    field_simp [hh] <;> ring

theorem Jet.term_read (J : Jet I) (r : ℕ) (p : I → Poly) (m : ℕ) (h : ℝ)
    (x : Fin 4 → ℝ) (i : I) (hh : 0 < h) :
    J.term r p m h x i = h ^ (m + r + 1) * packet (J.correct r p i) (fun j => x j / h) /
      (2 * h ^ 6) := by
  let z : Fin 4 → ℝ := fun j => x j / h
  change J.term r p m h x i = h ^ (m + r + 1) * packet (J.correct r p i) z / (2 * h ^ 6)
  rw [J.packet_correct, Finset.mul_sum, Finset.sum_div]
  unfold Jet.term
  apply Finset.sum_congr rfl
  intro b _
  have hsecond : (∑ j, ∑ k,
      MvPolynomial.eval z (J.second r i b j k) * (scaled m (grad j (grad k (p b))) h x / h ^ 2)) =
      (h ^ m / h ^ 4 / h ^ 2) * ∑ j, ∑ k,
        MvPolynomial.eval z (J.second r i b j k) * packet (grad j (grad k (p b))) z := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [scaled, z, div_eq_mul_inv]
    ring
  have hfirst : (∑ j, MvPolynomial.eval z (J.first r i b j) * (scaled m (grad j (p b)) h x / h)) =
      (h ^ m / h ^ 4 / h) * ∑ j, MvPolynomial.eval z (J.first r i b j) * packet (grad j (p b)) z := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [scaled, z, div_eq_mul_inv]
    ring
  have hpotential : (if r = 0 then 0 else
      h ^ (r - 1) * MvPolynomial.eval z (J.potential (r - 1) i b) * scaled m (p b) h x) =
      (if r = 0 then 0 else h ^ (r - 1) * (h ^ m / h ^ 4) *
        (MvPolynomial.eval z (J.potential (r - 1) i b) * packet (p b) z)) := by
    by_cases hr : r = 0
    · simp only [if_pos hr]
    · simp only [if_neg hr, scaled, z]
      ring
  rw [hsecond, hfirst, hpotential]
  simpa only [mul_assoc] using
    term_scale m r h
      (∑ j, ∑ k, MvPolynomial.eval z (J.second r i b j k) * packet (grad j (grad k (p b))) z)
      (∑ j, MvPolynomial.eval z (J.first r i b j) * packet (grad j (p b)) z)
      (MvPolynomial.eval z (J.potential (r - 1) i b) * packet (p b) z)
      (ne_of_gt hh)

private theorem packet_add_error (p q : Poly) (z : Fin 4 → ℝ) :
    packet (p + q) z = packet p z + packet q z := by
  simp only [packet, map_add, mul_add]

theorem Jet.expansion (J : Jet I) (N : ℕ) (p : ℕ → I → Poly) (h : ℝ) (x : Fin 4 → ℝ)
    (i : I) (hh : 0 < h) :
    (1 / (2 * h)) * deriv (fun s => bundle N (fun m => p m i) s x) h -
        (∑ j, «partial» j («partial» j (bundle N (fun m => p m i) h)) x) +
        (∑ m ∈ Finset.range (N + 1), ∑ r ∈ Finset.range N, J.term r (p m) m h x i) =
      packet (error N J.correct p h i) (fun j => x j / h) / (2 * h ^ 6) := by
  let z : Fin 4 → ℝ := fun j => x j / h
  have hterms : (∑ m ∈ Finset.range (N + 1), ∑ r ∈ Finset.range N, J.term r (p m) m h x i) =
      (∑ m ∈ Finset.range (N + 1), ∑ r ∈ Finset.range N,
        h ^ (m + r + 1) * packet (J.correct r (p m) i) z) / (2 * h ^ 6) := by
    simp only [Finset.sum_div]
    exact Finset.sum_congr rfl (fun m _ =>
      Finset.sum_congr rfl (fun r _ => J.term_read r (p m) m h x i hh))
  have hpacket : packet (error N J.correct p h i) z =
      (∑ m ∈ Finset.range (N + 1), h ^ m * packet (transport m (p m i)) z) +
        (∑ m ∈ Finset.range (N + 1), ∑ r ∈ Finset.range N,
          h ^ (m + r + 1) * packet (J.correct r (p m) i) z) := by
    simp only [error, Pi.add_apply, Finset.sum_apply]
    change packet
      ((∑ m ∈ Finset.range (N + 1), (h ^ m) • transport m (p m i)) +
        ∑ m ∈ Finset.range (N + 1), ∑ r ∈ Finset.range N,
          (h ^ (m + r + 1)) • J.correct r (p m) i) z = _
    simp only [packet_add_error, packet_sum, packet_smul]
  rw [bundle_flat N (fun m => p m i) h x hh, hterms, hpacket, add_div]

#print axioms Jet.term
#print axioms Jet.term_read
#print axioms Jet.expansion

end Knot036.Gaussian
end
