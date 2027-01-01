import FiniteCancellation

noncomputable section

open scoped BigOperators

namespace Knot036.Gaussian

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

structure Jet (I : Type*) where
  second : ℕ → I → I → Fin 4 → Fin 4 → Poly
  first : ℕ → I → I → Fin 4 → Poly
  potential : ℕ → I → I → Poly

def Jet.correct {I : Type*} [Fintype I] (J : Jet I) : Corrections I :=
  fun r p i => ∑ b,
    ((-(2 : ℝ)) • (∑ j, ∑ k, J.second r i b j k * grad j (grad k (p b))) +
      (2 : ℝ) • (∑ j, J.first r i b j * grad j (p b)) +
      (if r = 0 then 0 else (2 : ℝ) • (J.potential (r - 1) i b * p b)))

theorem packet_sum {ι : Type*} (s : Finset ι) (p : ι → Poly) (z : Fin 4 → ℝ) :
    packet (∑ i ∈ s, p i) z = ∑ i ∈ s, packet (p i) z := by
  simp only [packet, map_sum, Finset.mul_sum]

theorem packet_smul (c : ℝ) (p : Poly) (z : Fin 4 → ℝ) :
    packet (c • p) z = c * packet p z := by
  simp only [packet, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
  ring

theorem packet_mul (p q : Poly) (z : Fin 4 → ℝ) :
    packet (p * q) z = MvPolynomial.eval z p * packet q z := by
  simp only [packet, map_mul]
  ring

private theorem packet_zero (z : Fin 4 → ℝ) : packet 0 z = 0 := by
  simp only [packet, map_zero, mul_zero]

private theorem packet_add (p q : Poly) (z : Fin 4 → ℝ) :
    packet (p + q) z = packet p z + packet q z := by
  simp only [packet, map_add, mul_add]

theorem Jet.packet_correct {I : Type*} [Fintype I] (J : Jet I) (r : ℕ) (p : I → Poly)
    (i : I) (z : Fin 4 → ℝ) :
    packet (J.correct r p i) z =
      ∑ b, ((-(2 : ℝ)) * (∑ j, ∑ k,
          MvPolynomial.eval z (J.second r i b j k) * packet (grad j (grad k (p b))) z) +
        (2 : ℝ) * (∑ j, MvPolynomial.eval z (J.first r i b j) * packet (grad j (p b)) z) +
        (if r = 0 then 0 else
          (2 : ℝ) * MvPolynomial.eval z (J.potential (r - 1) i b) * packet (p b) z)) := by
  by_cases hr : r = 0 <;>
    simp only [Jet.correct, packet_sum, packet_add, packet_smul, packet_mul, packet_zero,
      hr, if_true, if_false, mul_assoc]

#print axioms Jet.correct
#print axioms packet_sum
#print axioms packet_smul
#print axioms packet_mul
#print axioms Jet.packet_correct

end Knot036.Gaussian
end
