import ClockFourier036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace Knot036.Membrane
open Topology
open Set
open Function
open scoped BigOperators

variable {V : Type} [AddCommGroup V] [Module ℂ V] (n : ℕ) [NeZero n]
open scoped BigOperators
def synthesize (v : Fin 2 → ℂ) (a : Fin n → ℂ) (u : Fin n → Fin 2 → V) :=
  ∑ j, ∑ i, (a j * v i) • u j i

theorem sum_clock (ζ : ℂ) (hroot : ζ^n=1) (hne : ζ ≠ 1) (hnorm : ‖ζ‖ = 1)
    (Q : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (u : Fin n → Fin 2 → V) (A : Fin 2 → Fin 2 → ℂ)
    (hQ : ∀ (j k : Fin n), 0 < j.val → 0 < k.val → ∀ i l,
      Q (u j i) (u k l) = circulant n (A i l) (A l i) j k)
    (v w : Fin 2 → ℂ) :
    let a := fun j : Fin n => ζ ^ j.val - 1
    Q (synthesize n v a u) (synthesize n w a u) =
      (n:ℂ) * ∑ i, ∑ l, star (v i) * ((1-ζ)*A i l+(1-ζ⁻¹)*A l i) * w l := by
  let a := fun j : Fin n => ζ ^ j.val - 1
  have term (i l : Fin 2) (j k : Fin n) :
      Q ((a j * v i) • u j i) ((a k * w l) • u k l) =
      star (v i) * (star (a j) * a k * circulant n (A i l) (A l i) j k) * w l := by
    by_cases hj : j.val = 0
    · simp [a,hj]
    by_cases hk : k.val = 0
    · simp [a,hk]
    rw [map_smulₛₗ Q, LinearMap.smul_apply, map_smul, hQ j k (Nat.pos_of_ne_zero hj) (Nat.pos_of_ne_zero hk)]
    simp only [starRingEnd_apply,smul_eq_mul,star_mul]
    ring
  have ex (b : Fin 2 → ℂ) : synthesize n b a u = ∑ i, ∑ j, (a j * b i) • u j i := Finset.sum_comm
  change Q (synthesize n v a u) (synthesize n w a u) = _
  rw [ex,ex,map_sum Q,LinearMap.sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [map_sum Q,LinearMap.sum_apply]
  simp only [map_sum,term,← Finset.sum_mul,← Finset.mul_sum]
  have ht : (∑ j, ∑ k, star (a j) * a k * circulant n (A i l) (A l i) j k) =
      (n:ℂ) * ((1-ζ)*A i l+(1-ζ⁻¹)*A l i) := clock_fourier _ _ hroot hne hnorm _ _
  rw [ht]
  ring

#print axioms synthesize
#print axioms sum_clock
end Knot036.Membrane
end
