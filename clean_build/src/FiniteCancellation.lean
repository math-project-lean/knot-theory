import TaylorTriangle
import FiniteTransport

/-! A finite parametrix can be tested without extending its formal series.
This exact factorization keeps every term at the truncation edge. -/
noncomputable section
namespace Knot036.Gaussian
open Finset
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 870000

variable {I : Type*}

def error (N : ℕ) (L : Corrections I) (p : ℕ → I → Poly) (h : ℝ) : I → Poly :=
  (∑ m ∈ range (N+1), (h^m) • vectorTransport m (p m)) +
    ∑ j ∈ range (N+1), ∑ r ∈ range N, (h^(j+r+1)) • L r (p j)

def high (N : ℕ) (L : Corrections I) (p : ℕ → I → Poly) (h : ℝ) : I → Poly :=
  ∑ j ∈ range (N+1), ∑ r ∈ range N, if j+r < N then 0 else (h^(j+r-N)) • L r (p j)

theorem factorization {N : ℕ} {L : Corrections I} {a : I → ℝ}
    {p : ℕ → I → Poly} (hs : solved N L a p) (h : ℝ) :
    error N L p h = h^(N+1) • high N L p h := by
  let term := fun j r : ℕ => h^(j+r+1) • L r (p j)
  have hlow : (∑ m ∈ range (N+1), (h^m) • vectorTransport m (p m)) +
      (∑ j ∈ range (N+1), ∑ r ∈ range N, if j+r < N then term j r else 0) = 0 := by
    rw [← triangle_sum N term,← sum_add_distrib]
    apply sum_eq_zero
    intro m hm
    have he : (∑ j ∈ range m, term j (m-j-1)) =
        (h^m) • ∑ j ∈ range m, L (m-j-1) (p j) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have lt := mem_range.mp hj
      dsimp [term]
      rw [show j+(m-j-1)+1 = m by omega]
    rw [he,← smul_add,hs.2 m (Nat.le_of_lt_succ (mem_range.mp hm)),smul_zero]
  have hall : (∑ j ∈ range (N+1), ∑ r ∈ range N, term j r) =
      (∑ j ∈ range (N+1), ∑ r ∈ range N, if j+r < N then term j r else 0) +
      h^(N+1) • high N L p h := by
    unfold high
    rw [Finset.smul_sum,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [Finset.smul_sum,← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    split_ifs with he
    · rw [smul_zero,add_zero]
    · rw [zero_add,smul_smul,← pow_add,show N+1+(j+r-N) = j+r+1 by omega]
  unfold error
  rw [hall,← add_assoc,hlow,zero_add]

theorem residual_exists (N : ℕ) (L : Corrections I) (a : I → ℝ) :
    ∃ p : ℕ → I → Poly, p 0 = initial a ∧
      ∀ h : ℝ, error N L p h = h^(N+1) • high N L p h := by
  obtain ⟨p,hp⟩ := finite_transport L a N
  exact ⟨p,hp.1, factorization hp⟩

#print axioms factorization
#print axioms residual_exists
end Knot036.Gaussian
end
