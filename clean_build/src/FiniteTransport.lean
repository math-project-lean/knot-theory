import GaussianTransport

/-! Polynomial Gaussian transport with arbitrary finite-dimensional or
componentwise coupling. The positive coefficient at step m is recovered
from strictly earlier coefficients, including all derivative corrections. -/
noncomputable section
namespace Knot036.Gaussian
open Finset
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 480000

variable {I : Type*}

def vectorTransport (m : ℕ) (p : I → Poly) : I → Poly :=
  fun i => transport m (p i)

theorem vector_surjective (m : ℕ) (hm : 0 < m) : Function.Surjective
    (vectorTransport (I := I) m) := by
  intro q
  choose p hp using fun i => transport_surjective m hm (q i)
  exact ⟨p,funext hp⟩

def initial (a : I → ℝ) : I → Poly := fun i => MvPolynomial.C (a i)

theorem initial_zero (a : I → ℝ) : vectorTransport 0 (initial a) = 0 := by
  funext i
  simp [vectorTransport, transport, initial, euler, laplace]

abbrev Corrections (I : Type*) := ℕ → (I → Poly) → I → Poly

def solved (N : ℕ) (L : Corrections I) (a : I → ℝ) (p : ℕ → I → Poly) : Prop :=
  p 0 = initial a ∧ ∀ m ≤ N, vectorTransport m (p m) +
    ∑ j ∈ range m, L (m-j-1) (p j) = 0

theorem finite_transport (L : Corrections I) (a : I → ℝ) (N : ℕ) :
    ∃ p : ℕ → I → Poly, solved N L a p := by
  induction N with
  | zero =>
    refine ⟨fun _ => initial a,rfl,?_⟩
    intro m hm
    have hm' : m = 0 := Nat.eq_zero_of_le_zero hm
    simp [hm',initial_zero]
  | succ N ih =>
    obtain ⟨p,hp0,hp⟩ := ih
    obtain ⟨q,hq⟩ := vector_surjective (N+1) (Nat.succ_pos N)
      (-(∑ j ∈ range (N+1), L (N+1-j-1) (p j)))
    let r : ℕ → I → Poly := fun m => if m = N+1 then q else p m
    have hstable (i : ℕ) (hi : i < N+1) : r i = p i := ite_eq_right hi.ne
    refine ⟨r,(hstable 0 (Nat.succ_pos _)).trans hp0,?_⟩
    intro m hm
    have he : (∑ j ∈ range m, L (m-j-1) (r j)) =
        ∑ j ∈ range m, L (m-j-1) (p j) := by
      refine sum_congr rfl (fun j hj => ?_)
      rw [hstable j ((mem_range.mp hj).trans_le hm)]
    rw [he]
    rcases lt_or_eq_of_le hm with lt | eq
    · rw [hstable m lt]
      exact hp m (Nat.le_of_lt_succ lt)
    · subst m
      rw [show r (N+1) = q by simp [r],hq,neg_add_cancel]

#print axioms finite_transport
end Knot036.Gaussian
end
