import PhysicalEntries
import PhysicalASDSymbol

noncomputable section

open scoped BigOperators Matrix Kronecker

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false

namespace IsSpin

variable {L M : FlatOp}

theorem add (h : IsSpin L) (k : IsSpin M) : IsSpin (L + M) := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨τ, hτ⟩ := k
  refine ⟨σ + τ, ?_⟩
  rw [fibreMatrix_add, hσ, hτ, Matrix.add_kronecker]

theorem neg (h : IsSpin L) : IsSpin (-L) := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨-σ, ?_⟩
  rw [fibreMatrix_neg, hσ]
  apply Matrix.ext
  rintro ⟨s, a⟩ ⟨t, b⟩
  simp only [Matrix.neg_apply, Matrix.kronecker_apply, neg_mul]

theorem sub (h : IsSpin L) (k : IsSpin M) : IsSpin (L - M) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem mul (h : IsSpin L) (k : IsSpin M) : IsSpin (L * M) := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨τ, hτ⟩ := k
  refine ⟨σ * τ, ?_⟩
  rw [fibreMatrix_mul, hσ, hτ, ← Matrix.mul_kronecker_mul, mul_one]

theorem smul (h : IsSpin L) (r : ℝ) : IsSpin (r • L) := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨r • σ, ?_⟩
  rw [fibreMatrix_smul, hσ, Matrix.smul_kronecker]

theorem adjoint (h : IsSpin L) : IsSpin L.adjoint := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σᵀ, ?_⟩
  rw [fibreMatrix_adjoint, hσ]
  apply Matrix.ext
  rintro ⟨s, a⟩ ⟨t, b⟩
  simp only [Matrix.transpose_apply, Matrix.kronecker_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst b
    rfl
  · simp only [hab, Ne.symm hab, if_false]

theorem zero : IsSpin (0 : FlatOp) := by
  refine ⟨0, ?_⟩
  rw [fibreMatrix_zero, Matrix.zero_kronecker]

theorem one : IsSpin (1 : FlatOp) := by
  refine ⟨1, ?_⟩
  rw [fibreMatrix_one, Matrix.one_kronecker_one]

theorem sum {ι : Type*} (s : Finset ι) (F : ι → FlatOp) (h : ∀ i ∈ s, IsSpin (F i)) :
    IsSpin (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using IsSpin.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem commute (h : IsSpin L) (C : ColOp) : L * spread C = spread C * L := by
  obtain ⟨σ, hσ⟩ := h
  apply fibreMatrix_injective
  simp only [fibreMatrix_mul, hσ, fibreMatrix_spread, ← Matrix.mul_kronecker_mul, mul_one, one_mul]

theorem blocks (h : IsSpin L) (s t : Fin 4) (a b : Fin 3) :
    fibreMatrix L (s, a) (t, b) =
      if a = b then fibreMatrix L (s, 0) (t, 0) else 0 := by
  obtain ⟨σ, hσ⟩ := h
  simp only [hσ, Matrix.kronecker_apply, Matrix.one_apply]
  by_cases hab : a = b <;> simp [hab]

end IsSpin

theorem spread_one : spread (1 : ColOp) = (1 : FlatOp) := by
  apply fibreMatrix_injective
  rw [fibreMatrix_spread, colourMatrix_one, fibreMatrix_one, Matrix.one_kronecker_one]

theorem spread_mul (C D : ColOp) : spread (C * D) = spread C * spread D := by
  apply fibreMatrix_injective
  simp only [fibreMatrix_spread, colourMatrix_mul, fibreMatrix_mul, ← Matrix.mul_kronecker_mul, one_mul]

theorem spread_adjoint (C : ColOp) : spread C.adjoint = (spread C).adjoint := by
  apply fibreMatrix_injective
  simp only [fibreMatrix_spread, colourMatrix_adjoint, fibreMatrix_adjoint]
  apply Matrix.ext
  rintro ⟨s, a⟩ ⟨t, b⟩
  simp only [Matrix.transpose_apply, Matrix.kronecker_apply, Matrix.one_apply]
  by_cases hst : s = t
  · subst t
    rfl
  · simp only [hst, Ne.symm hst, if_false]

#print axioms IsSpin.add
#print axioms IsSpin.sub
#print axioms IsSpin.mul
#print axioms IsSpin.neg
#print axioms IsSpin.smul
#print axioms IsSpin.adjoint
#print axioms IsSpin.zero
#print axioms IsSpin.one
#print axioms IsSpin.sum
#print axioms IsSpin.commute
#print axioms IsSpin.blocks
#print axioms spread_one
#print axioms spread_mul
#print axioms spread_adjoint

end Knot036.Chart
end
