import HSPair
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Lean.Elab.Tactic.Omega

noncomputable section

open scoped BigOperators

namespace Knot036.Gaussian

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

theorem triangle_sum {E : Type*} [AddCommMonoid E] (N : ℕ) (a : ℕ → ℕ → E) :
    (∑ m ∈ Finset.range (N + 1), ∑ j ∈ Finset.range m, a j (m - j - 1)) =
      ∑ j ∈ Finset.range (N + 1), ∑ r ∈ Finset.range N, if j + r < N then a j r else 0 := by
  calc
    _ = ∑ p ∈ (Finset.range (N + 1)).sigma (fun m => Finset.range m),
        a p.2 (p.1 - p.2 - 1) :=
      Finset.sum_sigma' _ _ (fun m j => a j (m - j - 1))
    _ = ∑ p ∈ (Finset.range (N + 1)).sigma
        (fun j => (Finset.range N).filter (fun r => j + r < N)), a p.1 p.2 := by
      refine Finset.sum_nbij' (fun p => ⟨p.2, p.1 - p.2 - 1⟩)
        (fun p => ⟨p.1 + p.2 + 1, p.1⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨m, j⟩ hmj
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hmj ⊢
        obtain ⟨hm, hj⟩ := hmj
        exact ⟨by omega, by omega, by omega⟩
      · rintro ⟨j, r⟩ hjr
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hjr ⊢
        obtain ⟨hj, hr, hjr⟩ := hjr
        exact ⟨by omega, by omega⟩
      · rintro ⟨m, j⟩ hmj
        simp only [Finset.mem_sigma, Finset.mem_range] at hmj
        have hrebuild : j + (m - j - 1) + 1 = m := by
          obtain ⟨hm, hj⟩ := hmj
          omega
        change (⟨j + (m - j - 1) + 1, j⟩ : Sigma (fun _ : ℕ => ℕ)) = ⟨m, j⟩
        rw [hrebuild]
      · rintro ⟨j, r⟩ _
        have hrem : j + r + 1 - j - 1 = r := by omega
        change (⟨j, j + r + 1 - j - 1⟩ : Sigma (fun _ : ℕ => ℕ)) = ⟨j, r⟩
        rw [hrem]
      · intro p _
        rfl
    _ = _ := by
      rw [Finset.sum_sigma]
      exact Finset.sum_congr rfl (fun j _ => Finset.sum_filter (fun r => j + r < N) (a j))

#print axioms triangle_sum

end Knot036.Gaussian
end
