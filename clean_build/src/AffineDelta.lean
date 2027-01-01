import AffineRows
import SynchronousTwist

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1400000

open scoped BigOperators

namespace Knot036.Gaussian

variable {S I : Type*} [Fintype S] [Fintype I] [DecidableEq I]

private theorem pure_apply_two (J : Jet (S × I)) (P : KernelMatrix S)
    (s t : S) (i : I) :
    applyRows J.correct 2 (spinLift P) (s, i) (t, i) =
      ∑ q : S, ((-(2 : ℝ)) •
          (∑ j, ∑ k, J.second 2 (s, i) (q, i) j k * grad j (grad k (P q t))) +
        (2 : ℝ) • (∑ j, J.first 2 (s, i) (q, i) j * grad j (P q t)) +
        (2 : ℝ) • (J.potential 1 (s, i) (q, i) * P q t)) := by
  have hZero (j : Fin 4) : grad j 0 = 0 := by simp [grad]
  simp only [applyRows, Jet.correct, Fintype.sum_prod_type, show (2 : ℕ) ≠ 0 by decide,
    if_false, show (2 : ℕ) - 1 = 1 by decide]
  apply Finset.sum_congr rfl
  intro q _
  rw [Fintype.sum_eq_single i]
  · simp [spinLift]
  · intro l hli
    simp [spinLift, hli, hZero]

theorem delta_pure {J K : Jet (S × I)}
    (h2 : ∀ s t j k, ∑ i : I, (J.second 2 (s, i) (t, i) j k -
      K.second 2 (s, i) (t, i) j k) = 0)
    (h1 : ∀ s t j, ∑ i : I, (J.first 2 (s, i) (t, i) j -
      K.first 2 (s, i) (t, i) j) = 0)
    (h0 : ∀ s t, ∑ i : I, (J.potential 1 (s, i) (t, i) -
      K.potential 1 (s, i) (t, i)) = 0)
    {W : KernelMatrix (S × I)} (hW : PureRows W) :
    ColourFree (applyRows J.correct 2 W - applyRows K.correct 2 W) := by
  obtain ⟨P, rfl⟩ := hW
  intro s t
  let a (i : I) (q : S) (j k : Fin 4) : Poly :=
    (J.second 2 (s, i) (q, i) j k - K.second 2 (s, i) (q, i) j k) * grad j (grad k (P q t))
  let b (i : I) (q : S) (j : Fin 4) : Poly :=
    (J.first 2 (s, i) (q, i) j - K.first 2 (s, i) (q, i) j) * grad j (P q t)
  let c (i : I) (q : S) : Poly :=
    (J.potential 1 (s, i) (q, i) - K.potential 1 (s, i) (q, i)) * P q t
  have hRead (i : I) :
      applyRows J.correct 2 (spinLift P) (s, i) (t, i) -
          applyRows K.correct 2 (spinLift P) (s, i) (t, i) =
        ∑ q : S, ((-(2 : ℝ)) • (∑ j, ∑ k, a i q j k) +
          (2 : ℝ) • (∑ j, b i q j) + (2 : ℝ) • c i q) := by
    rw [pure_apply_two J P, pure_apply_two K P, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    simp only [a, b, c, add_sub_add_comm, ← smul_sub, ← Finset.sum_sub_distrib, ← sub_mul]
  have ha (q : S) : (∑ i : I, ∑ j, ∑ k, a i q j k) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    simp only [a, ← Finset.sum_mul, h2 s q j k, zero_mul]
  have hb (q : S) : (∑ i : I, ∑ j, b i q j) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    simp only [b, ← Finset.sum_mul, h1 s q j, zero_mul]
  have hc (q : S) : (∑ i : I, c i q) = 0 := by
    simp only [c, ← Finset.sum_mul, h0 s q, zero_mul]
  change (∑ i : I, (applyRows J.correct 2 (spinLift P) (s, i) (t, i) -
    applyRows K.correct 2 (spinLift P) (s, i) (t, i))) = 0
  simp only [hRead]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun q _ => ?_)
  simp only [Finset.sum_add_distrib, ← Finset.smul_sum, ha q, hb q, hc q, smul_zero, add_zero]

#print axioms delta_pure

end Knot036.Gaussian

end
