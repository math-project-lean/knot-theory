import TwistTrace

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1150000
set_option linter.unusedSectionVars false

open scoped BigOperators

namespace Knot036.Gaussian

variable {S I : Type*} [Fintype S] [Fintype I] [DecidableEq S] [DecidableEq I]

def ColourFree (K : KernelMatrix (S × I)) : Prop :=
  ∀ s t, ∑ i : I, K (s, i) (t, i) = 0

def PureRows (K : KernelMatrix (S × I)) : Prop :=
  ∃ W : KernelMatrix S, K = spinLift W

namespace ColourFree

variable {K G : KernelMatrix (S × I)}

theorem add (hK : ColourFree K) (hG : ColourFree G) : ColourFree (K + G) := by
  intro s t
  simp only [Pi.add_apply, Finset.sum_add_distrib, hK s t, hG s t, add_zero]

theorem sub (hK : ColourFree K) (hG : ColourFree G) : ColourFree (K - G) := by
  intro s t
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, hK s t, hG s t, sub_zero]

theorem neg (h : ColourFree K) : ColourFree (-K) := by
  intro s t
  simp only [Pi.neg_apply, Finset.sum_neg_distrib, h s t, neg_zero]

theorem smul (h : ColourFree K) (r : ℝ) : ColourFree (r • K) := by
  intro s t
  simp only [Pi.smul_apply, ← Finset.smul_sum, h s t, smul_zero]

theorem trace (h : ColourFree K) : tracePoly K = 0 := by
  simp only [tracePoly, Fintype.sum_prod_type]
  exact Finset.sum_eq_zero (fun s _ => h s s)

theorem of_mt (n : ℕ) (hn : 0 < n) (h : ColourFree (mt n K)) : ColourFree K := by
  intro s t
  apply transport_injective n hn
  change transport_linear n (∑ i : I, K (s, i) (t, i)) = transport_linear n 0
  rw [map_sum, map_zero]
  exact h s t

theorem spin (h : ColourFree K) (P : S → S → (Poly →ₗ[ℝ] Poly)) : ColourFree (spinAct P K) := by
  intro s t
  change (∑ i : I, ∑ q : S, P s q (K (q, i) (t, i))) = 0
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro q _
  rw [← map_sum (P s q), h q t, map_zero]

theorem lift (V : S × I → S × I → ℝ) (hV : ∀ s t, ∑ i : I, V (s, i) (t, i) = 0) :
    ColourFree (constLift V) := by
  intro s t
  change (∑ i : I, MvPolynomial.C (V (s, i) (t, i))) = 0
  rw [← map_sum (MvPolynomial.C : ℝ →+* Poly), hV s t, map_zero]

end ColourFree

namespace PureRows

variable {K G : KernelMatrix (S × I)}

theorem add (hK : PureRows K) (hG : PureRows G) : PureRows (K + G) := by
  obtain ⟨A, rfl⟩ := hK
  obtain ⟨B, rfl⟩ := hG
  refine ⟨A + B, ?_⟩
  funext u v
  by_cases h : u.2 = v.2 <;> simp [spinLift, Pi.add_apply, h]

theorem neg (h : PureRows K) : PureRows (-K) := by
  obtain ⟨A, rfl⟩ := h
  refine ⟨-A, ?_⟩
  funext u v
  by_cases h : u.2 = v.2 <;> simp [spinLift, Pi.neg_apply, h]

theorem of_mt (n : ℕ) (hn : 0 < n) (h : PureRows (mt n K)) : PureRows K := by
  classical
  obtain ⟨A, hA⟩ := h
  choose B hB using fun s t => transport_surjective n hn (A s t)
  refine ⟨B, mt_injective n hn ?_⟩
  rw [hA]
  funext u v
  by_cases h : u.2 = v.2
  · simp only [mt, spinLift, if_pos h, hB]
  · simp only [mt, spinLift, if_neg h, show transport n 0 = 0 from (transport_linear n).map_zero]

theorem spin (h : PureRows K) (P : S → S → (Poly →ₗ[ℝ] Poly)) : PureRows (spinAct P K) := by
  obtain ⟨A, rfl⟩ := h
  refine ⟨fun s t => ∑ q, P s q (A q t), ?_⟩
  funext u v
  by_cases h : u.2 = v.2 <;> simp [spinAct, spinLift, h]

theorem scalar (a : ℝ) : PureRows (scalarId (I := S × I) a) := by
  refine ⟨scalarId (I := S) a, ?_⟩
  funext u v
  obtain ⟨s, i⟩ := u
  obtain ⟨t, j⟩ := v
  by_cases hs : s = t <;> by_cases hi : i = j <;> simp [scalarId, spinLift, Prod.mk.injEq, hs, hi]

theorem colour (h : PureRows K) (Q : I → I → (Poly →ₗ[ℝ] Poly))
    (hQ : ∀ p : Poly, ∑ i, Q i i p = 0) : ColourFree (colourAct Q K) := by
  obtain ⟨A, rfl⟩ := h
  intro s t
  change (∑ i : I, ∑ j : I, Q i j (spinLift A (s, j) (t, i))) = 0
  calc
    _ = ∑ i : I, Q i i (A s t) := by
      apply Finset.sum_congr rfl
      intro i _
      refine (Fintype.sum_eq_single i ?_).trans ?_
      · intro j hji
        simp [spinLift, hji]
      · simp [spinLift]
    _ = 0 := hQ (A s t)

theorem left (h : PureRows K) (V : S × I → S × I → ℝ)
    (hV : ∀ s t, ∑ i : I, V (s, i) (t, i) = 0) : ColourFree (leftReal V K) := by
  obtain ⟨A, rfl⟩ := h
  intro s t
  calc
    (∑ i : I, leftReal V (spinLift A) (s, i) (t, i)) =
        ∑ i : I, ∑ q : S, MvPolynomial.C (V (s, i) (q, i)) * A q t := by
      simp only [leftReal, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro q _
      refine (Fintype.sum_eq_single i ?_).trans ?_
      · intro j hji
        simp [spinLift, hji]
      · simp [spinLift]
    _ = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro q _
      rw [← Finset.sum_mul, ← map_sum (MvPolynomial.C : ℝ →+* Poly), hV s q, map_zero, zero_mul]

end PureRows

#print axioms ColourFree
#print axioms PureRows
#print axioms ColourFree.add
#print axioms ColourFree.sub
#print axioms ColourFree.neg
#print axioms ColourFree.smul
#print axioms ColourFree.trace
#print axioms ColourFree.of_mt
#print axioms ColourFree.spin
#print axioms ColourFree.lift
#print axioms PureRows.add
#print axioms PureRows.neg
#print axioms PureRows.of_mt
#print axioms PureRows.spin
#print axioms PureRows.scalar
#print axioms PureRows.colour
#print axioms PureRows.left

end Knot036.Gaussian
end
