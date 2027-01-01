import JetRemainder

noncomputable section

open scoped BigOperators

namespace Knot036.Gaussian

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1200000

variable {I : Type*}

def Jet.secondApprox (J : Jet I) (h : ℝ) (x : Fin 4 → ℝ) (i b : I) (j k : Fin 4) : ℝ :=
  ∑ r ∈ Finset.range 5,
    h ^ (r + 1) * MvPolynomial.eval (fun l => x l / h) (J.second r i b j k)

def Jet.firstApprox (J : Jet I) (h : ℝ) (x : Fin 4 → ℝ) (i b : I) (j : Fin 4) : ℝ :=
  ∑ r ∈ Finset.range 5,
    h ^ r * MvPolynomial.eval (fun l => x l / h) (J.first r i b j)

def Jet.potentialApprox (J : Jet I) (h : ℝ) (x : Fin 4 → ℝ) (i b : I) : ℝ :=
  ∑ r ∈ Finset.range 5, if r = 0 then 0 else
    h ^ (r - 1) * MvPolynomial.eval (fun l => x l / h) (J.potential (r - 1) i b)

variable [Fintype I]

/-- The coefficients supplied to this operator are their values at the evaluation point. -/
def actualHeat (A : I → I → Fin 4 → Fin 4 → ℝ) (B : I → I → Fin 4 → ℝ)
    (C : I → I → ℝ) (p : ℕ → I → Poly) (h : ℝ) (x : Fin 4 → ℝ) (i : I) : ℝ :=
  let F := fun b => bundle 5 (fun m => p m b) h
  deriv (fun t => bundle 5 (fun m => p m i) (Real.sqrt t) x) (h ^ 2) -
    (∑ j, «partial» j («partial» j (F i)) x) -
    (∑ b, ∑ j, ∑ k, A i b j k * «partial» j («partial» k (F b)) x) +
    (∑ b, ∑ j, B i b j * «partial» j (F b) x) +
    (∑ b, C i b * F b x)

private theorem sum_correction (J : Jet I) (F : I → (Fin 4 → ℝ) → ℝ)
    (h : ℝ) (x : Fin 4 → ℝ) (i : I) :
    (∑ r ∈ Finset.range 5, J.correctionOp r F h x i) =
      ∑ b, (-(∑ j, ∑ k, J.secondApprox h x i b j k * «partial» j («partial» k (F b)) x) +
        (∑ j, J.firstApprox h x i b j * «partial» j (F b) x) + J.potentialApprox h x i b * F b x) := by
  simp only [Jet.correctionOp, Jet.secondApprox, Jet.firstApprox, Jet.potentialApprox]
  rw [Finset.sum_comm (s := Finset.range 5) (t := (Finset.univ : Finset I))]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Finset.sum_add_distrib]
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·)
    · simp only [neg_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_neg_distrib, mul_assoc]
      apply congrArg (fun v : ℝ => -v)
      exact Finset.sum_comm_cycle.symm
    · simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : r = 0
    · simp only [if_pos hr, zero_mul]
    · simp only [if_neg hr, mul_assoc]

theorem Jet.heat_eq_approx (J : Jet I) (p : ℕ → I → Poly) (h : ℝ) (x : Fin 4 → ℝ) (i : I) :
    J.heat 5 p h x i =
      actualHeat (J.secondApprox h x) (J.firstApprox h x) (J.potentialApprox h x) p h x i := by
  unfold Jet.heat actualHeat
  rw [sum_correction]
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

private theorem abs_sum_bound {ι : Type*} [Fintype ι] (f K : ι → ℝ) (g : ℝ)
    (hf : ∀ j, |f j| ≤ K j * g) : |∑ j, f j| ≤ (∑ j, K j) * g := by
  rw [Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => hf j))

theorem Jet.actualHeat_decay (J : Jet I) (p : ℕ → I → Poly) (i : I) (L : ℝ) (hL : 0 ≤ L)
    (hsolved : ∃ a : I → ℝ, solved 5 J.correct a p) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (h : ℝ), 0 < h → h ≤ 1 → ∀ (x : Fin 4 → ℝ)
      (A : I → I → Fin 4 → Fin 4 → ℝ) (B : I → I → Fin 4 → ℝ) (C : I → I → ℝ),
      (∀ b j k, |A i b j k - J.secondApprox h x i b j k| ≤ L * (∑ l, |x l| ^ 6)) →
      (∀ b j, |B i b j - J.firstApprox h x i b j| ≤ L * (∑ l, |x l| ^ 5)) →
      (∀ b, |C i b - J.potentialApprox h x i b| ≤ L * (∑ l, |x l| ^ 4)) →
      |actualHeat A B C p h x i| ≤ M * Real.exp (-(∑ l, (x l / h) ^ 2) / 8) := by
  classical
  obtain ⟨a, ha⟩ := hsolved
  obtain ⟨Mheat, hMheat, hheat⟩ := error_decay_five ha i
  choose M₂ hM₂ using fun (b : I) (j k : Fin 4) => bundle_second_remainder p b j k L hL
  choose M₁ hM₁ using fun (b : I) (j : Fin 4) => bundle_partial_remainder p b j L hL
  choose M₀ hM₀ using fun b : I => bundle_remainder p b L hL
  let K₂ := ∑ b, ∑ j, ∑ k, M₂ b j k
  let K₁ := ∑ b, ∑ j, M₁ b j
  let K₀ := ∑ b, M₀ b
  have hK₂ : 0 ≤ K₂ :=
    Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun k _ => (hM₂ b j k).1)))
  have hK₁ : 0 ≤ K₁ := Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun j _ => (hM₁ b j).1))
  have hK₀ : 0 ≤ K₀ := Finset.sum_nonneg (fun b _ => (hM₀ b).1)
  refine ⟨Mheat + K₂ + K₁ + K₀, add_nonneg (add_nonneg (add_nonneg hMheat hK₂) hK₁) hK₀, ?_⟩
  intro h hh hle x A B C hA hB hC
  let F := fun b => bundle 5 (fun m => p m b) h
  let G := Real.exp (-(∑ l, (x l / h) ^ 2) / 8)
  let E₂ := ∑ b, ∑ j, ∑ k,
    (A i b j k - J.secondApprox h x i b j k) * «partial» j («partial» k (F b)) x
  let E₁ := ∑ b, ∑ j,
    (B i b j - J.firstApprox h x i b j) * «partial» j (F b) x
  let E₀ := ∑ b, (C i b - J.potentialApprox h x i b) * F b x
  have hsplit : actualHeat A B C p h x i = J.heat 5 p h x i - E₂ + E₁ + E₀ := by
    rw [J.heat_eq_approx]
    simp only [actualHeat, E₂, E₁, E₀, F, sub_mul, Finset.sum_sub_distrib]
    ring
  have hbase : |J.heat 5 p h x i| ≤ Mheat * G := by
    rw [J.heat_read 5 p h x i hh]
    exact hheat h hh hle (fun l => x l / h)
  have h₂ : |E₂| ≤ K₂ * G :=
    abs_sum_bound _ _ _ (fun b => abs_sum_bound _ _ _ (fun j => abs_sum_bound _ _ _ (fun k =>
      (hM₂ b j k).2 h hh hle x (fun _ => A i b j k - J.secondApprox h x i b j k) (hA b j k))))
  have h₁ : |E₁| ≤ K₁ * G :=
    abs_sum_bound _ _ _ (fun b => abs_sum_bound _ _ _ (fun j =>
      (hM₁ b j).2 h hh hle x (fun _ => B i b j - J.firstApprox h x i b j) (hB b j)))
  have h₀ : |E₀| ≤ K₀ * G :=
    abs_sum_bound _ _ _ (fun b =>
      (hM₀ b).2 h hh hle x (fun _ => C i b - J.potentialApprox h x i b) (hC b))
  rw [hsplit]
  calc
    _ ≤ |J.heat 5 p h x i - E₂ + E₁| + |E₀| := abs_add_le _ _
    _ ≤ (|J.heat 5 p h x i - E₂| + |E₁|) + |E₀| :=
      add_le_add_left (abs_add_le _ _) _
    _ ≤ (|J.heat 5 p h x i| + |E₂|) + |E₁| + |E₀| :=
      add_le_add_left (add_le_add_left (abs_sub _ _) _) _
    _ ≤ Mheat * G + K₂ * G + K₁ * G + K₀ * G :=
      add_le_add (add_le_add (add_le_add hbase h₂) h₁) h₀
    _ = _ := by change _ = (Mheat + K₂ + K₁ + K₀) * G; ring

#print axioms Jet.secondApprox
#print axioms Jet.firstApprox
#print axioms Jet.potentialApprox
#print axioms actualHeat
#print axioms Jet.heat_eq_approx
#print axioms Jet.actualHeat_decay

end Knot036.Gaussian
end
