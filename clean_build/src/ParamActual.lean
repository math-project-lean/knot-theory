import ParamHigh
import ParamRemainder
noncomputable section
open scoped BigOperators
open Set
namespace Knot036.Gaussian
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1470000
open private abs_sum_bound from JetResidual

variable {Y I : Type*} [TopologicalSpace Y] [Fintype I]

theorem param_actual_decay (K : Set Y) (hk : IsCompact K) (J : Y → Jet I)
    (p : Y → ℕ → I → Poly) (hJ : ParamJet K J)
    (hp : ∀ j i, ParamPoly K (fun y => p y j i))
    (hsol : ∀ y ∈ K, ∃ a : I → ℝ, solved 5 (J y).correct a (p y)) (i : I)
    (L : ℝ) (hL : 0 ≤ L) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ K, ∀ (h : ℝ), 0 < h → h ≤ 1 → ∀ (x : Fin 4 → ℝ)
      (A : I → I → Fin 4 → Fin 4 → ℝ) (B : I → I → Fin 4 → ℝ) (C : I → I → ℝ),
      (∀ b j k, |A i b j k - (J y).secondApprox h x i b j k| ≤ L * (∑ l, |x l| ^ 6)) →
      (∀ b j, |B i b j - (J y).firstApprox h x i b j| ≤ L * (∑ l, |x l| ^ 5)) →
      (∀ b, |C i b - (J y).potentialApprox h x i b| ≤ L * (∑ l, |x l| ^ 4)) →
      |actualHeat A B C (p y) h x i| ≤ M * Real.exp (-(∑ l, (x l / h) ^ 2) / 8) := by

  classical
  obtain ⟨Mheat, hMheat, hheat⟩ := param_error K hk J p hJ hp hsol i
  choose M₂ hM₂ using fun (b : I) (j k : Fin 4) => param_second_remainder K hk p hp b j k L hL
  choose M₁ hM₁ using fun (b : I) (j : Fin 4) => param_partial_remainder K hk p hp b j L hL
  choose M₀ hM₀ using fun b : I => param_remainder K hk p hp b L hL
  let K₂ := ∑ b, ∑ j, ∑ k, M₂ b j k
  let K₁ := ∑ b, ∑ j, M₁ b j
  let K₀ := ∑ b, M₀ b
  have hK₂ : 0 ≤ K₂ :=
    Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun k _ => (hM₂ b j k).1)))
  have hK₁ : 0 ≤ K₁ := Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun j _ => (hM₁ b j).1))
  have hK₀ : 0 ≤ K₀ := Finset.sum_nonneg (fun b _ => (hM₀ b).1)
  refine ⟨Mheat + K₂ + K₁ + K₀, add_nonneg (add_nonneg (add_nonneg hMheat hK₂) hK₁) hK₀, ?_⟩
  intro y hy h hh hle x A B C hA hB hC
  let j0 := J y
  let p0 := p y
  let F := fun b => bundle 5 (fun m => p0 m b) h
  let G := Real.exp (-(∑ l, (x l / h) ^ 2) / 8)
  let E₂ := ∑ b, ∑ j, ∑ k,
    (A i b j k - j0.secondApprox h x i b j k) * «partial» j («partial» k (F b)) x
  let E₁ := ∑ b, ∑ j,
    (B i b j - j0.firstApprox h x i b j) * «partial» j (F b) x
  let E₀ := ∑ b, (C i b - j0.potentialApprox h x i b) * F b x
  have hsplit : actualHeat A B C p0 h x i = j0.heat 5 p0 h x i - E₂ + E₁ + E₀ := by
    rw [Jet.heat_eq_approx]
    simp only [actualHeat, E₂, E₁, E₀, F, sub_mul, Finset.sum_sub_distrib]
    ring
  have hbase : |j0.heat 5 p0 h x i| ≤ Mheat * G := by
    rw [j0.heat_read 5 p0 h x i hh]
    exact hheat y hy h hh hle (fun l => x l / h)
  have h₂ : |E₂| ≤ K₂ * G :=
    abs_sum_bound _ _ _ (fun b => abs_sum_bound _ _ _ (fun j => abs_sum_bound _ _ _ (fun k =>
      (hM₂ b j k).2 y hy h hh hle x (fun _ => A i b j k - j0.secondApprox h x i b j k) (hA b j k))))
  have h₁ : |E₁| ≤ K₁ * G :=
    abs_sum_bound _ _ _ (fun b => abs_sum_bound _ _ _ (fun j =>
      (hM₁ b j).2 y hy h hh hle x (fun _ => B i b j - j0.firstApprox h x i b j) (hB b j)))
  have h₀ : |E₀| ≤ K₀ * G :=
    abs_sum_bound _ _ _ (fun b =>
      (hM₀ b).2 y hy h hh hle x (fun _ => C i b - j0.potentialApprox h x i b) (hC b))
  rw [hsplit]
  calc
    _ ≤ |j0.heat 5 p0 h x i - E₂ + E₁| + |E₀| := abs_add_le _ _
    _ ≤ (|j0.heat 5 p0 h x i - E₂| + |E₁|) + |E₀| :=
      add_le_add_left (abs_add_le _ _) _
    _ ≤ (|j0.heat 5 p0 h x i| + |E₂|) + |E₁| + |E₀| :=
      add_le_add_left (add_le_add_left (abs_sub _ _) _) _
    _ ≤ Mheat * G + K₂ * G + K₁ * G + K₀ * G :=
      add_le_add (add_le_add (add_le_add hbase h₂) h₁) h₀
    _ = _ := by change _ = (Mheat + K₂ + K₁ + K₀) * G; ring


#print axioms param_actual_decay
end Knot036.Gaussian
end
