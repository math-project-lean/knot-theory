import P046SymbolBounds

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Function Filter
open scoped ContDiff Topology BigOperators Matrix.Norms.Elementwise

namespace P046.SymbolTranslates
open I07FourierCore P046.SymbolBounds
variable {d N : ℕ}

/-- Literal affine translation of one fixed original coefficient profile. -/
theorem q_translated (C : Fin d → Point d → Mat N) (χ r : Point d → ℝ)
    (a x ξ : Point d) :
    q (fun j y => C j (y-a)) (fun y => χ (y-a)) r x ξ = q C χ r (x-a) ξ := rfl

/-- The remainder transports with the same translation; no cutoff derivative
is lost because affine translation has derivative the identity. -/
theorem b_translated (C : Fin d → Point d → Mat N) (C₀ : Point d → Mat N)
    (χ r : Point d → ℝ) (a x ξ : Point d) :
    b (fun j y => C j (y-a)) (fun y => C₀ (y-a)) (fun y => χ (y-a)) r x ξ =
      b C C₀ χ r (x-a) ξ := by
  simp only [b, spatialPartial, q_translated]
  rw [fderiv_comp_sub (f := fun y => q C χ r y ξ) a]

/-- A single profile constant works for every translate and every requested
full spatial derivative. There is no choice of per-translate constants. -/
theorem q_translated_finite_uniform {U K : Set (Point d)}
    (C : Fin d → Point d → Mat N) (χ : Point d → ℝ)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (hC : ∀ j, ContDiffOn ℝ ∞ (C j) U)
    (hInv : ∀ x ∈ U, ∀ ξ : Point d, ξ ≠ 0 → IsUnit (p1dag C x ξ).det) (M : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a : Point d, ∀ m ≤ M, ∀ x ξ : Point d,
      ‖iteratedFDeriv ℝ m (fun y => q (fun j z => C j (z-a))
        (fun z => χ (z-a)) (CutoffGeometry.highFrequency d) y ξ) x‖ ≤
          B * FourierWeights.bracket ξ ^ (-1 : ℤ) := by
  obtain ⟨B,hB,hjet⟩ := q_finite_global_jet_bound C χ hU hK hKU hχ hχK hC hInv M
  refine ⟨B,hB,?_⟩
  intro a m hm x ξ
  simp_rw [q_translated]
  rw [iteratedFDeriv_comp_sub (f := fun y => q C χ (CutoffGeometry.highFrequency d) y ξ) m a x]
  exact hjet m hm (x-a) ξ

theorem b_translated_finite_uniform {U K : Set (Point d)}
    (C : Fin d → Point d → Mat N) (C₀ : Point d → Mat N) (χ : Point d → ℝ)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (hC : ∀ j, ContDiffOn ℝ ∞ (C j) U) (hC₀ : ContDiffOn ℝ ∞ C₀ U)
    (hInv : ∀ x ∈ U, ∀ ξ : Point d, ξ ≠ 0 → IsUnit (p1dag C x ξ).det) (M : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a : Point d, ∀ m ≤ M, ∀ x ξ : Point d,
      ‖iteratedFDeriv ℝ m (fun y => b (fun j z => C j (z-a))
        (fun z => C₀ (z-a)) (fun z => χ (z-a)) (CutoffGeometry.highFrequency d) y ξ) x‖ ≤
          B * FourierWeights.bracket ξ ^ (-1 : ℤ) := by
  obtain ⟨B,hB,hjet⟩ := b_finite_global_jet_bound C C₀ χ hU hK hKU hχ hχK hC hC₀ hInv M
  refine ⟨B,hB,?_⟩
  intro a m hm x ξ
  simp_rw [b_translated]
  rw [iteratedFDeriv_comp_sub (f := fun y => b C C₀ χ (CutoffGeometry.highFrequency d) y ξ) m a x]
  exact hjet m hm (x-a) ξ

end P046.SymbolTranslates
