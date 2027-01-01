import P046SymbolEstimates
import P046SymbolHomogeneity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Filter
open scoped ContDiff Topology BigOperators Matrix.Norms.Elementwise

namespace P046.SymbolBounds
open I07FourierCore P046.SymbolRegularity P046.SymbolHomogeneity P046.SymbolEstimates

variable {d N : ℕ} {U K : Set (Point d)}

theorem inverse_finite_jet_bound (C : Fin d → Point d → Mat N)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hC : ∀ j, ContDiffOn ℝ ∞ (C j) U)
    (hInv : ∀ x ∈ U, ∀ ξ : Point d, ξ ≠ 0 → IsUnit (p1dag C x ξ).det) (M : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m ≤ M, ∀ x ∈ K, ∀ ξ : Point d, ξ ≠ 0 →
      ‖iteratedFDeriv ℝ m (fun y => (p1dag C y ξ)⁻¹) x‖ ≤ B * ‖ξ‖⁻¹ := by
  apply homogeneous_finite_jet_bound (a := fun x ξ => (p1dag C x ξ)⁻¹)
    hU hK hKU (inverse_joint_smooth C hC hInv)
  intro x hx ξ hξ t ht
  rw [inverse_frequency_smul C x ξ (hInv x hx ξ hξ) t ht]
  ext i j
  simp [Complex.real_smul]

theorem q_finite_jet_bound (C : Fin d → Point d → Mat N) (χ : Point d → ℝ)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (hC : ∀ j, ContDiffOn ℝ ∞ (C j) U)
    (hInv : ∀ x ∈ U, ∀ ξ : Point d, ξ ≠ 0 → IsUnit (p1dag C x ξ).det) (M : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m ≤ M, ∀ x ∈ K, ∀ ξ : Point d,
      ‖iteratedFDeriv ℝ m (fun y => q C χ (P046.CutoffGeometry.highFrequency d) y ξ) x‖ ≤
        B * FourierWeights.bracket ξ ^ (-1 : ℤ) := by
  have hs := (baseQ_joint_smooth C χ hU hK hKU hχ hχK hC hInv).mono
    (Set.prod_mono (Set.subset_univ U) Subset.rfl)
  have hh : ∀ x ∈ U, ∀ ξ : Point d, ξ ≠ 0 → ∀ t : ℝ, t ≠ 0 →
      baseQ C χ x (t • ξ) = t⁻¹ • baseQ C χ x ξ :=
    fun x hx ξ hξ t ht => baseQ_homogeneous C χ x ξ (hInv x hx ξ hξ) t ht
  obtain ⟨B,hB,hjet⟩ := highpass_finite_jet_bound hU hK hKU hs hh M
  refine ⟨B,hB,?_⟩
  intro m hm x hx ξ
  simp_rw [q_highpass_factor]
  exact hjet m hm x hx ξ

theorem b_finite_jet_bound (C : Fin d → Point d → Mat N) (C₀ : Point d → Mat N)
    (χ : Point d → ℝ)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (hC : ∀ j, ContDiffOn ℝ ∞ (C j) U) (hC₀ : ContDiffOn ℝ ∞ C₀ U)
    (hInv : ∀ x ∈ U, ∀ ξ : Point d, ξ ≠ 0 → IsUnit (p1dag C x ξ).det) (M : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m ≤ M, ∀ x ∈ K, ∀ ξ : Point d,
      ‖iteratedFDeriv ℝ m (fun y => b C C₀ χ (P046.CutoffGeometry.highFrequency d) y ξ) x‖ ≤
        B * FourierWeights.bracket ξ ^ (-1 : ℤ) := by
  have hq := baseQ_joint_smooth C χ hU hK hKU hχ hχK hC hInv
  have hs := (baseB_joint_smooth C C₀ χ hU hK hKU hχK hC hC₀ hq).mono
    (Set.prod_mono (Set.subset_univ U) Subset.rfl)
  have hh : ∀ x ∈ U, ∀ ξ : Point d, ξ ≠ 0 → ∀ t : ℝ, t ≠ 0 →
      baseB C C₀ χ x (t • ξ) = t⁻¹ • baseB C C₀ χ x ξ :=
    baseB_homogeneous C C₀ χ hU hInv
  obtain ⟨B,hB,hjet⟩ := highpass_finite_jet_bound hU hK hKU hs hh M
  refine ⟨B,hB,?_⟩
  intro m hm x hx ξ
  simp_rw [b_highpass_factor]
  exact hjet m hm x hx ξ

theorem q_finite_global_jet_bound (C : Fin d → Point d → Mat N) (χ : Point d → ℝ)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (hC : ∀ j, ContDiffOn ℝ ∞ (C j) U)
    (hInv : ∀ x ∈ U, ∀ ξ : Point d, ξ ≠ 0 → IsUnit (p1dag C x ξ).det) (M : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m ≤ M, ∀ x ξ : Point d,
      ‖iteratedFDeriv ℝ m (fun y => q C χ (P046.CutoffGeometry.highFrequency d) y ξ) x‖ ≤
        B * FourierWeights.bracket ξ ^ (-1 : ℤ) := by
  obtain ⟨B,hB,hjet⟩ := q_finite_jet_bound C χ hU hK hKU hχ hχK hC hInv M
  refine ⟨B,hB,?_⟩
  intro m hm x ξ
  by_cases hx : x ∈ K
  · exact hjet m hm x hx ξ
  · have hz : iteratedFDeriv ℝ m (fun y => q C χ (P046.CutoffGeometry.highFrequency d) y ξ) x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (hχK
        (P046.CutoffGeometry.q_spatial_jet_support C χ (P046.CutoffGeometry.highFrequency d) ξ m h)))
    rw [hz,norm_zero]
    exact mul_nonneg hB (zpow_nonneg (FourierWeights.bracket_nonneg ξ) (-1 : ℤ))

theorem b_finite_global_jet_bound (C : Fin d → Point d → Mat N) (C₀ : Point d → Mat N)
    (χ : Point d → ℝ)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (hC : ∀ j, ContDiffOn ℝ ∞ (C j) U) (hC₀ : ContDiffOn ℝ ∞ C₀ U)
    (hInv : ∀ x ∈ U, ∀ ξ : Point d, ξ ≠ 0 → IsUnit (p1dag C x ξ).det) (M : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m ≤ M, ∀ x ξ : Point d,
      ‖iteratedFDeriv ℝ m (fun y => b C C₀ χ (P046.CutoffGeometry.highFrequency d) y ξ) x‖ ≤
        B * FourierWeights.bracket ξ ^ (-1 : ℤ) := by
  obtain ⟨B,hB,hjet⟩ := b_finite_jet_bound C C₀ χ hU hK hKU hχ hχK hC hC₀ hInv M
  refine ⟨B,hB,?_⟩
  intro m hm x ξ
  by_cases hx : x ∈ K
  · exact hjet m hm x hx ξ
  · have hz : iteratedFDeriv ℝ m (fun y => b C C₀ χ (P046.CutoffGeometry.highFrequency d) y ξ) x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (hχK
        (P046.CutoffGeometry.b_spatial_jet_support C C₀ χ (P046.CutoffGeometry.highFrequency d) ξ m h)))
    rw [hz,norm_zero]
    exact mul_nonneg hB (zpow_nonneg (FourierWeights.bracket_nonneg ξ) (-1 : ℤ))

end P046.SymbolBounds
