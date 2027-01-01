import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01FiniteFlow
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- Integrates the actual one-sided unit derivative, including the endpoint
zero. No extension of the scalar curve to a negative-time solution is used. -/
theorem unitDerivative_Ico_affine {δ : ℝ} (hδ : 0 < δ) {φ : ℝ → ℝ}
    (hφ : ∀ t ∈ Set.Ico 0 δ, HasDerivWithinAt φ 1 (Set.Ico 0 δ) t) :
    ∀ T ∈ Set.Ico 0 δ, φ T = φ 0 + T := by
  intro T hT
  have hcont : ContinuousOn φ (Set.Icc 0 T) := by
    intro t ht
    exact (hφ t ⟨ht.1,lt_of_le_of_lt ht.2 hT.2⟩).continuousWithinAt.mono
      (fun u hu => ⟨hu.1,lt_of_le_of_lt hu.2 hT.2⟩)
  have hd (t : ℝ) (ht : t ∈ interior (Set.Icc 0 T)) : HasDerivAt φ 1 t := by
    rw [interior_Icc] at ht
    exact (hφ t ⟨ht.1.le,lt_trans ht.2 hT.2⟩).hasDerivAt
      (Ico_mem_nhds ht.1 (lt_trans ht.2 hT.2))
  have hdiff : DifferentiableOn ℝ φ (interior (Set.Icc 0 T)) :=
    fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  have hlo := (convex_Icc (0 : ℝ) T).mul_sub_le_image_sub_of_le_deriv hcont hdiff
    (C := 1) (fun t ht => by rw [(hd t ht).deriv])
    0 ⟨le_refl _,hT.1⟩ T ⟨hT.1,le_refl _⟩ hT.1
  have hnegative : DifferentiableOn ℝ (fun t => -φ t) (interior (Set.Icc 0 T)) :=
    fun t ht => (hd t ht).neg.differentiableAt.differentiableWithinAt
  have hhi := (convex_Icc (0 : ℝ) T).mul_sub_le_image_sub_of_le_deriv hcont.neg hnegative
    (C := -1) (fun t ht => by rw [(hd t ht).neg.deriv])
    0 ⟨le_refl _,hT.1⟩ T ⟨hT.1,le_refl _⟩ hT.1
  change -1 * (T - 0) ≤ -φ T - (-φ 0) at hhi
  linarith

#print axioms unitDerivative_Ico_affine
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
