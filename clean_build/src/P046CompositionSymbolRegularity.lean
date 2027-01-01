import P046CompositionIntegral
import P046SymbolBounds

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter FourierTransform
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise SchwartzMap

namespace P046.CompositionSymbolRegularity

open I07FourierCore SymbolBounds SymbolRegularity CutoffGeometry

variable {d r : ℕ} {U K : Set (Point d)}
  (C : Fin d → Point d → Mat r) (χ : Point d → ℝ)
  (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
  (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
  (hC : ∀ j, ContDiffOn ℝ ∞ (C j) U)
  (hInv : ∀ x ∈ U, ∀ η : Point d, η ≠ 0 → IsUnit (p1dag C x η).det)

include hU hK hKU hχ hχK hC hInv

/-- The actual global q and dq bounds are consequences of the finite E18
estimate at orders zero and one, rather than extra analytic premises. -/
theorem q_uniform_first_jet_bound :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ x η, ‖q C χ (highFrequency d) x η‖ ≤ B) ∧
      (∀ x η, ‖fderiv ℝ (fun y => q C χ (highFrequency d) y η) x‖ ≤ B) := by
  obtain ⟨B,hB,hjets⟩ := q_finite_global_jet_bound C χ hU hK hKU hχ hχK hC hInv 1
  have hw (η : Point d) : FourierWeights.bracket η ^ (-1 : ℤ) ≤ 1 := by
    rw [zpow_neg_one]
    simpa only [inv_one] using
      (inv_le_inv₀ (FourierWeights.bracket_pos η) zero_lt_one).mpr
        (FourierWeights.one_le_bracket η)
  refine ⟨B,hB,?_,?_⟩
  · intro x η
    have h := hjets 0 (by omega) x η
    rw [norm_iteratedFDeriv_zero] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (hw η) hB).trans_eq (mul_one B))
  · intro x η
    have h := hjets 1 (by omega) x η
    rw [norm_iteratedFDeriv_one] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (hw η) hB).trans_eq (mul_one B))

theorem q_highpass_joint_smooth :
    ContDiff ℝ ∞ (Function.uncurry (q C χ (highFrequency d))) :=
  q_joint_smooth C χ (highFrequency d) hU hK hKU hχ hχK
    (highFrequency_smooth d) (highFrequency_zero_near_zero d) hC hInv

/-- Actual differentiation under I07's original integral, with every
integrability and local domination hypothesis discharged. -/
theorem original_OpQ_hasFDerivAt
    (u : SchwartzMap (Point d) (Fibre r)) (x : Point d) :
    HasFDerivAt (OpQ C χ (highFrequency d) u)
      (∫ η, Composition.kernelDerivative (q C χ (highFrequency d))
        (fourierInput u) x η) x := by
  obtain ⟨B,hB,hq,hdq⟩ := q_uniform_first_jet_bound C χ hU hK hKU hχ hχK hC hInv
  have hs := q_highpass_joint_smooth C χ hU hK hKU hχ hχK hC hInv
  have hds := q_spatialFDeriv_joint_smooth C χ (highFrequency d) hs
  apply Composition.original_Op_hasFDerivAt_of_symbol_bounds
    (q C χ (highFrequency d)) u x Set.univ (by simp)
    (fun y => hs.continuous.comp (f := fun η : Point d => (y,η))
      (continuous_const.prodMk continuous_id))
    (hds.continuous.comp (f := fun η : Point d => (x,η))
      (continuous_const.prodMk continuous_id)) B B
    (fun y _ η => hq y η) (fun y _ η => hdq y η)
  intro η y _
  exact ((hs.comp (f := fun z : Point d => (z,η))
    (contDiff_id.prodMk contDiff_const)).differentiable (by simp)).differentiableAt

theorem original_q_kernels_integrable
    (u : SchwartzMap (Point d) (Fibre r)) (x : Point d) :
    Integrable (Composition.kernel (q C χ (highFrequency d)) (fourierInput u) x) ∧
      Integrable (Composition.kernelDerivative (q C χ (highFrequency d)) (fourierInput u) x) := by
  obtain ⟨B,hB,hq,hdq⟩ := q_uniform_first_jet_bound C χ hU hK hKU hχ hχK hC hInv
  have hs := q_highpass_joint_smooth C χ hU hK hKU hχ hχK hC hInv
  have hds := q_spatialFDeriv_joint_smooth C χ (highFrequency d) hs
  have hqc : Continuous (q C χ (highFrequency d) x) :=
    hs.continuous.comp (f := fun η : Point d => (x,η)) (continuous_const.prodMk continuous_id)
  have hdqc : Continuous (fun η => fderiv ℝ (fun y => q C χ (highFrequency d) y η) x) :=
    hds.continuous.comp (f := fun η : Point d => (x,η)) (continuous_const.prodMk continuous_id)
  rw [Composition.original_fourierInput_eq]
  exact ⟨Composition.kernel_integrable_of_bound (q C χ (highFrequency d)) (𝓕 u) x B hqc (hq x),
    Composition.kernelDerivative_integrable_of_bound (q C χ (highFrequency d)) (𝓕 u) x B B
      hqc hdqc (hq x) (hdq x)⟩

/-- Full original q/b composition on the physical chart.  All analytic
side conditions now follow from the same E17 inverse and E16 cutoff data. -/
theorem original_q_composition (C₀ : Point d → Mat r)
    (u : SchwartzMap (Point d) (Fibre r)) (x : Point d) (hx : x ∈ U) :
    Composition.differential C C₀ (OpQ C χ (highFrequency d) u) x =
      (χ x : ℂ) • Op (fun _ η => (highFrequency d η : ℂ) • (1 : Mat r)) u x +
        OpB C C₀ χ (highFrequency d) u x := by
  obtain ⟨B,hB,hq,hdq⟩ := q_uniform_first_jet_bound C χ hU hK hKU hχ hχK hC hInv
  have hs := q_highpass_joint_smooth C χ hU hK hKU hχ hχK hC hInv
  have hds := q_spatialFDeriv_joint_smooth C χ (highFrequency d) hs
  apply Composition.original_q_composition_of_symbol_bounds C C₀ χ (highFrequency d) u x
    Set.univ (by simp)
    (highFrequency_zero_of_norm_le_one d 0 (by simp)) (highFrequency_smooth d).continuous
    (fun η => by rw [abs_of_nonneg (highFrequency_range d η).1]; exact (highFrequency_range d η).2)
    (hInv x hx)
    (fun y => hs.continuous.comp (f := fun η : Point d => (y,η))
      (continuous_const.prodMk continuous_id))
    (hds.continuous.comp (f := fun η : Point d => (x,η))
      (continuous_const.prodMk continuous_id)) B B
    (fun y _ η => hq y η) (fun y _ η => hdq y η)
  intro η y _
  exact ((hs.comp (f := fun z : Point d => (z,η))
    (contDiff_id.prodMk contDiff_const)).differentiable (by simp)).differentiableAt

end P046.CompositionSymbolRegularity
