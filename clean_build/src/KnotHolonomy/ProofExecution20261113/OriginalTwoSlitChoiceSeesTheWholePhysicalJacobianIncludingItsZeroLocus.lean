import KnotHolonomy.ProofExecution20261113.OriginalAlmostEverySlitMissesEveryNonzeroValueAndZeroLevelsHaveZeroDerivative
import KnotHolonomy.ProofExecution20261113.OriginalTwoSlitPhasesReadTheEntirePhysicalJacobianAndEveryBoundedMinor

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff ENNReal NNReal BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13700000
set_option synthInstance.maxHeartbeats 510000
set_option maxRecDepth 10000
open scoped Matrix
set_option maxHeartbeats 26300000
set_option maxRecDepth 14000
open KnotHolonomy.ProofExecution20261113
open OriginalAlmostEverySlitMissesEveryNonzeroValueAndZeroLevelsHaveZeroDerivative
open OriginalTwoSlitPhasesReadTheEntirePhysicalJacobianAndEveryBoundedMinor

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoSlitChoiceSeesTheWholePhysicalJacobianIncludingItsZeroLocus

theorem the_same_two_unit_rotations_capture_the_whole_charged_jacobian_with_uniform_minor_control_and_almost_everywhere_zero_outside :
  let E := Fin 3 → ℝ
    ∀ (ν : ℕ) (U : Set E) (a b h : E → ℂ), 0 < ν → IsOpen U →
      ContDiffOn ℝ ∞ a U → ContDiffOn ℝ ∞ b U → ContDiffOn ℝ ∞ h U →
      (∀ x ∈ U, Complex.normSq (a x) + Complex.normSq (b x) = 1 ∧ ‖h x‖ = 1) →
      ∃ κ η : ℂ, ‖κ‖ = 1 ∧ ‖η‖ = 1 ∧
      let F : E → E := fun y =>
        ![Complex.normSq (a y), Complex.arg (κ * a y), Complex.arg (η * h y * b y ^ ν)]
      let W : Set E := {x | x ∈ U ∧ κ * a x ∈ Complex.slitPlane ∧
        η * h x * b x ^ ν ∈ Complex.slitPlane}
      ContDiffOn ℝ ∞ F W ∧
      (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ W,
        ∀ (e : Fin 3 → E) (s : Fin 3 → ℝ) (w r : Fin 3 → ℂ),
        (∀ j, fderiv ℝ a x (e j) =
            -Complex.I * (s j : ℂ) * a x + w j * star (b x)) →
        (∀ j, fderiv ℝ b x (e j) + 2 * r j * b x =
            -Complex.I * (s j : ℂ) * b x - w j * star (a x)) →
        (∀ j, fderiv ℝ h x (e j) = 2 * (ν : ℂ) * r j * h x) →
        let P := Matrix.of fun (i j : Fin 3) => ![s j, (w j).re, (w j).im] i
        let A := Matrix.of fun (i j : Fin 3) => fderiv ℝ F x (e j) i
        A.det = -2 * (ν : ℝ) * P.det ∧
        (δ ≤ Complex.normSq (a x) → Complex.normSq (a x) ≤ 1 - δ →
          ∀ B : ℝ, 0 ≤ B → (∀ i j, |P.adjugate i j| ≤ B) →
          ∀ i j, |A.adjugate i j| ≤ C * B)) ∧
      (∀ᵐ x ∂volume.restrict U, x ∉ W →
        ∀ (e : Fin 3 → E) (s : Fin 3 → ℝ) (w r : Fin 3 → ℂ),
        (∀ j, fderiv ℝ a x (e j) =
            -Complex.I * (s j : ℂ) * a x + w j * star (b x)) →
        (∀ j, fderiv ℝ b x (e j) + 2 * r j * b x =
            -Complex.I * (s j : ℂ) * b x - w j * star (a x)) →
        (∀ j, fderiv ℝ h x (e j) = 2 * (ν : ℂ) * r j * h x) →
        let P := Matrix.of fun (i j : Fin 3) => ![s j, (w j).re, (w j).im] i
        P.det = 0) := by
  intro E ν U a b h hν hU ha hb hh hnorm
  obtain ⟨hslit, hzero⟩ :=
    a_unit_rotation_avoids_the_slit_almost_everywhere_off_zero_and_all_smooth_zero_levels_have_zero_differential_almost_everywhere
      U hU
  obtain ⟨κ, hκ, hka⟩ := hslit a ha.continuousOn
  obtain ⟨η, hη, hehb⟩ := hslit (fun y => h y * b y ^ ν)
    (hh.continuousOn.mul (hb.continuousOn.pow ν))
  have hread :=
    the_true_two_slit_phases_have_the_frequency_scaled_physical_determinant_and_all_their_minors_are_controlled_on_interior_strips
      ν
  refine ⟨κ, η, hκ, hη, ?_⟩
  intro F W
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨_, _, hdet⟩ := hread 1 hν zero_lt_one
    intro x hx
    have hu := hU.mem_nhds hx.1
    exact (hdet a b h κ η x (ha.contDiffAt hu) (hb.contDiffAt hu) (hh.contDiffAt hu)
      (hnorm x hx.1).1 hx.2.1 hx.2.2).1.contDiffWithinAt
  · intro δ hδ
    obtain ⟨C, hC, hdet⟩ := hread δ hν hδ
    refine ⟨C, hC, ?_⟩
    intro x hx
    have hu := hU.mem_nhds hx.1
    exact (hdet a b h κ η x (ha.contDiffAt hu) (hb.contDiffAt hu) (hh.contDiffAt hu)
      (hnorm x hx.1).1 hx.2.1 hx.2.2).2
  · filter_upwards [ae_restrict_mem hU.measurableSet, hka, hehb, hzero a ha, hzero b hb]
      with x hxu hax hbx hza hzb
    intro hx e s w r hea heb _ P
    obtain ⟨hab, hhx⟩ := hnorm x hxu
    have hor : a x = 0 ∨ b x = 0 := by
      by_contra! hn
      have hne : h x ≠ 0 := norm_ne_zero_iff.mp (by rw [hhx]; exact one_ne_zero)
      apply hx
      refine ⟨hxu, hax hn.1, ?_⟩
      rw [mul_assoc]
      exact hbx (mul_ne_zero hne (pow_ne_zero ν hn.2))
    have hw (j : Fin 3) : w j = 0 := by
      rcases hor with ha0 | hb0
      · have hbne : b x ≠ 0 := by
          intro hb0
          simp [ha0, hb0] at hab
        have hz : w j * star (b x) = 0 := by
          simpa [hza ha0, ha0] using (hea j).symm
        exact (mul_eq_zero.mp hz).resolve_right (star_ne_zero.mpr hbne)
      · have hane : a x ≠ 0 := by
          intro ha0
          simp [ha0, hb0] at hab
        have hz : w j * star (a x) = 0 := by
          simpa [hzb hb0, hb0] using (heb j).symm
        exact (mul_eq_zero.mp hz).resolve_right (star_ne_zero.mpr hane)
    apply Matrix.det_eq_zero_of_row_eq_zero (1 : Fin 3)
    intro j
    change (w j).re = 0
    rw [hw, Complex.zero_re]

end KnotHolonomy.ProofExecution20261113.OriginalTwoSlitChoiceSeesTheWholePhysicalJacobianIncludingItsZeroLocus
