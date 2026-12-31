import KnotHolonomy.ProofExecution20261113.OriginalContinuousSpectralLiftIsTheUniqueRealPhaseOnTheClosedInterval

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set KnotHolonomy KnotHolonomy.Dots.Interface KnotHolonomy.Handoff20261011
open KnotHolonomy.Dots.Development.FlatCorrespondence
open scoped Topology
set_option maxHeartbeats 5500000
set_option maxRecDepth 6800
open KnotHolonomy.ProofExecution20261113.OriginalContinuousSpectralLiftIsTheUniqueRealPhaseOnTheClosedInterval

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeVariationWithTheActualDenseLiftDeterminesTheEntireIntegralAction

theorem the_actual_phase_and_native_interval_variation_determine_the_real_integral_action_including_both_endpoints :
  ∀ (m : ℕ) (hm : 2 ≤ m) (d : ParameterInterval m → ℝ),
    Continuous d →
    (∀ x : ParameterInterval m, x.val = birthTargetLowerResidue m → d x = 0) →
    (∀ x : ParameterInterval m, x ∈ spectralParameters m →
      Complex.exp (((-(d x) : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((((KnotHolonomy.concretePhaseModel m hm).beta
          (2 * Real.pi * (x : ℝ)) : ℝ) : ℂ) * Complex.I)) →
    (∀ x : ParameterInterval m,
      d x = -(KnotHolonomy.concretePhaseModel m hm).beta (2 * Real.pi * x.val)) ∧
    (∀ S : ℝ → ℝ,
      let U := birthTargetTerminalParameter m hm
      let Ω : ℝ → ℝ := fun u => birthPhaseAngle m u / (2 * Real.pi)
      ContinuousOn Ω (Icc 0 U) →
      ContinuousOn S (Icc 0 U) → S 0 = 0 →
      (∀ u ∈ Ioo 0 U, ∃ (x : ParameterInterval m) (v : ℝ), x.val = Ω u ∧
        HasDerivAt Ω v u ∧ HasDerivAt S ((2 / Real.pi) * d x * v) u) →
      ∀ x : ParameterInterval m, S (birthTargetParameter m hm x.val) =
        (KnotHolonomy.concretePhaseModel m hm).action x.val) := by
  intro m hm d hd hbirth htest
  have hphase :=
    the_dense_exponential_test_with_the_original_birth_anchor_determines_the_unique_real_phase_difference
      m hm d hd hbirth htest
  refine ⟨hphase, ?_⟩
  intro S U Ω hΩ hS hS0 hvar
  let A := concretePhaseModel m hm
  have hmap : MapsTo Ω (Icc 0 U) (birthTargetResidueInterval m) := by
    intro u hu
    have him : u ∈ birthTargetParameter m hm '' birthTargetResidueInterval m := by
      rw [birthTargetParameter_image m hm]
      exact hu
    obtain ⟨w, hw, rfl⟩ := him
    have he : Ω (birthTargetParameter m hm w) = w := birthTargetParameter_residue m hm hw
    rwa [he]
  have hA : ContinuousOn (A.action ∘ Ω) (Icc 0 U) :=
    (A.action_continuousOn (by exact_mod_cast hm)).comp hΩ hmap
  let F := fun u => S u - A.action (Ω u)
  have hF : ContinuousOn F (Icc 0 U) := hS.sub hA
  have hF0 : F 0 = 0 := by
    have h0 : Ω 0 = birthFrequency (m : ℝ) := (birthTargetLowerResidue_eq_phase m hm).symm
    change S 0 - A.action (Ω 0) = 0
    rw [hS0, h0, A.action_birth, sub_zero]
  have hD (u : ℝ) (hu : u ∈ Ioo 0 U) : HasDerivAt F 0 u := by
    obtain ⟨x, v, hx, hv, hSv⟩ := hvar u hu
    have hu' := mem_Icc_of_Ioo hu
    have hi : birthTargetParameter m hm (Ω u) = u :=
      birthTargetParameter_phase_leftInverse m hm hu'
    have hw := hmap hu'
    have hl : birthTargetLowerResidue m < Ω u := by
      refine lt_of_le_of_ne hw.1 ?_
      intro he
      rw [← he, birthTargetParameter_lower] at hi
      exact hu.1.ne hi
    have hr : Ω u < birthTargetUpperResidue m := by
      refine lt_of_le_of_ne hw.2 ?_
      intro he
      rw [he] at hi
      exact hu.2.ne hi.symm
    have hθ : 2 * Real.pi * Ω u ∈ Ioo (2 * Real.pi * birthFrequency (m : ℝ))
        (3 / (5 * (m : ℝ))) := by
      constructor
      · exact mul_lt_mul_of_pos_left hl (by positivity)
      · rw [← birthTargetUpperResidue_phase m hm]
        exact mul_lt_mul_of_pos_left hr (by positivity)
    have hc := A.continuous_phase.mono (Ioo_subset_Icc_self)
    have hint := intervalIntegral.integral_hasDerivAt_right
      ((A.continuous_phase.mono (Icc_subset_Icc le_rfl hθ.2.le)).intervalIntegrable_of_Icc hθ.1.le)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hc _ hθ)
      (hc.continuousAt (isOpen_Ioo.mem_nhds hθ))
    have hcomp : HasDerivAt (A.action ∘ Ω)
        ((2 / Real.pi) * d x * v) u := by
      rw [hphase x, hx]
      change HasDerivAt (A.action ∘ Ω) ((2 / Real.pi) * -A.beta (2 * Real.pi * Ω u) * v) u
      rw [show (2 / Real.pi) * -A.beta (2 * Real.pi * Ω u) * v =
          -(1 / Real.pi ^ 2) * (A.beta (2 * Real.pi * Ω u) * (2 * Real.pi * v)) by
            field_simp]
      exact (hint.comp u (hv.const_mul (2 * Real.pi))).const_mul (-(1 / Real.pi ^ 2))
    have hdiff := hSv.sub hcomp
    rw [sub_self] at hdiff
    exact hdiff
  intro x
  have hx : birthTargetParameter m hm x.val ∈ Icc 0 U := by
    change birthTargetParameter m hm x.val ∈ Icc 0 (birthTargetTerminalParameter m hm)
    rw [← birthTargetParameter_image m hm]
    exact ⟨x.val, x.property, rfl⟩
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun _ => (0 : ℝ)) hx.1
    (hF.mono (Icc_subset_Icc le_rfl hx.2))
    (fun u hu => hD u ⟨hu.1, hu.2.trans_le hx.2⟩) intervalIntegrable_const
  have hz : F (birthTargetParameter m hm x.val) = 0 := by
    simpa only [intervalIntegral.integral_zero, hF0, sub_zero] using he.symm
  have hres : Ω (birthTargetParameter m hm x.val) = x.val :=
    birthTargetParameter_residue m hm x.property
  change S (birthTargetParameter m hm x.val) - A.action (Ω (birthTargetParameter m hm x.val)) = 0 at hz
  rw [hres] at hz
  exact sub_eq_zero.mp hz

end KnotHolonomy.ProofExecution20261113.OriginalNativeVariationWithTheActualDenseLiftDeterminesTheEntireIntegralAction
