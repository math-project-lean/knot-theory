import KnotHolonomy.FullContracts20261013.CobordismPerturbationData

noncomputable section

open Set
open scoped ContDiff Topology
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Unknotting.KnotType

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedStagesHaveTheirActualFixedCutoffs

/-- The two translated factors have closed support inside the prescribed open slab. -/
private theorem transition_bump_support :
    tsupport (fun r : ℝ => Real.smoothTransition (4 * (r - 3 / 2)) *
      Real.smoothTransition (4 * (5 / 2 - r))) ⊆ Icc (3 / 2 : ℝ) (5 / 2) := by
  apply closure_minimal _ isClosed_Icc
  intro r hr
  change Real.smoothTransition (4 * (r - 3 / 2)) *
    Real.smoothTransition (4 * (5 / 2 - r)) ≠ 0 at hr
  constructor
  · apply not_lt.mp
    intro h
    have hArgument : 4 * (r - 3 / 2) ≤ 0 := by linarith
    exact hr (by rw [Real.smoothTransition.zero_of_nonpos hArgument, zero_mul])
  · apply not_lt.mp
    intro h
    have hArgument : 4 * (5 / 2 - r) ≤ 0 := by linarith
    exact hr (by rw [Real.smoothTransition.zero_of_nonpos hArgument, mul_zero])

theorem the_original_perturbed_stages_have_their_actual_fixed_cutoffs :
  ∀ {K : Representative}
    (family : ∀ side : Bool, FloerPerturbations.WeightedFamily
      (ASDGeometry.endKnot (K := K) side))
    (fixed transition : ℕ → Bool → FloerPerturbations.Perturbation),
    ∃ Q : CobordismPerturbations.FixedEndSequenceData K,
      Q.transition = transition ∧
      (∀ side r, Q.cutoff side r = Real.smoothTransition ((r - 1) / 2)) ∧
      (∀ side r, Q.bump side r =
        Real.smoothTransition (4 * (r - 3 / 2)) *
          Real.smoothTransition (4 * (5 / 2 - r))) ∧
      (∀ side, Q.bump side 2 = 1) ∧
      (∀ n, let P := Q.stage family fixed n;
        P.family = family ∧ P.fixed = fixed n ∧ P.transition = transition n ∧
        P.cutoff = Q.cutoff ∧ P.bump = Q.bump ∧ P.CutoffConditions) ∧
      ((∀ side, Filter.Tendsto (fun n => ‖fixed n side‖) Filter.atTop (𝓝 0)) →
       (∀ side, Filter.Tendsto (fun n => ‖transition n side‖) Filter.atTop (𝓝 0)) →
       Q.SmallOutput fixed) := by
  intro K family fixed transition
  let cut (r : ℝ) := Real.smoothTransition ((r - 1) / 2)
  let bump (r : ℝ) := Real.smoothTransition (4 * (r - 3 / 2)) *
    Real.smoothTransition (4 * (5 / 2 - r))
  have hCutAffine : ContDiff ℝ ∞ (fun r : ℝ => (r - 1) / 2) :=
    (contDiff_id.sub contDiff_const).div_const 2
  have hBumpLeft : ContDiff ℝ ∞ (fun r : ℝ => 4 * (r - 3 / 2)) :=
    contDiff_const.mul (contDiff_id.sub contDiff_const)
  have hBumpRight : ContDiff ℝ ∞ (fun r : ℝ => 4 * (5 / 2 - r)) :=
    contDiff_const.mul (contDiff_const.sub contDiff_id)
  have hCutSmooth : ContDiff ℝ ∞ cut := Real.smoothTransition.contDiff.comp hCutAffine
  have hBumpSmooth : ContDiff ℝ ∞ bump :=
    (Real.smoothTransition.contDiff.comp hBumpLeft).mul
      (Real.smoothTransition.contDiff.comp hBumpRight)
  have hBumpCenter : bump 2 = 1 := by
    have hLeft : 1 ≤ 4 * ((2 : ℝ) - 3 / 2) := by norm_num
    have hRight : 1 ≤ 4 * (5 / 2 - (2 : ℝ)) := by norm_num
    simp [bump, Real.smoothTransition.one_of_one_le hLeft, Real.smoothTransition.one_of_one_le hRight]
  have hSupport : tsupport bump ⊆ Ioo (1 : ℝ) 3 := by
    intro r hr
    have hClosed := transition_bump_support hr
    exact ⟨by linarith [hClosed.1], by linarith [hClosed.2]⟩
  let Q : CobordismPerturbations.FixedEndSequenceData K :=
    { transition := transition
      cutoff := fun _ => cut
      bump := fun _ => bump }
  refine ⟨Q, rfl, (fun _ _ => rfl), (fun _ _ => rfl), (fun _ => hBumpCenter), ?_, ?_⟩
  · intro n
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
    refine
      { cutoff_smooth := fun _ => hCutSmooth
        bump_smooth := fun _ => hBumpSmooth
        cutoff_zero := ?_
        cutoff_one := ?_
        cutoff_bounds := fun _ r =>
          ⟨Real.smoothTransition.nonneg ((r - 1) / 2), Real.smoothTransition.le_one ((r - 1) / 2)⟩
        bump_support := fun _ => hSupport
        bump_nonzero := ?_ }
    · intro _ r hr
      exact Real.smoothTransition.zero_of_nonpos (by linarith)
    · intro _ r hr
      exact Real.smoothTransition.one_of_one_le (by linarith)
    · intro _
      exact ⟨2, by change bump 2 ≠ 0; rw [hBumpCenter]; exact one_ne_zero⟩
  · intro hFixed hTransition
    exact ⟨hFixed, hTransition⟩

#print axioms the_original_perturbed_stages_have_their_actual_fixed_cutoffs

end KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedStagesHaveTheirActualFixedCutoffs
