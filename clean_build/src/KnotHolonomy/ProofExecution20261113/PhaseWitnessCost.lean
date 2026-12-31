import KnotHolonomy.ProofExecution20261113.DirectPhaseFinal

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
namespace KnotHolonomy.ProofExecution20261113.PhaseWitnessCost
open KnotHolonomy.Dots.Interface
open KnotHolonomy.ProofExecution20261021.SourceAlignedFloerReceivers
open KnotHolonomy.ProofExecution20261113.DirectPhaseFinal

run_cmd do Lean.logInfo "PHASE_WITNESS:BEGIN_NOT_PASS"

theorem finiteLabelNonpositive (ω e : ℝ) (g p q r : ℤ)
    (hω : 0 < ω) (hω8 : ω ≤ 1 / 8) (he : e ≤ 4 * ω)
    (hglo : -3 ≤ g) (hghi : g ≤ 3) (hgrade : g = 1 + 4 * p)
    (hlattice : q = 2 * p + 4 * r)
    (hstrict : (p : ℝ) + (2 * ω - 1 / 2) * (q : ℝ) < e) :
    (p : ℝ) + (2 * ω - 1 / 2) * (q : ℝ) ≤ 0 := by
  have hp : p = -1 ∨ p = 0 := by omega
  have hq : (q : ℝ) = 2 * (p : ℝ) + 4 * (r : ℝ) := by exact_mod_cast hlattice
  have heta : 2 * ω - 1 / 2 < 0 := by linarith
  have hr : 0 ≤ r := by
    by_contra hn
    have hrneg : r ≤ -1 := by omega
    have hrreal : (r : ℝ) ≤ -1 := by exact_mod_cast hrneg
    have hprod : 0 ≤ (2 * ω - 1 / 2) * ((r : ℝ) + 1) :=
      mul_nonneg_of_nonpos_of_nonpos heta.le (by linarith)
    rcases hp with hp | hp <;> simp only [hp, Int.cast_neg, Int.cast_one, Int.cast_zero] at hq hstrict ⊢ <;> nlinarith
  have hrreal : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hprod : (2 * ω - 1 / 2) * (r : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg heta.le hrreal
  rcases hp with hp | hp <;> simp only [hp, Int.cast_neg, Int.cast_one, Int.cast_zero] at hq ⊢ <;> nlinarith

run_cmd do Lean.logInfo "PHASE_WITNESS:ARITH_DECLARED_NOT_PASS"

theorem epsilonCost (ω e : ℝ) (P : ℕ) (g : ℤ)
    (hω : 0 < ω) (hω8 : ω ≤ 1 / 8) (he : e ≤ 4 * ω)
    (hglo : -3 ≤ g) (hghi : g ≤ 3)
    (hwitness : ∀ ε : ℝ, 0 < ε → ∃ p q r : ℤ,
      g = 1 + 4 * p ∧ q = 2 * p + 4 * r ∧
      (p : ℝ) + (2 * ω - 1 / 2) * (q : ℝ) < e ∧
      e - ((p : ℝ) + (2 * ω - 1 / 2) * (q : ℝ)) ≤ 8 * (P : ℝ) * ω^2 + ε) :
    e ≤ 8 * (P : ℝ) * ω^2 := by
  by_contra hn
  have hd : 0 < e - 8 * (P : ℝ) * ω^2 := by linarith
  obtain ⟨p, q, r, hgrade, hlattice, hstrict, hcost⟩ := hwitness ((e - 8 * (P : ℝ) * ω^2) / 2) (by linarith)
  have hw := finiteLabelNonpositive ω e g p q r hω hω8 he hglo hghi hgrade hlattice hstrict
  linarith

run_cmd do Lean.logInfo "PHASE_WITNESS:LIMIT_DECLARED_NOT_PASS"

def ActualWitnessSupply : Prop :=
  ∀ x : SourceSpectralPoint, ∃ g : ℤ, -3 ≤ g ∧ g ≤ 3 ∧
    ∀ d : x.WorkingDisk, ∀ ε : ℝ, 0 < ε → ∃ p q r : ℤ,
      g = 1 + 4 * p ∧ q = 2 * p + 4 * r ∧
      (p : ℝ) + (2 * (x.parameter : ℝ) - 1 / 2) * (q : ℝ) < x.phaseAction ∧
      x.phaseAction - ((p : ℝ) + (2 * (x.parameter : ℝ) - 1 / 2) * (q : ℝ)) ≤
        8 * (SourceSpectralPoint.workingPositiveCount d : ℝ) * (x.parameter : ℝ)^2 + ε

theorem ActualWitnessSupply_value : ActualWitnessSupply =
  (∀ x : SourceSpectralPoint, ∃ g : ℤ, -3 ≤ g ∧ g ≤ 3 ∧
    ∀ d : x.WorkingDisk, ∀ ε : ℝ, 0 < ε → ∃ p q r : ℤ,
      g = 1 + 4 * p ∧ q = 2 * p + 4 * r ∧
      (p : ℝ) + (2 * (x.parameter : ℝ) - 1 / 2) * (q : ℝ) < x.phaseAction ∧
      x.phaseAction - ((p : ℝ) + (2 * (x.parameter : ℝ) - 1 / 2) * (q : ℝ)) ≤
        8 * (SourceSpectralPoint.workingPositiveCount d : ℝ) * (x.parameter : ℝ)^2 + ε) := rfl

theorem actualParameterBounds (x : SourceSpectralPoint) :
    0 < (x.parameter : ℝ) ∧ (x.parameter : ℝ) ≤ 1 / 8 := by
  have hm : (2 : ℝ) ≤ x.m := by exact_mod_cast x.hm
  have hb := (KnotHolonomy.birthFrequency_bounds hm).1
  have hx := x.spectral
  change KnotHolonomy.birthFrequency (x.m : ℝ) < (x.parameter : ℝ) ∧
    (x.parameter : ℝ) < 3 / (10 * Real.pi * (x.m : ℝ)) ∧ _ at hx
  have hden : 0 < 10 * Real.pi * (x.m : ℝ) := by positivity
  have hdiv : 3 / (10 * Real.pi * (x.m : ℝ)) ≤ (1 : ℝ) / 8 := by
    apply (div_le_iff₀ hden).2
    nlinarith [Real.pi_gt_three, mul_nonneg (show 0 ≤ Real.pi - 3 by linarith [Real.pi_gt_three]) (show 0 ≤ (x.m : ℝ) - 2 by linarith)]
  exact ⟨lt_trans hb hx.1, le_trans hx.2.1.le hdiv⟩

theorem actualPhaseBound (x : SourceSpectralPoint) : x.phaseAction ≤ 4 * (x.parameter : ℝ) := by
  have hm : (2 : ℝ) ≤ (x.m : ℝ) := by exact_mod_cast x.hm
  have hmpos : (0 : ℝ) < (x.m : ℝ) := by linarith
  let model := KnotHolonomy.concretePhaseModel x.m x.hm
  have hcont : ContinuousOn model.beta
      (Set.Icc (2 * Real.pi * KnotHolonomy.birthFrequency (x.m : ℝ))
        (2 * Real.pi * (3 / (10 * Real.pi * (x.m : ℝ))))) := by
    rw [KnotHolonomy.scaled_holonomy_endpoint (x.m : ℝ) hmpos]
    exact model.continuous_phase
  have hphase : ∀ t ∈
      Set.Icc (2 * Real.pi * KnotHolonomy.birthFrequency (x.m : ℝ))
        (2 * Real.pi * (3 / (10 * Real.pi * (x.m : ℝ)))),
      -2 * Real.pi ≤ model.beta t ∧ model.beta t ≤ 0 := by
    rw [KnotHolonomy.scaled_holonomy_endpoint (x.m : ℝ) hmpos]
    exact model.phase_range
  have hb := KnotHolonomy.holonomyAction_bounds_on
    (beta := model.beta) (w0 := KnotHolonomy.birthFrequency (x.m : ℝ))
    (hi := 3 / (10 * Real.pi * (x.m : ℝ)))
    (w := (x.parameter : ℝ)) x.parameter.property hcont hphase
  change 0 ≤ model.action x.parameter ∧
    model.action x.parameter ≤ 4 * ((x.parameter : ℝ) - KnotHolonomy.birthFrequency (x.m : ℝ)) at hb
  have hbirth := (KnotHolonomy.birthFrequency_bounds hm).1
  change model.action x.parameter ≤ 4 * (x.parameter : ℝ)
  linarith [hb.2]

theorem actualSupplyToWorkingCost (h : ActualWitnessSupply) : DirectPhaseWorkingCost := by
  intro x d
  obtain ⟨g, hglo, hghi, hw⟩ := h x
  exact epsilonCost (x.parameter : ℝ) x.phaseAction (SourceSpectralPoint.workingPositiveCount d) g
    (actualParameterBounds x).1 (actualParameterBounds x).2 (actualPhaseBound x) hglo hghi (hw d)

run_cmd do Lean.logInfo "PHASE_WITNESS:SOURCE_EOF_NOT_PASS"
end KnotHolonomy.ProofExecution20261113.PhaseWitnessCost
