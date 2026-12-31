import KnotHolonomy.ConcretePhase
import KnotHolonomy.RankOneGamma

/-!
# Concrete phase actions and definition-based rank-one spectral values

There is no assumed PhaseModel instance or assumed spectrality formula here.
The family coefficients and structural filtration/crossing upper bounds are
explicit inputs. Realization by singular instantons remains outside this file.
-/

noncomputable section
namespace KnotHolonomy

open Set

/-- The actual Laurent period is negative everywhere on the closed small interval. -/
theorem small_holonomy_period_neg (m : ℕ) (hm : 2 ≤ m)
    (x : HolonomyInterval (m : ℝ) (birthFrequency (m : ℝ))) :
    2 * (x : ℝ) - 1 / 2 < 0 := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hpi := Real.pi_gt_three
  have htop : 3 / (10 * Real.pi * (m : ℝ)) < 1 / 4 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg Real.pi_pos.le (show 0 ≤ (m : ℝ) - 2 by linarith)]
  have hx := lt_of_le_of_lt x.property.2 htop
  linarith

/-- An actual rank-one complex whose action is the constructed Riley phase integral. -/
def concreteRankOneAt (m : ℕ) (hm : 2 ≤ m) (ell : ℤ)
    (a : HolonomyInterval (m : ℝ) (birthFrequency (m : ℝ)) → RankOne.Series)
    (ha : ∀ x, a x ≠ 0)
    (x : HolonomyInterval (m : ℝ) (birthFrequency (m : ℝ))) : RankOne.Model where
  ell := ell
  e := (concretePhaseModel m hm).action x
  eta := 2 * (x : ℝ) - 1 / 2
  eta_neg := small_holonomy_period_neg m hm x
  a := a x
  a_ne := ha x

/-- Spectrality is deduced from the actual special-cycle infimum calculation. -/
theorem concreteRankOne_spectral (m : ℕ) (hm : 2 ≤ m) (ell : ℤ)
    (a : HolonomyInterval (m : ℝ) (birthFrequency (m : ℝ)) → RankOne.Series)
    (ha : ∀ x, a x ≠ 0)
    (x : HolonomyInterval (m : ℝ) (birthFrequency (m : ℝ))) :
    ∃ j : ℤ, (concreteRankOneAt m hm ell a ha x).Gamma_model1 =
      (concretePhaseModel m hm).action x - (ell : ℝ) +
        (j : ℝ) * (2 * (x : ℝ) - 1 / 2) := by
  refine ⟨-(a x).order, ?_⟩
  exact (concreteRankOneAt m hm ell a ha x).Gamma_model1_spectral

/-- All three agreed layers are joined: the phase model is constructed,
the invariant is an actual infimum, and the valuation relation is a theorem.
Only structural filtration and geometric-style upper costs remain inputs. -/
theorem concreteRankOne_crossing_lower_bound
    (m : ℕ) (hm : 2 ≤ m) (ell : ℤ) (P : ℕ)
    (a : HolonomyInterval (m : ℝ) (birthFrequency (m : ℝ)) → RankOne.Series)
    (ha : ∀ x, a x ≠ 0)
    (D : Set (HolonomyInterval (m : ℝ) (birthFrequency (m : ℝ)))) (hD : Dense D)
    (hfiltered : ∀ x ∈ D, (concreteRankOneAt m hm ell a ha x).DifferentialFiltered)
    (hupper : ∀ x ∈ D, (concreteRankOneAt m hm ell a ha x).Gamma_model1 ≤
      8 * (m : ℝ) * (x : ℝ) ^ 2)
    (hcost : ∀ x ∈ D, (concreteRankOneAt m hm ell a ha x).Gamma_model1 ≤
      8 * (P : ℝ) * (x : ℝ) ^ 2) :
    Nat.ceil ((m : ℝ) / 87) ≤ P := by
  apply (concretePhaseModel m hm).crossing_lower_bound (by exact_mod_cast hm) ell P D hD
    (fun x => (concreteRankOneAt m hm ell a ha x).Gamma_model1)
  · intro x _
    exact concreteRankOne_spectral m hm ell a ha x
  · intro x hx
    exact ⟨(concreteRankOneAt m hm ell a ha x).Gamma_model1_nonneg (hfiltered x hx), hupper x hx⟩
  · exact hcost

end KnotHolonomy