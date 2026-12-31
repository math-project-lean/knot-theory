import KnotHolonomy.RankOnePhase
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Actual parameter domain for the Dots receiver interface

Rational points strictly inside the proved closed parameter interval are
actually dense, including at the birth and upper endpoints in the relative
topology. This is a domain theorem only: no Floer theory at the birth point
or receiver realization is asserted.
-/

noncomputable section
open Set Topology
namespace KnotHolonomy.Dots.Interface

/-- The actual closed small-holonomy parameter interval. -/
abbrev ParameterInterval (m : ℕ) :=
  HolonomyInterval (m : ℝ) (birthFrequency (m : ℝ))

/-- Spectral inputs lie strictly above birth and strictly below the endpoint,
and their actual frequency is rational. -/
def spectralParameters (m : ℕ) : Set (ParameterInterval m) :=
  {x | birthFrequency (m : ℝ) < (x : ℝ) ∧
    (x : ℝ) < 3 / (10 * Real.pi * (m : ℝ)) ∧
    ∃ q : ℚ, (q : ℝ) = (x : ℝ)}

/-- Actual rational interior parameters are dense in the whole closed interval. -/
theorem spectralParameters_dense (m : ℕ) (hm : 2 ≤ m) : Dense (spectralParameters m) := by
  let a : ℝ := birthFrequency (m : ℝ)
  let b : ℝ := 3 / (10 * Real.pi * (m : ℝ))
  have hab : a < b := birthFrequency_lt_endpoint (by exact_mod_cast hm)
  have himage : ((↑) : ParameterInterval m → ℝ) '' spectralParameters m =
      range (fun q : ℚ => (q : ℝ)) ∩ Ioo a b := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases hx with ⟨hl, hu, q, hq⟩
      exact ⟨⟨q, hq⟩, hl, hu⟩
    · rintro ⟨⟨q, hq⟩, hl, hu⟩
      refine ⟨⟨t, ?_⟩, ?_, rfl⟩
      · exact ⟨hl.le, hu.le⟩
      · exact ⟨hl, hu, q, hq⟩
  have hrat : Dense (range (fun q : ℚ => (q : ℝ))) := Rat.denseRange_cast
  have hinterior : Ioo a b ⊆ closure (range (fun q : ℚ => (q : ℝ)) ∩ Ioo a b) := by
    have hh : Ioo a b ⊆ closure (Ioo a b ∩ range (fun q : ℚ => (q : ℝ))) :=
      hrat.open_subset_closure_inter isOpen_Ioo
    simpa only [inter_comm] using hh
  have hclosed : Icc a b ⊆ closure (range (fun q : ℚ => (q : ℝ)) ∩ Ioo a b) := by
    have hh := closure_minimal hinterior isClosed_closure
    simpa only [closure_Ioo hab.ne] using hh
  apply Topology.IsInducing.subtypeVal.dense_iff.mpr
  intro x
  rw [himage]
  exact hclosed x.property

/-- Allowed meridional holonomy frequencies. -/
abbrev HolonomyParameter := Ioo (0 : ℝ) (1 / 2)

/-- Every parameter, including both closed endpoints, lies in the allowed holonomy range. This does not impose spectral/Floer data at those endpoints. -/
def parameterHolonomy (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) : HolonomyParameter :=
  ⟨(x : ℝ), by
    have hb := (birthFrequency_bounds (m := (m : ℝ)) (by exact_mod_cast hm)).1
    have hx := small_holonomy_period_neg m hm x
    constructor
    · exact lt_of_lt_of_le hb x.property.1
    · linarith⟩

end KnotHolonomy.Dots.Interface

