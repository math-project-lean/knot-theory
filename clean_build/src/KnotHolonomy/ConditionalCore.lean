import KnotHolonomy.SpectralWindow
import KnotHolonomy.IntegerLock
import KnotHolonomy.DenseBounds
import KnotHolonomy.ActionBounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Conditional assembly of the holonomy argument

The real action, integer grading, dense spectral data and crossing estimate are
explicit hypotheses. No knot type, Chern--Simons construction, or instanton
invariant is postulated here. In particular these theorems are not yet a
formal proof of an actual unknotting-number statement.
-/

namespace KnotHolonomy

open Set

/-- The closed parameter interval used only for continuous numerical data.
Spectral data are required on a dense subset, so no invariant at the reducible
birth endpoint is assumed. -/
abbrev HolonomyInterval (m w0 : ℝ) := Icc w0 (3 / (10 * Real.pi * m))

/-- Dense fixed-grade spectral data and the geometric upper window force the
grade shift to vanish and identify all supplied spectral values with the action. -/
theorem zero_grade_and_spectral_value
    (m w0 : ℝ) (ell : ℤ) (action : ℝ → ℝ)
    (hm : 2 ≤ m) (hw0 : 0 < w0)
    (ha_lower : 1 / (4 * Real.pi) ≤ m * w0)
    (ha_upper : m * w0 ≤ 91 / (360 * Real.pi))
    (hcont : ContinuousOn action (HolonomyInterval m w0))
    (hbirth : action w0 = 0)
    (hend_lo : 0 ≤ action (3 / (10 * Real.pi * m)))
    (hend_hi : action (3 / (10 * Real.pi * m)) ≤
      4 * (3 / (10 * Real.pi * m) - w0))
    (D : Set (HolonomyInterval m w0)) (hD : Dense D)
    (spectral : HolonomyInterval m w0 → ℝ)
    (hspectrum : ∀ x ∈ D, ∃ j : ℤ,
      spectral x = action x - (ell : ℝ) + (j : ℝ) * (2 * (x : ℝ) - 1 / 2))
    (hwindow : ∀ x ∈ D, 0 ≤ spectral x ∧ spectral x ≤ 8 * m * (x : ℝ) ^ 2) :
    ell = 0 ∧ ∀ x ∈ D, spectral x = action x := by
  have hwidth : 0 < 3 / (10 * Real.pi * m) - w0 :=
    (lock_numeric_bounds m w0 hm hw0 ha_upper).1
  have hends : w0 ≤ 3 / (10 * Real.pi * m) := by linarith
  let : ConnectedSpace (HolonomyInterval m w0) :=
    isConnected_iff_connectedSpace.mp (isConnected_Icc hends)
  have haction : Continuous (fun x : HolonomyInterval m w0 => action x) :=
    hcont.domRestrict
  have hnonneg : ∀ x : HolonomyInterval m w0, 0 ≤ 8 * m * (x : ℝ) ^ 2 := by
    intro x
    exact (crossing_window_lt_period m x hm (hw0.le.trans x.property.1) x.property.2).1
  have hgap : ∀ x : HolonomyInterval m w0,
      8 * m * (x : ℝ) ^ 2 < |2 * (x : ℝ) - 1 / 2| := by
    intro x
    exact (crossing_window_lt_period m x hm (hw0.le.trans x.property.1) x.property.2).2
  obtain ⟨j, hj, _⟩ := existsUnique_global_window_label
    (fun x : HolonomyInterval m w0 => action x - (ell : ℝ))
    (fun x => 2 * (x : ℝ) - 1 / 2)
    (fun x => 8 * m * (x : ℝ) ^ 2)
    (haction.sub continuous_const) (by fun_prop) (by fun_prop)
    hnonneg hgap hD (by
      intro x hx
      obtain ⟨k, hk⟩ := hspectrum x hx
      exact ⟨k, hk ▸ hwindow x hx⟩)
  let birth : HolonomyInterval m w0 := ⟨w0, le_rfl, hends⟩
  let endpoint : HolonomyInterval m w0 := ⟨3 / (10 * Real.pi * m), hends, le_rfl⟩
  have h0 := hj birth
  have h1 := hj endpoint
  simp only [birth, hbirth, zero_sub] at h0
  change 0 ≤ action (3 / (10 * Real.pi * m)) - (ell : ℝ) +
      (j : ℝ) * (2 * (3 / (10 * Real.pi * m)) - 1 / 2) ∧
    action (3 / (10 * Real.pi * m)) - (ell : ℝ) +
      (j : ℝ) * (2 * (3 / (10 * Real.pi * m)) - 1 / 2) ≤
      8 * m * (3 / (10 * Real.pi * m)) ^ 2 at h1
  obtain ⟨hell, hjzero⟩ := integer_lock m w0 ell j _ hm hw0 ha_lower ha_upper
    hend_lo hend_hi h0.1 h0.2 h1.1 h1.2
  refine ⟨hell, ?_⟩
  intro x hx
  obtain ⟨k, hk⟩ := hspectrum x hx
  have hkvalid : 0 ≤ action x - (ell : ℝ) + (k : ℝ) * (2 * (x : ℝ) - 1 / 2) ∧
      action x - (ell : ℝ) + (k : ℝ) * (2 * (x : ℝ) - 1 / 2) ≤
        8 * m * (x : ℝ) ^ 2 := hk ▸ hwindow x hx
  have hkj : k = j := window_label_unique (hnonneg x) (hgap x) hkvalid (hj x)
  simpa only [hkj, hjzero, hell, Int.cast_zero, zero_mul, sub_zero, add_zero] using hk

/-- Once identification on a dense set has been proved, an arbitrary supplied
crossing-cost bound yields the explicit linear lower bound. -/
theorem crossing_lower_from_dense_identification
    (m w0 P : ℝ) (action : ℝ → ℝ)
    (hm : 2 ≤ m) (hends : w0 ≤ 3 / (10 * Real.pi * m))
    (hcont : ContinuousOn action (HolonomyInterval m w0))
    (D : Set (HolonomyInterval m w0)) (hD : Dense D)
    (spectral : HolonomyInterval m w0 → ℝ)
    (heq : ∀ x ∈ D, spectral x = action x)
    (hcost : ∀ x ∈ D, spectral x ≤ 8 * P * (x : ℝ) ^ 2)
    (hlower : 6 / (725 * Real.pi ^ 2 * m) ≤ action (3 / (10 * Real.pi * m))) :
    m / 87 ≤ P := by
  have hall := action_cost_of_dense hD hcont.domRestrict continuous_subtype_val P heq hcost
  let endpoint : HolonomyInterval m w0 := ⟨3 / (10 * Real.pi * m), hends, le_rfl⟩
  exact linear_crossing_lower_bound m P _ (by linarith) hlower (hall endpoint)

/-- Full numerical lower-bound assembly with every nonformalized geometric or
instanton input visible as a hypothesis. -/
theorem conditional_crossing_lower_bound
    (m w0 : ℝ) (ell : ℤ) (action : ℝ → ℝ) (P : ℕ)
    (hm : 2 ≤ m) (hw0 : 0 < w0)
    (ha_lower : 1 / (4 * Real.pi) ≤ m * w0)
    (ha_upper : m * w0 ≤ 91 / (360 * Real.pi))
    (hcont : ContinuousOn action (HolonomyInterval m w0))
    (hbirth : action w0 = 0)
    (hend_lo : 0 ≤ action (3 / (10 * Real.pi * m)))
    (hend_hi : action (3 / (10 * Real.pi * m)) ≤
      4 * (3 / (10 * Real.pi * m) - w0))
    (D : Set (HolonomyInterval m w0)) (hD : Dense D)
    (spectral : HolonomyInterval m w0 → ℝ)
    (hspectrum : ∀ x ∈ D, ∃ j : ℤ,
      spectral x = action x - (ell : ℝ) + (j : ℝ) * (2 * (x : ℝ) - 1 / 2))
    (hwindow : ∀ x ∈ D, 0 ≤ spectral x ∧ spectral x ≤ 8 * m * (x : ℝ) ^ 2)
    (hcost : ∀ x ∈ D, spectral x ≤ 8 * (P : ℝ) * (x : ℝ) ^ 2)
    (hlower : 6 / (725 * Real.pi ^ 2 * m) ≤ action (3 / (10 * Real.pi * m))) :
    Nat.ceil (m / 87) ≤ P := by
  have heq := (zero_grade_and_spectral_value m w0 ell action hm hw0 ha_lower ha_upper
    hcont hbirth hend_lo hend_hi D hD spectral hspectrum hwindow).2
  have hwidth := (lock_numeric_bounds m w0 hm hw0 ha_upper).1
  have hends : w0 ≤ 3 / (10 * Real.pi * m) := by linarith
  exact nat_ceiling_bound (crossing_lower_from_dense_identification m w0 P action hm hends
    hcont D hD spectral heq hcost hlower)

end KnotHolonomy