import KnotHolonomy.Unknotting.DiagramEquivalence.PlanarMovieFiniteness

/-!
# Actual critical events in the angle interfaces

The existing literal critical-time classification supplies actual unordered
Circle supports. Enumerating those supports and lifting actual nodes through
Circle.exp gives the domain and actual test zeros used by angle-based RII/RIII
localization. No diagram move or new movie classification is assumed.
-/

noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Unknotting.DiagramEquivalence.CriticalEventAngles

open PlanarMovieJets GenericPlanarMovie PlanarMovieSeparation PlanarMovieFiniteness

/-- Actual distinct Circle nodes admit angle lifts at precisely the same
interior time; domain membership preserves distinctness on Circle. -/
theorem exists_angleConfig {n : ℕ} (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (nodes : Fin n → Circle) (hi : Injective nodes) :
    ∃ x : AngleConfig n, x.1 = t ∧ x ∈ domain n ∧
      ∀ i, Circle.exp (x.2 i) = nodes i := by
  let x : AngleConfig n := (t, fun i => Complex.arg (nodes i))
  have he : ∀ i, Circle.exp (x.2 i) = nodes i := fun i => Circle.exp_arg (nodes i)
  refine ⟨x, rfl, ⟨ht, ?_⟩, he⟩
  intro i j hij
  apply hi
  exact (he i).symm.trans (hij.trans (he j))

/-- A true zero in the intrinsic actual Circle jet frame lifts to a true zero
of the existing angular test, with all source nodes retained. -/
theorem exists_test_angleConfig {H : Homotopy} {n : ℕ} {Y : Type*} [Zero Y]
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (a : Param) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (nodes : Fin n → Circle) (hi : Injective nodes) (T : JetData n → Y)
    (hz : T (circleFrame H a t nodes) = 0) :
    ∃ x : AngleConfig n, x.1 = t ∧ x ∈ domain n ∧ test T H (a, x) = 0 ∧
      ∀ i, Circle.exp (x.2 i) = nodes i := by
  obtain ⟨x, hxt, hx, he⟩ := exists_angleConfig t ht nodes hi
  refine ⟨x, hxt, hx, ?_, he⟩
  change T (jets H (a, x)) = 0
  rw [circleFrame_from_angles hH a t nodes x hxt he]
  exact hz

/-- The two distinct nodes of an actual unordered tangent event give a
literal domain-two angular configuration and a true RII test zero. -/
theorem tangency_event_angles {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (S : Finset Circle) (hS : TangencyEvent H a t S) :
    ∃ x : AngleConfig 2, x.1 = t ∧ x ∈ domain 2 ∧ test riiTest H (a, x) = 0 := by
  classical
  obtain ⟨p, q, hpq, _, hv, hd⟩ := hS
  let nodes : Fin 2 → Circle := ![p, q]
  have hi : Injective nodes := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [nodes]
  have hz : riiTest (circleFrame H a t nodes) = 0 := by
    apply Prod.ext
    · change circleJet H a t p 0 - circleJet H a t q 0 = 0
      simpa [circleJet] using sub_eq_zero.mpr hv
    · change detPlane (circleJet H a t p 1) (circleJet H a t q 1) = 0
      simpa only [circleJet, circleVelocity, iteratedDeriv_one] using hd
  obtain ⟨x, hxt, hx, hzero, _⟩ := exists_test_angleConfig hH a t ht nodes hi riiTest hz
  exact ⟨x, hxt, hx, hzero⟩

/-- Enumerate the genuine three-element unordered support of an actual
triple event, then lift its actual coincident nodes to the angular domain. -/
theorem triple_event_angles {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (S : Finset Circle) (hS : TripleEvent H a t S) :
    ∃ x : AngleConfig 3, x.1 = t ∧ x ∈ domain 3 ∧ test tripleTest H (a, x) = 0 := by
  classical
  obtain ⟨hcard, y, hy⟩ := hS
  have hc : Fintype.card ↥S = 3 := by simpa using hcard
  let e : ↥S ≃ Fin 3 := Fintype.equivFinOfCardEq hc
  let nodes : Fin 3 → Circle := fun i => (e.symm i).val
  have hi : Injective nodes := by
    intro i j hij
    apply e.symm.injective
    exact Subtype.ext hij
  have he (i j : Fin 3) : planeFamily H a t (nodes i) = planeFamily H a t (nodes j) :=
    (hy _ (e.symm i).property).trans (hy _ (e.symm j).property).symm
  have hz : tripleTest (circleFrame H a t nodes) = 0 := by
    apply Prod.ext
    · change circleJet H a t (nodes 0) 0 - circleJet H a t (nodes 1) 0 = 0
      simpa [circleJet] using sub_eq_zero.mpr (he 0 1)
    · change circleJet H a t (nodes 0) 0 - circleJet H a t (nodes 2) 0 = 0
      simpa [circleJet] using sub_eq_zero.mpr (he 0 2)
  obtain ⟨x, hxt, hx, hzero, _⟩ := exists_test_angleConfig hH a t ht nodes hi tripleTest hz
  exact ⟨x, hxt, hx, hzero⟩

/-- Existing actual critical-support classification yields the exact three
consumer interfaces. RI retains the actual Circle cusp; RII/RIII retain a
true angle-domain configuration and actual jet-test zero at the same time. -/
theorem critical_event_angles_of_interior {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} {t : ℝ} (hti : t ∈ Ioo (0 : ℝ) 1) (ht : t ∈ criticalTimes H a) :
    (∃ p : Circle, CuspEvent H a t p) ∨
      (∃ x : AngleConfig 2, x.1 = t ∧ x ∈ domain 2 ∧ test riiTest H (a, x) = 0) ∨
      (∃ x : AngleConfig 3, x.1 = t ∧ x ∈ domain 3 ∧ test tripleTest H (a, x) = 0) := by
  obtain ⟨e, he⟩ := exists_criticalSupport_of_mem ht
  cases e with
  | cusp p => exact Or.inl ⟨p, he⟩
  | tangency S => exact Or.inr (Or.inl (tangency_event_angles hH hti S he))
  | triple S => exact Or.inr (Or.inr (triple_event_angles hH hti S he))

/-- Regular actual endpoints establish interiority, so every literal critical
time has the exact actual RI/RII/RIII event interface without a new field. -/
theorem critical_event_angles {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (h0 : RegularSlice H a 0) (h1 : RegularSlice H a 1)
    {t : ℝ} (ht : t ∈ criticalTimes H a) :
    (∃ p : Circle, CuspEvent H a t p) ∨
      (∃ x : AngleConfig 2, x.1 = t ∧ x ∈ domain 2 ∧ test riiTest H (a, x) = 0) ∨
      (∃ x : AngleConfig 3, x.1 = t ∧ x ∈ domain 3 ∧ test tripleTest H (a, x) = 0) :=
  critical_event_angles_of_interior hH (criticalTimes_mem_Ioo h0 h1 ht) ht

/-- Apply the proved event bridge to the actual finite movie's exact times.
The finite package is the existing analytic construction, not a new event
classification or a local diagram-equivalence premise. -/
theorem finite_movie_event_angles {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (M : FinitePlanarMovie H a) {t : ℝ} (ht : t ∈ M.times) :
    (∃ p : Circle, CuspEvent H a t p) ∨
      (∃ x : AngleConfig 2, x.1 = t ∧ x ∈ domain 2 ∧ test riiTest H (a, x) = 0) ∨
      (∃ x : AngleConfig 3, x.1 = t ∧ x ∈ domain 3 ∧ test tripleTest H (a, x) = 0) :=
  critical_event_angles_of_interior hH (M.times_interior t ht) ((M.times_exact t).mp ht)

end KnotHolonomy.Unknotting.DiagramEquivalence.CriticalEventAngles