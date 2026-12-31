import KnotHolonomy.Unknotting.DiagramEquivalence.PlanarMovieFiniteness
import KnotHolonomy.Unknotting.DiagramEquivalence.LocalMoveCollars

/-!
# Actual critical fibres and uniform exclusion of all other strands

Actual generic tests exhaust the RI singleton, RII unordered pair, and RIII
unordered triple fibres. Compactness then separates the source complement of
any chosen open neighbourhood of the derived finite support, uniformly in
real time and plane position. No critical slice is assumed to be a Diagram,
and no neighbouring-fibre or fixed-template attachment is assumed.
-/

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
set_option autoImplicit false

namespace KnotHolonomy.Unknotting.DiagramEquivalence.CriticalFibreIsolation
open PlanarMovieJets GenericPlanarMovie PlanarMovieSeparation PlanarMovieFiniteness Reidemeister

local instance : DecidableEq Circle := Classical.decEq Circle

/-- The actual finite source support recorded by the geometric event. -/
def sourceSupport : CriticalSupport → Finset Circle
  | .cusp p => {p}
  | .tangency S => S
  | .triple S => S

variable {H : Homotopy} {a : Param}

/-- Every actual critical support has at least one source point. -/
theorem sourceSupport_nonempty {t : ℝ} {e : CriticalSupport}
    (he : IsCriticalSupport H a t e) : (sourceSupport e).Nonempty := by
  cases e with
  | cusp p => exact ⟨p, by simp [sourceSupport]⟩
  | tangency S =>
      obtain ⟨p, q, hpq, rfl, hc, hd⟩ := he
      exact ⟨p, by simp [sourceSupport]⟩
  | triple S =>
      have hc : S.card = 3 := he.1
      apply Finset.card_pos.mp
      simpa only [sourceSupport, hc] using (by norm_num : (0 : ℕ) < 3)

variable
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (h : GoodTests H a) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)

include hH h ht

/-- An actual cusp has exactly one source point in its entire projected fibre. -/
theorem ri_fibre_eq_singleton {p : Circle} (hp : CuspEvent H a t p) :
    {x : Circle | planeFamily H a t x = planeFamily H a t p} = {p} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hx
    by_contra hne
    exact double_circle_velocity_ne_zero hH h t ht (Ne.symm hne) hx.symm hp
  · rintro rfl
    rfl

/-- An actual tangent double pair exhausts the entire projected fibre. -/
theorem rii_fibre_eq_pair {p q : Circle} (hpq : p ≠ q)
    (hc : planeFamily H a t p = planeFamily H a t q)
    (hd : detPlane (circleVelocity H a t p) (circleVelocity H a t q) = 0) :
    {x : Circle | planeFamily H a t x = planeFamily H a t p} = {p, q} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · exact tangent_fiber_pair hH h t ht hpq hc hd x
  · rintro (rfl | rfl)
    · rfl
    · exact hc.symm

/-- The unordered tangency event, rather than a chosen enumeration, is the exact fibre. -/
theorem tangency_fibre_eq_support {S : Finset Circle}
    (hS : TangencyEvent H a t S) {p : Circle} (hp : p ∈ S) :
    {x : Circle | planeFamily H a t x = planeFamily H a t p} = (S : Set Circle) := by
  obtain ⟨q, r, hqr, rfl, hc, hd⟩ := hS
  rcases Finset.mem_insert.mp hp with hp | hp
  · subst p
    simpa using rii_fibre_eq_pair hH h t ht hqr hc hd
  · have hp' := Finset.mem_singleton.mp hp
    subst p
    simpa [hc] using rii_fibre_eq_pair hH h t ht hqr hc hd

omit hH in
/-- A designated actual triple excludes every fourth source in its projected fibre. -/
theorem riii_fibre_eq_support {S : Finset Circle}
    (hS : TripleEvent H a t S) {p : Circle} (hp : p ∈ S) :
    {x : Circle | planeFamily H a t x = planeFamily H a t p} = (S : Set Circle) := by
  obtain ⟨hcard, y, hy⟩ := hS
  ext x
  constructor
  · intro hx
    exact fiber_mem_of_three h t ht S hcard y hy x (hx.trans (hy p hp))
  · intro hx
    exact (hy x hx).trans (hy p hp).symm

/-- All three actual event kinds determine their entire image fibre exactly.
Only the base actual generic tests are needed; simultaneous-event separation
is stronger than this local fibre conclusion. -/
theorem critical_fibre_eq {e : CriticalSupport}
    (he : IsCriticalSupport H a t e) {p : Circle} (hp : p ∈ sourceSupport e) :
    {x : Circle | planeFamily H a t x = planeFamily H a t p} =
      (sourceSupport e : Set Circle) := by
  cases e with
  | cusp q =>
      have hpq : p = q := by simpa [sourceSupport] using hp
      subst p
      simpa [sourceSupport] using ri_fibre_eq_singleton hH h t ht he
  | tangency S => exact tangency_fibre_eq_support hH h t ht he hp
  | triple S => exact riii_fibre_eq_support h t ht he hp

/-- A pointwise form of the exact support equality, convenient for isolation. -/
theorem critical_fibre_mem_iff {e : CriticalSupport}
    (he : IsCriticalSupport H a t e) {p : Circle} (hp : p ∈ sourceSupport e) (x : Circle) :
    planeFamily H a t x = planeFamily H a t p ↔ x ∈ sourceSupport e := by
  exact Set.ext_iff.mp (critical_fibre_eq hH h t ht he hp) x

/-- Any chosen open source neighbourhood of the actual critical support
excludes all other strands in uniform small time and plane neighbourhoods. -/
theorem exists_uniform_critical_fibre_isolation {e : CriticalSupport}
    (he : IsCriticalSupport H a t e) {p : Circle} (hp : p ∈ sourceSupport e)
    (A : Set Circle) (hA : IsOpen A) (hcover : (sourceSupport e : Set Circle) ⊆ A) :
    ∃ r : ℝ, 0 < r ∧ ∀ u, dist u t < r → ∀ x,
      dist (planeFamily H a u x) (planeFamily H a t p) < r → x ∈ A := by
  apply LocalMoveCollars.exists_uniform_no_other_strands
    (fun q : ℝ × Circle => planeFamily H a q.1 q.2)
    (planeFamily_contMDiff hH a).continuous t (planeFamily H a t p) A hA
  intro x hx
  exact hcover ((critical_fibre_mem_iff hH h t ht he hp x).mp hx)

/-- Equivalently, the actual compact source complement has a uniform positive
lower bound on its image distance to the critical value. -/
theorem exists_uniform_exterior_lower_bound {e : CriticalSupport}
    (he : IsCriticalSupport H a t e) {p : Circle} (hp : p ∈ sourceSupport e)
    (A : Set Circle) (hA : IsOpen A) (hcover : (sourceSupport e : Set Circle) ⊆ A) :
    ∃ r : ℝ, 0 < r ∧ ∀ u, dist u t < r → ∀ x, x ∉ A →
      r ≤ dist (planeFamily H a u x) (planeFamily H a t p) := by
  obtain ⟨r, hr, hri⟩ := exists_uniform_critical_fibre_isolation hH h t ht he hp A hA hcover
  refine ⟨r, hr, ?_⟩
  intro u hu x hx
  exact le_of_not_gt (fun hd => hx (hri u hu x hd))

/-- Actual source arcs covering the derived support give uniform no-other-strands;
coverage of a neighbouring fibre is a conclusion, not an input. -/
theorem exists_uniform_critical_arc_isolation {e : CriticalSupport}
    (he : IsCriticalSupport H a t e) {p : Circle} (hp : p ∈ sourceSupport e)
    {n : ℕ} (arcs : Fin n → SourceArc)
    (hcover : ∀ x ∈ sourceSupport e, covered arcs x) :
    ∃ r : ℝ, 0 < r ∧ ∀ u, dist u t < r → ∀ x,
      dist (planeFamily H a u x) (planeFamily H a t p) < r → covered arcs x := by
  apply exists_uniform_critical_fibre_isolation hH h t ht he hp
    {x | covered arcs x} (LocalMoveCollars.covered_isOpen arcs)
  exact hcover

omit h in
/-- The isolated critical support also controls every vanishing actual angular
velocity elsewhere at this time, using simultaneous-event uniqueness. -/
theorem velocity_ne_zero_off_support (hgood : GoodSeparated H a) {e : CriticalSupport}
    (he : IsCriticalSupport H a t e) {x : Circle} (hx : x ∉ sourceSupport e) :
    circleVelocity H a t x ≠ 0 := by
  intro hv
  have hev : IsCriticalSupport H a t (.cusp x) := hv
  have heq := criticalSupport_unique hH hgood t ht he hev
  apply hx
  rw [heq]
  simp [sourceSupport]

omit h in
/-- Every actual double pair meeting the source complement is transverse.
No critical global Diagram is assumed. -/
theorem tangent_ne_zero_off_support (hgood : GoodSeparated H a) {e : CriticalSupport}
    (he : IsCriticalSupport H a t e) {p q : Circle} (hp : p ∉ sourceSupport e)
    (hpq : p ≠ q) (hc : planeFamily H a t p = planeFamily H a t q) :
    detPlane (circleVelocity H a t p) (circleVelocity H a t q) ≠ 0 := by
  intro hd
  have hev : IsCriticalSupport H a t (.tangency {p, q}) := ⟨p, q, hpq, rfl, hc, hd⟩
  have heq := criticalSupport_unique hH hgood t ht he hev
  apply hp
  rw [heq]
  simp [sourceSupport]

omit h in
/-- Three distinct actual source points in a common projected fibre cannot
include a point outside the designated critical support. -/
theorem no_triple_off_support (hgood : GoodSeparated H a) {e : CriticalSupport}
    (he : IsCriticalSupport H a t e) {p q r : Circle} (hp : p ∉ sourceSupport e)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hcq : planeFamily H a t p = planeFamily H a t q)
    (hcr : planeFamily H a t p = planeFamily H a t r) : False := by
  have hev : IsCriticalSupport H a t (.triple {p, q, r}) := by
    constructor
    · simp [hpq, hpr, hqr]
    · refine ⟨planeFamily H a t p, ?_⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · rfl
      · exact hcq.symm
      · exact hcr.symm
  have heq := criticalSupport_unique hH hgood t ht he hev
  apply hp
  rw [heq]
  simp [sourceSupport]
end KnotHolonomy.Unknotting.DiagramEquivalence.CriticalFibreIsolation
