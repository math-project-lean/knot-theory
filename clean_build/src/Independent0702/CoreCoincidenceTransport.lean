import KnotHolonomy.Geometry.NeighborhoodImmersedDisk

/-! Exact preservation of the original image and sign definitions when every
old and new coincidence lies in an unchanged strict core. Native verification
is recorded separately. This is an intermediate transport lemma, not a new
assumption in AllProperDomain.Goal. -/
noncomputable section
open Set Function
open scoped ContDiff
set_option autoImplicit false
namespace Independent0702.CoreCoincidenceTransport
open KnotHolonomy.Dots.SharedGeometry

variable {f g : E2 → E4} {r a : ℝ}

/-- Outer-versus-whole separation places both sources of every distinct new
coincidence strictly inside r. -/
theorem coincidence_core_of_outer_separated
    (hsep : ∀ p ∈ closedD2, r ≤ ‖p‖ → ∀ q ∈ closedD2,
      g p = g q → p = q)
    {p q : E2} (hp : p ∈ interiorD2) (hq : q ∈ interiorD2)
    (hne : p ≠ q) (heq : g p = g q) : ‖p‖ < r ∧ ‖q‖ < r := by
  constructor
  · by_contra h
    exact hne (hsep p (interiorD2_subset_closedD2 hp) (le_of_not_gt h)
      q (interiorD2_subset_closedD2 hq) heq)
  · by_contra h
    exact hne.symm (hsep q (interiorD2_subset_closedD2 hq) (le_of_not_gt h)
      p (interiorD2_subset_closedD2 hp) heq.symm)

variable
  (hfCore : ∀ p ∈ interiorD2, ∀ q ∈ interiorD2,
    p ≠ q → f p = f q → ‖p‖ < r ∧ ‖q‖ < r)
  (hgCore : ∀ p ∈ interiorD2, ∀ q ∈ interiorD2,
    p ≠ q → g p = g q → ‖p‖ < r ∧ ‖q‖ < r)
  (hra : r < a)
  (hVal : ∀ p : E2, ‖p‖ < a → g p = f p)
  (hJet : ∀ p : E2, ‖p‖ < a → fderiv ℝ g p = fderiv ℝ f p)

include hfCore hgCore hra hVal in
theorem doubleImages_eq : doubleImages g = doubleImages f := by
  ext x
  constructor
  · rintro ⟨p, hp, q, hq, hpq, hpx, hqx⟩
    have hc := hgCore p hp q hq hpq (hpx.trans hqx.symm)
    exact ⟨p, hp, q, hq, hpq,
      (hVal p (hc.1.trans hra)).symm.trans hpx,
      (hVal q (hc.2.trans hra)).symm.trans hqx⟩
  · rintro ⟨p, hp, q, hq, hpq, hpx, hqx⟩
    have hc := hfCore p hp q hq hpq (hpx.trans hqx.symm)
    exact ⟨p, hp, q, hq, hpq,
      (hVal p (hc.1.trans hra)).trans hpx,
      (hVal q (hc.2.trans hra)).trans hqx⟩

include hJet in
theorem determinant_eq_of_core {p q : E2} (hp : ‖p‖ < a) (hq : ‖q‖ < a) :
    doublePointDeterminant g p q = doublePointDeterminant f p q := by
  unfold doublePointDeterminant doublePointMatrix
  rw [hJet p hp, hJet q hq]

include hfCore hgCore hra hVal hJet in
theorem positiveDoubleImages_eq : positiveDoubleImages g = positiveDoubleImages f := by
  ext x
  constructor
  · rintro ⟨p, hp, q, hq, hpq, hpx, hqx, hsign⟩
    have hc := hgCore p hp q hq hpq (hpx.trans hqx.symm)
    have hd := determinant_eq_of_core hJet (hc.1.trans hra) (hc.2.trans hra)
    exact ⟨p, hp, q, hq, hpq,
      (hVal p (hc.1.trans hra)).symm.trans hpx,
      (hVal q (hc.2.trans hra)).symm.trans hqx, hd ▸ hsign⟩
  · rintro ⟨p, hp, q, hq, hpq, hpx, hqx, hsign⟩
    have hc := hfCore p hp q hq hpq (hpx.trans hqx.symm)
    have hd := determinant_eq_of_core hJet (hc.1.trans hra) (hc.2.trans hra)
    exact ⟨p, hp, q, hq, hpq,
      (hVal p (hc.1.trans hra)).trans hpx,
      (hVal q (hc.2.trans hra)).trans hqx, hd.symm ▸ hsign⟩

include hgCore hra hVal in
theorem noTriple
    (hfNoTriple : ∀ p ∈ interiorD2, ∀ q ∈ interiorD2, ∀ s ∈ interiorD2,
      f p = f q → f p = f s → p = q ∨ p = s ∨ q = s) :
    ∀ p ∈ interiorD2, ∀ q ∈ interiorD2, ∀ s ∈ interiorD2,
      g p = g q → g p = g s → p = q ∨ p = s ∨ q = s := by
  intro p hp q hq s hs hpq hps
  by_cases h₁ : p = q
  · exact Or.inl h₁
  by_cases h₂ : p = s
  · exact Or.inr (Or.inl h₂)
  have hc₁ := hgCore p hp q hq h₁ hpq
  have hc₂ := hgCore p hp s hs h₂ hps
  apply hfNoTriple p hp q hq s hs
  · exact (hVal p (hc₁.1.trans hra)).symm.trans
      (hpq.trans (hVal q (hc₁.2.trans hra)))
  · exact (hVal p (hc₂.1.trans hra)).symm.trans
      (hps.trans (hVal s (hc₂.2.trans hra)))

include hgCore hra hVal hJet in
theorem transverse
    (hfTransverse : ∀ p ∈ interiorD2, ∀ q ∈ interiorD2,
      p ≠ q → f p = f q →
        (fderiv ℝ f p).range ⊔ (fderiv ℝ f q).range = ⊤) :
    ∀ p ∈ interiorD2, ∀ q ∈ interiorD2,
      p ≠ q → g p = g q →
        (fderiv ℝ g p).range ⊔ (fderiv ℝ g q).range = ⊤ := by
  intro p hp q hq hpq heq
  have hc := hgCore p hp q hq hpq heq
  rw [hJet p (hc.1.trans hra), hJet q (hc.2.trans hra)]
  exact hfTransverse p hp q hq hpq
    ((hVal p (hc.1.trans hra)).symm.trans (heq.trans (hVal q (hc.2.trans hra))))

end Independent0702.CoreCoincidenceTransport