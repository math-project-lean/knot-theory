import KnotHolonomy.Dots.Development.ImmersedCobordism.DoubleSheetImage

/-! # Literal positive and negative image signs in the actual two-sheet chart -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

/-- The frozen positive-image predicate agrees with the determinant of any actual
ordered pair of its two preimages. No mirror or knot-identification claim is used. -/
theorem positive_double_center_iff (d : ImmersedDisk K) {p q : E2}
    (hp : p ∈ interiorD2) (hq : q ∈ interiorD2) (hne : p ≠ q) (hpq : d.map p = d.map q) :
    d.map p ∈ positiveDoubleImages d.map ↔ 0 < doublePointDeterminant d.map p q := by
  constructor
  · rintro ⟨a, ha, b, hb, hab, hap, hbp, hpos⟩
    have heq := d.determinant_eq_of_double_preimages p q a b hp hq ha hb hne hab hpq hap.symm hbp.symm
    rwa [heq]
  · intro hpos
    exact ⟨p, hp, q, hq, hne, rfl, hpq.symm, hpos⟩

theorem negative_double_center_iff (d : ImmersedDisk K) {p q : E2}
    (hp : p ∈ interiorD2) (hq : q ∈ interiorD2) (hne : p ≠ q) (hpq : d.map p = d.map q) :
    d.map p ∈ negativeDoubleImages d.map ↔ doublePointDeterminant d.map p q < 0 := by
  constructor
  · rintro ⟨a, ha, b, hb, hab, hap, hbp, hneg⟩
    have heq := d.determinant_eq_of_double_preimages p q a b hp hq ha hb hne hab hpq hap.symm hbp.symm
    rwa [heq]
  · intro hneg
    exact ⟨p, hp, q, hq, hne, rfl, hpq.symm, hneg⟩

/-- A positive product records the same actual real sign, in both sign directions. -/
theorem same_sign_of_positive_product {a b : ℝ} (h : 0 < a * b) :
    (0 < a ↔ 0 < b) ∧ (a < 0 ↔ b < 0) := by
  rcases mul_pos_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ⟨iff_of_true ha hb, iff_of_false (not_lt_of_ge ha.le) (not_lt_of_ge hb.le)⟩
  · exact ⟨iff_of_false (not_lt_of_ge ha.le) (not_lt_of_ge hb.le), iff_of_true ha hb⟩

/-- The actual chart Jacobian at its center equals the frozen determinant exactly. -/
theorem double_sheet_chart_jacobian_center (d : ImmersedDisk K) (p q : E2)
    (e : OpenPartialHomeomorph E4 E4)
    (he : ∀ v, e v = doubleSheetExtension d p q v) :
    LinearMap.det (fderiv ℝ e 0).toLinearMap = doublePointDeterminant d.map p q := by
  rw [show (e : E4 → E4) = doubleSheetExtension d p q from funext he,
    doubleSheetExtension_jacobian_zero]

/-- Positive and negative chart orientations agree with the literal signed
image predicates throughout the actual chart source. -/
theorem double_sheet_chart_signed_orientation (d : ImmersedDisk K) {p q : E2}
    (hp : p ∈ interiorD2) (hq : q ∈ interiorD2) (hne : p ≠ q) (hpq : d.map p = d.map q)
    (e : OpenPartialHomeomorph E4 E4)
    (hsgn : ∀ v ∈ e.source,
      0 < doublePointDeterminant d.map p q * LinearMap.det (fderiv ℝ e v).toLinearMap) :
    ∀ v ∈ e.source,
      (d.map p ∈ positiveDoubleImages d.map ↔ 0 < LinearMap.det (fderiv ℝ e v).toLinearMap) ∧
      (d.map p ∈ negativeDoubleImages d.map ↔ LinearMap.det (fderiv ℝ e v).toLinearMap < 0) := by
  intro v hv
  rw [positive_double_center_iff d hp hq hne hpq, negative_double_center_iff d hp hq hne hpq]
  exact same_sign_of_positive_product (hsgn v hv)

/-- Restricting the unchanged positive image set to the isolated target retains
exactly one point when this actual image is positive, and no point otherwise. -/
theorem positive_double_images_inter_target (d : ImmersedDisk K) {p q : E2}
    (hp : p ∈ interiorD2) (hq : q ∈ interiorD2) (hne : p ≠ q) (hpq : d.map p = d.map q)
    (U : Set E4) (hU : doubleImages d.map ∩ U = {d.map p}) :
    positiveDoubleImages d.map ∩ U = if 0 < doublePointDeterminant d.map p q then {d.map p} else ∅ := by
  classical
  ext y
  by_cases hpos : 0 < doublePointDeterminant d.map p q
  · rw [ite_eq_left hpos]
    constructor
    · intro hy
      have hh : y ∈ doubleImages d.map ∩ U := ⟨positiveDoubleImages_subset d.map hy.1, hy.2⟩
      rwa [hU] at hh
    · intro hy
      have hy' : y = d.map p := hy
      subst y
      have ht : d.map p ∈ doubleImages d.map ∩ U := by rw [hU]; rfl
      exact ⟨(positive_double_center_iff d hp hq hne hpq).mpr hpos, ht.2⟩
  · rw [ite_eq_right hpos]
    constructor
    · intro hy
      have hh : y ∈ doubleImages d.map ∩ U := ⟨positiveDoubleImages_subset d.map hy.1, hy.2⟩
      rw [hU] at hh
      have hy' : y = d.map p := hh
      subst y
      exact (hpos ((positive_double_center_iff d hp hq hne hpq).mp hy.1)).elim
    · exact fun h => h.elim

theorem negative_double_images_inter_target (d : ImmersedDisk K) {p q : E2}
    (hp : p ∈ interiorD2) (hq : q ∈ interiorD2) (hne : p ≠ q) (hpq : d.map p = d.map q)
    (U : Set E4) (hU : doubleImages d.map ∩ U = {d.map p}) :
    negativeDoubleImages d.map ∩ U = if doublePointDeterminant d.map p q < 0 then {d.map p} else ∅ := by
  classical
  ext y
  by_cases hneg : doublePointDeterminant d.map p q < 0
  · rw [ite_eq_left hneg]
    constructor
    · intro hy
      have hh : y ∈ doubleImages d.map ∩ U := ⟨negativeDoubleImages_subset d.map hy.1, hy.2⟩
      rwa [hU] at hh
    · intro hy
      have hy' : y = d.map p := hy
      subst y
      have ht : d.map p ∈ doubleImages d.map ∩ U := by rw [hU]; rfl
      exact ⟨(negative_double_center_iff d hp hq hne hpq).mpr hneg, ht.2⟩
  · rw [ite_eq_right hneg]
    constructor
    · intro hy
      have hh : y ∈ doubleImages d.map ∩ U := ⟨negativeDoubleImages_subset d.map hy.1, hy.2⟩
      rw [hU] at hh
      have hy' : y = d.map p := hh
      subst y
      exact (hneg ((negative_double_center_iff d hp hq hne hpq).mp hy.1)).elim
    · exact fun h => h.elim

end KnotHolonomy.Dots.Development.ImmersedCobordism
