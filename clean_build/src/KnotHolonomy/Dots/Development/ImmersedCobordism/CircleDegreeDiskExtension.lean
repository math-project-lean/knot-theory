import KnotHolonomy.Dots.Development.ImmersedCobordism.OrientedRealClutchingDegree

/-! # Actual circle winding and extension across the actual closed disk

The accepted winding is defined by lifting the actual positive circle loop
through the real exponential covering.  These propositions characterize
its vanishing by an actual continuous disk extension.  The construction uses
the genuine compact quotient maps from the unit interval to the circle and
from the radial cylinder to the closed complex disk.  No extension, null
homotopy, Euler value or integer-period conclusion is supplied as a field.

The last target keeps the full nonzero complex boundary values, including
their positive amplitude, so it can be applied to actual quotient-normal
sections in an actual global trivialization.  It does not identify their
relative degree with a self-intersection or linking number.
The complete propositions were elaborated before substantive proof development.
-/
noncomputable section
open Set Function Topology unitInterval
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ChernSimonsFunctional
open KnotHolonomy.Topology.CircleFundamentalGroup

#check (Surjective (fun t : I => positiveLoop t))

theorem circleDegreePositiveLoop_surjective : Surjective (fun t : I => positiveLoop t) := by
  have hc : Circle.exp '' Icc (0 : ℝ) (2 * Real.pi) = univ := by
    simpa only [zero_add, Circle.exp_surjective.range_eq] using
      Circle.periodic_exp.image_Icc Real.two_pi_pos (0 : ℝ)
  intro z
  obtain ⟨u, hu, huz⟩ := (show z ∈ Circle.exp '' Icc (0 : ℝ) (2 * Real.pi) by rw [hc]; trivial)
  refine ⟨⟨u / (2 * Real.pi), div_nonneg hu.1 Real.two_pi_pos.le,
    (div_le_iff₀ Real.two_pi_pos).mpr (by simpa only [one_mul] using hu.2)⟩, ?_⟩
  change Circle.exp (2 * Real.pi * (u / (2 * Real.pi))) = z
  have hm : 2 * Real.pi * (u / (2 * Real.pi)) = u := by field_simp
  rw [hm, huz]

#check (∀ t s : I,
  positiveLoop t = positiveLoop s ↔ t = s ∨ (t = 0 ∧ s = 1) ∨ (t = 1 ∧ s = 0))

theorem circleDegreePositiveLoop_relation (t s : I) :
    positiveLoop t = positiveLoop s ↔ t = s ∨ (t = 0 ∧ s = 1) ∨ (t = 1 ∧ s = 0) := by
  have hi : ∀ (a b : I), a ≠ 1 → b ≠ 1 → positiveLoop a = positiveLoop b → a = b := by
    intro a b ha hb hab
    have ha' : (a : ℝ) < 1 := by
      by_contra hn
      exact ha (Subtype.ext (le_antisymm a.property.2 (not_lt.mp hn)))
    have hb' : (b : ℝ) < 1 := by
      by_contra hn
      exact hb (Subtype.ext (le_antisymm b.property.2 (not_lt.mp hn)))
    have hma : 2 * Real.pi * (a : ℝ) ∈ Ico (0 : ℝ) (2 * Real.pi) :=
      ⟨mul_nonneg Real.two_pi_pos.le a.property.1,
        by simpa only [mul_one] using mul_lt_mul_of_pos_left ha' Real.two_pi_pos⟩
    have hmb : 2 * Real.pi * (b : ℝ) ∈ Ico (0 : ℝ) (2 * Real.pi) :=
      ⟨mul_nonneg Real.two_pi_pos.le b.property.1,
        by simpa only [mul_one] using mul_lt_mul_of_pos_left hb' Real.two_pi_pos⟩
    have he := Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp)
      hma hmb hab
    exact Subtype.ext (mul_left_cancel₀ Real.two_pi_pos.ne' he)
  constructor
  · intro h
    by_cases ht : t = 1
    · subst t
      by_cases hs : s = 1
      · exact Or.inl hs.symm
      · have hs0 : s = 0 := hi s 0 hs (by norm_num) (by simpa using h.symm)
        exact Or.inr (Or.inr ⟨rfl, hs0⟩)
    · by_cases hs : s = 1
      · subst s
        have ht0 : t = 0 := hi t 0 ht (by norm_num) (by simpa using h)
        exact Or.inr (Or.inl ⟨ht0, rfl⟩)
      · exact Or.inl (hi t s ht hs h)
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

#check (IsQuotientMap (fun t : I => positiveLoop t))

theorem circleDegreePositiveLoop_isQuotientMap : IsQuotientMap (fun t : I => positiveLoop t) :=
  IsQuotientMap.of_surjective_continuous circleDegreePositiveLoop_surjective positiveLoop.continuous

#check (∀ (f : C(Circle, Circle)), circleTraceWinding f = 0 →
  ∃ a : C(Circle, ℝ), ∀ z : Circle, Circle.exp (a z) * f 1 = f z)

theorem circleDegree_zero_angle (f : C(Circle, Circle)) (hf : circleTraceWinding f = 0) :
    ∃ a : C(Circle, ℝ), ∀ z : Circle, Circle.exp (a z) * f 1 = f z := by
  have h1 : circleTraceAngle f 1 = 0 := by
    rw [circleTraceWinding_period, hf, Int.cast_zero, zero_mul]
  have hfac : Function.FactorsThrough (circleTraceAngle f) positiveLoop.toContinuousMap := by
    intro t s h
    rcases (circleDegreePositiveLoop_relation t s).mp h with hts | ⟨ht, hs⟩ | ⟨ht, hs⟩
    · rw [hts]
    · rw [ht, hs, circleTraceAngle_zero, h1]
    · rw [ht, hs, circleTraceAngle_zero, h1]
  let hq : IsQuotientMap positiveLoop.toContinuousMap := circleDegreePositiveLoop_isQuotientMap
  let a : C(Circle, ℝ) := hq.lift (circleTraceAngle f) hfac
  refine ⟨a, ?_⟩
  intro z
  obtain ⟨t, rfl⟩ := circleDegreePositiveLoop_surjective z
  have ha : a (positiveLoop t) = circleTraceAngle f t :=
    congrArg (fun A : C(I, ℝ) => A t) (hq.lift_comp (circleTraceAngle f) hfac)
  rw [ha, circleTraceAngle_exp]
  simp [circleTraceLoop, mul_assoc]

#check C(I × Circle, ClutchingClosedDisk)

def circleDegreeRadialProjection : C(I × Circle, ClutchingClosedDisk) where
  toFun x := ⟨(x.1 : ℝ) • (x.2 : ℂ), by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg x.1.property.1, Circle.norm_coe, mul_one]
    exact x.1.property.2⟩
  continuous_toFun := by fun_prop

#check (∀ x : I × Circle, ‖(circleDegreeRadialProjection x : ℂ)‖ = (x.1 : ℝ))

theorem circleDegreeRadialProjection_norm (x : I × Circle) :
    ‖(circleDegreeRadialProjection x : ℂ)‖ = (x.1 : ℝ) := by
  change ‖(x.1 : ℝ) • (x.2 : ℂ)‖ = (x.1 : ℝ)
  rw [norm_smul, Real.norm_of_nonneg x.1.property.1, Circle.norm_coe, mul_one]

#check (Surjective (circleDegreeRadialProjection : I × Circle → ClutchingClosedDisk))

theorem circleDegreeRadialProjection_surjective :
    Surjective (circleDegreeRadialProjection : I × Circle → ClutchingClosedDisk) := by
  intro p
  by_cases hp : (p : ℂ) = 0
  · refine ⟨(0, 1), ?_⟩
    apply Subtype.ext
    change (0 : ℝ) • ((1 : Circle) : ℂ) = (p : ℂ)
    rw [zero_smul, hp]
  · refine ⟨(⟨‖(p : ℂ)‖, norm_nonneg _, mem_closedBall_zero_iff.mp p.property⟩,
      normalNonzeroComplexPhase (p : ℂ) hp), ?_⟩
    apply Subtype.ext
    change ‖(p : ℂ)‖ • (‖(p : ℂ)‖⁻¹ • (p : ℂ)) = (p : ℂ)
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp), one_smul]

#check (IsQuotientMap (circleDegreeRadialProjection : I × Circle → ClutchingClosedDisk))

theorem circleDegreeRadialProjection_isQuotientMap :
    IsQuotientMap (circleDegreeRadialProjection : I × Circle → ClutchingClosedDisk) :=
  IsQuotientMap.of_surjective_continuous circleDegreeRadialProjection_surjective
    circleDegreeRadialProjection.continuous

#check (∀ x y : I × Circle,
  circleDegreeRadialProjection x = circleDegreeRadialProjection y ↔
    x.1 = y.1 ∧ (x.1 = 0 ∨ x.2 = y.2))

theorem circleDegreeRadialProjection_relation (x y : I × Circle) :
    circleDegreeRadialProjection x = circleDegreeRadialProjection y ↔
      x.1 = y.1 ∧ (x.1 = 0 ∨ x.2 = y.2) := by
  constructor
  · intro h
    have ht := congrArg (fun p : ClutchingClosedDisk => ‖(p : ℂ)‖) h
    rw [circleDegreeRadialProjection_norm, circleDegreeRadialProjection_norm] at ht
    have ht' : x.1 = y.1 := Subtype.ext ht
    refine ⟨ht', ?_⟩
    by_cases hz : x.1 = 0
    · exact Or.inl hz
    · right
      have hz' : (x.1 : ℝ) ≠ 0 := fun he => hz (Subtype.ext he)
      have hc : (x.1 : ℝ) • (x.2 : ℂ) = (y.1 : ℝ) • (y.2 : ℂ) := congrArg Subtype.val h
      rw [← ht'] at hc
      exact Subtype.ext ((smul_right_injective ℂ hz') hc)
  · rintro ⟨ht, hz | hz⟩
    · apply Subtype.ext
      change (x.1 : ℝ) • (x.2 : ℂ) = (y.1 : ℝ) • (y.2 : ℂ)
      rw [← ht, hz]
      simp
    · exact congrArg circleDegreeRadialProjection (Prod.ext ht hz)

#check (∀ z : Circle, circleDegreeRadialProjection (1, z) = clutchingDiskBoundary z)

theorem circleDegreeRadialProjection_boundary (z : Circle) :
    circleDegreeRadialProjection (1, z) = clutchingDiskBoundary z := by
  apply Subtype.ext
  change (1 : ℝ) • (z : ℂ) = (z : ℂ)
  exact one_smul ℝ (z : ℂ)

#check (∀ (f : C(Circle, Circle)), circleTraceWinding f = 0 ↔
  ∃ F : C(ClutchingClosedDisk, Circle), F.comp clutchingDiskBoundary = f)

theorem circleDegree_zero_iff_disk_extension (f : C(Circle, Circle)) :
    circleTraceWinding f = 0 ↔
      ∃ F : C(ClutchingClosedDisk, Circle), F.comp clutchingDiskBoundary = f := by
  constructor
  · intro hf
    obtain ⟨a, ha⟩ := circleDegree_zero_angle f hf
    let H : C(I × Circle, Circle) :=
      ⟨fun x => Circle.exp ((x.1 : ℝ) * a x.2) * f 1, by fun_prop⟩
    have hfac : Function.FactorsThrough H circleDegreeRadialProjection := by
      intro x y h
      obtain ⟨ht, hz | hz⟩ := (circleDegreeRadialProjection_relation x y).mp h
      · change Circle.exp ((x.1 : ℝ) * a x.2) * f 1 =
          Circle.exp ((y.1 : ℝ) * a y.2) * f 1
        rw [← ht, hz]
        simp
      · rw [show x = y from Prod.ext ht hz]
    let F : C(ClutchingClosedDisk, Circle) := circleDegreeRadialProjection_isQuotientMap.lift H hfac
    refine ⟨F, ?_⟩
    apply ContinuousMap.ext
    intro z
    have hF : F (circleDegreeRadialProjection (1, z)) = H (1, z) :=
      congrArg (fun G : C(I × Circle, Circle) => G (1, z))
        (circleDegreeRadialProjection_isQuotientMap.lift_comp H hfac)
    rw [circleDegreeRadialProjection_boundary] at hF
    change F (clutchingDiskBoundary z) = f z
    rw [hF]
    change Circle.exp ((1 : ℝ) * a z) * f 1 = f z
    simpa only [one_mul] using ha z
  · rintro ⟨F, hF⟩
    rw [← hF]
    exact clutchingDiskTrace_degree_zero F

#check (∀ (v : C(Circle, ℂ)) (hv : ∀ z, v z ≠ 0),
  circleTraceWinding (normalNonzeroPhaseMap v hv) = 0 ↔
    ∃ V : C(ClutchingClosedDisk, ℂ), (∀ p, V p ≠ 0) ∧ V.comp clutchingDiskBoundary = v)

theorem normalNonzeroDegree_zero_iff_disk_extension (v : C(Circle, ℂ)) (hv : ∀ z, v z ≠ 0) :
    circleTraceWinding (normalNonzeroPhaseMap v hv) = 0 ↔
      ∃ V : C(ClutchingClosedDisk, ℂ), (∀ p, V p ≠ 0) ∧ V.comp clutchingDiskBoundary = v := by
  constructor
  · intro hzero
    let f := normalNonzeroPhaseMap v hv
    obtain ⟨a, ha⟩ := circleDegree_zero_angle f hzero
    let H : C(I × Circle, ℂ) :=
      ⟨fun x => (1 - (x.1 : ℝ) + (x.1 : ℝ) * ‖v x.2‖) •
        ((Circle.exp ((x.1 : ℝ) * a x.2) * f 1 : Circle) : ℂ), by fun_prop⟩
    have hH : ∀ x, H x ≠ 0 := by
      intro x
      have hpos : 0 < 1 - (x.1 : ℝ) + (x.1 : ℝ) * ‖v x.2‖ := by
        by_cases ht : (x.1 : ℝ) = 0
        · simpa only [ht, sub_zero, zero_mul, add_zero] using (zero_lt_one : (0 : ℝ) < 1)
        · have htpos : 0 < (x.1 : ℝ) := by
            by_contra hn
            exact ht (le_antisymm (not_lt.mp hn) x.1.property.1)
          exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr x.1.property.2)
            (mul_pos htpos (norm_pos_iff.mpr (hv x.2)))
      exact smul_ne_zero hpos.ne' (Circle.coe_ne_zero _)
    have hfac : Function.FactorsThrough H circleDegreeRadialProjection := by
      intro x y h
      obtain ⟨ht, hz | hz⟩ := (circleDegreeRadialProjection_relation x y).mp h
      · change (1 - (x.1 : ℝ) + (x.1 : ℝ) * ‖v x.2‖) •
          ((Circle.exp ((x.1 : ℝ) * a x.2) * f 1 : Circle) : ℂ) =
          (1 - (y.1 : ℝ) + (y.1 : ℝ) * ‖v y.2‖) •
          ((Circle.exp ((y.1 : ℝ) * a y.2) * f 1 : Circle) : ℂ)
        rw [← ht, hz]
        simp
      · rw [show x = y from Prod.ext ht hz]
    let V : C(ClutchingClosedDisk, ℂ) := circleDegreeRadialProjection_isQuotientMap.lift H hfac
    refine ⟨V, ?_, ?_⟩
    · intro p
      obtain ⟨x, rfl⟩ := circleDegreeRadialProjection_surjective p
      have hx : V (circleDegreeRadialProjection x) = H x :=
        congrArg (fun G : C(I × Circle, ℂ) => G x)
          (circleDegreeRadialProjection_isQuotientMap.lift_comp H hfac)
      rw [hx]
      exact hH x
    · apply ContinuousMap.ext
      intro z
      have hz : V (circleDegreeRadialProjection (1, z)) = H (1, z) :=
        congrArg (fun G : C(I × Circle, ℂ) => G (1, z))
          (circleDegreeRadialProjection_isQuotientMap.lift_comp H hfac)
      rw [circleDegreeRadialProjection_boundary] at hz
      change V (clutchingDiskBoundary z) = v z
      rw [hz]
      change (1 - (1 : ℝ) + (1 : ℝ) * ‖v z‖) •
        ((Circle.exp ((1 : ℝ) * a z) * f 1 : Circle) : ℂ) = v z
      simp only [sub_self, one_mul, zero_add]
      rw [ha z]
      change ‖v z‖ • (‖v z‖⁻¹ • v z) = v z
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hv z)), one_smul]
  · rintro ⟨V, hV, hboundary⟩
    let F := normalNonzeroPhaseMap V hV
    have hF : F.comp clutchingDiskBoundary = normalNonzeroPhaseMap v hv := by
      apply ContinuousMap.ext
      intro z
      apply Subtype.ext
      have hz : V (clutchingDiskBoundary z) = v z :=
        congrArg (fun G : C(Circle, ℂ) => G z) hboundary
      change ‖V (clutchingDiskBoundary z)‖⁻¹ • V (clutchingDiskBoundary z) = ‖v z‖⁻¹ • v z
      rw [hz]
    rw [← hF]
    exact clutchingDiskTrace_degree_zero F

end KnotHolonomy.Dots.Development.ImmersedCobordism
