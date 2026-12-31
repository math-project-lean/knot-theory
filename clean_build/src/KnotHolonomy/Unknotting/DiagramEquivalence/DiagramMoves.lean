import KnotHolonomy.Unknotting.DiagramEquivalence.Diagram
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Logic.Relation

/-!
# Independent planar generators for diagram equivalence

The generators below inspect planar curves, actual source charts, and crossing
choices only. In particular they do not import spatial realization or geometric
knot equivalence. The three local generators use fixed smooth polynomial arc
models with a common collar. Their geometric soundness is proved in
ReidemeisterSoundness. The theorem that arbitrary classical Reidemeister moves
reduce to these models remains open; neither result is a field of a generator.
-/

noncomputable section
open Set
open scoped Manifold ContDiff

namespace KnotHolonomy.Unknotting.DiagramEquivalence

attribute [local instance] Classical.propDecidable finrank_real_complex_fact'

/-- Transport an actual ordered double pair through a source diffeomorphism. -/
def sourceDouble (D E : Diagram) (e : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle)
    (h : ∀ x, E.curve x = D.curve (e x)) (c : OrderedDouble E.curve) :
    OrderedDouble D.curve :=
  ⟨(e c.val.1, e c.val.2), fun he => c.property.1 (e.injective he),
    (h c.val.1).symm.trans (c.property.2.trans (h c.val.2))⟩

/-- Unoriented source reparametrization. Source reversal is allowed. -/
structure SourceReparametrization (D E : Diagram) where
  change : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle
  curve_eq : ∀ x, E.curve x = D.curve (change x)
  over_eq : ∀ c : OrderedDouble E.curve,
    E.over c = D.over (sourceDouble D E change curve_eq c)

/-- The identity source change is an actual generator witness. -/
def SourceReparametrization.refl (D : Diagram) : SourceReparametrization D D where
  change := Diffeomorph.refl (𝓡 1) Circle ∞
  curve_eq _ := rfl
  over_eq _ := rfl
/-- Pull a double pair back through an injective planar change of coordinates. -/
def planarDouble (D E : Diagram)
    (e : Plane ≃ₘ⟮𝓘(ℝ, Plane), 𝓘(ℝ, Plane)⟯ Plane)
    (h : ∀ x, E.curve x = e (D.curve x)) (c : OrderedDouble E.curve) :
    OrderedDouble D.curve :=
  ⟨c.val, c.property.1,
    e.injective ((h c.val.1).symm.trans (c.property.2.trans (h c.val.2)))⟩

/-- Identity-based, uniformly compactly supported planar motion.
An ambient reflection is not a constructor: the motion starts at the identity. -/
structure PlanarMotion (D E : Diagram) where
  motion : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane
  support : Set Plane
  support_compact : IsCompact support
  fixed_off_support : ∀ t x, x ∉ support → motion (t, x) = x
  curve_eq : ∀ x, E.curve x = motion.final (D.curve x)
  over_eq : ∀ c : OrderedDouble E.curve,
    E.over c = D.over (planarDouble D E motion.final curve_eq c)

/-- The constant planar motion has empty compact support. -/
def PlanarMotion.refl (D : Diagram) : PlanarMotion D D where
  motion := TauCeti.Diffeotopy.refl 𝓘(ℝ, Plane) ∞ Plane
  support := ∅
  support_compact := isCompact_empty
  fixed_off_support _ _ _ := rfl
  curve_eq _ := rfl
  over_eq _ := rfl
namespace Reidemeister

/-- A fixed smooth even cutoff, equal to one for `|s| ≤ 1` and zero
for `3/2 ≤ |s|`. No choice of spatial realization is involved. -/
def cutoff : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 3 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

theorem cutoff_smooth : ContDiff ℝ ∞ (fun s : ℝ => cutoff s) := cutoff.contDiff

@[simp] theorem cutoff_neg (s : ℝ) : cutoff (-s) = cutoff s := cutoff.neg s

theorem cutoff_nonneg (s : ℝ) : 0 ≤ cutoff s := cutoff.nonneg

theorem cutoff_le_one (s : ℝ) : cutoff s ≤ 1 := cutoff.le_one

theorem cutoff_one {s : ℝ} (h : |s| ≤ 1) : cutoff s = 1 := by
  apply cutoff.one_of_mem_closedBall
  simpa [Metric.mem_closedBall, Real.dist_eq, cutoff] using h

theorem cutoff_zero {s : ℝ} (h : 3 / 2 ≤ |s|) : cutoff s = 0 := by
  apply cutoff.zero_of_le_dist
  simpa [Real.dist_eq, cutoff] using h

/-- RI: the one-arc cusp unfolding, fixed outside the cutoff support. -/
def riTemplate (u : ℝ) (_ : Fin 1) (s : ℝ) : Plane :=
  ![s ^ 2, s ^ 3 - u * cutoff s * s]

/-- RII: a fixed horizontal strand and a parabola crossing it twice on
one side of the tangency, with the same collars on both sides. -/
def riiTemplate (u : ℝ) (i : Fin 2) (s : ℝ) : Plane :=
  if i = 0 then ![s, 0] else ![s, s ^ 2 - u * cutoff s]

/-- RIII: horizontal, vertical, and translated diagonal strands.
Only the third strand moves, and its two ends stay fixed. -/
def riiiTemplate (u : ℝ) (i : Fin 3) (s : ℝ) : Plane :=
  if i = 0 then ![s, 0]
  else if i = 1 then ![0, s]
  else ![s, s + u * cutoff s]

/-- The RI model is jointly smooth in movie time and source position. -/
theorem riTemplate_smooth (i : Fin 1) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => riTemplate p.1 i p.2) := by
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · exact contDiff_snd.pow 2
  · exact (contDiff_snd.pow 3).sub
      ((contDiff_fst.mul (cutoff_smooth.comp contDiff_snd)).mul contDiff_snd)

/-- The RII model is jointly smooth, including the critical tangency time. -/
theorem riiTemplate_smooth (i : Fin 2) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => riiTemplate p.1 i p.2) := by
  by_cases hi : i = 0
  · simp only [riiTemplate, hi, ite_true]
    apply contDiff_pi.mpr
    intro j
    fin_cases j
    · exact contDiff_snd
    · exact contDiff_const
  · simp only [riiTemplate, hi, ite_false]
    apply contDiff_pi.mpr
    intro j
    fin_cases j
    · exact contDiff_snd
    · exact (contDiff_snd.pow 2).sub (contDiff_fst.mul (cutoff_smooth.comp contDiff_snd))

/-- The RIII model is jointly smooth, including the critical triple time. -/
theorem riiiTemplate_smooth (i : Fin 3) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => riiiTemplate p.1 i p.2) := by
  by_cases hi : i = 0
  · simp only [riiiTemplate, hi, ite_true]
    apply contDiff_pi.mpr
    intro j
    fin_cases j
    · exact contDiff_snd
    · exact contDiff_const
  · by_cases hj : i = 1
    · simp only [riiiTemplate, hj, ite_true]
      apply contDiff_pi.mpr
      intro j
      fin_cases j
      · exact contDiff_const
      · exact contDiff_snd
    · simp only [riiiTemplate, hi, hj, ite_false]
      apply contDiff_pi.mpr
      intro j
      fin_cases j
      · exact contDiff_snd
      · exact contDiff_snd.add (contDiff_fst.mul (cutoff_smooth.comp contDiff_snd))
/-- The two endpoint values straddle exactly the central local event. -/
def beforeTime : ℝ := -(1 / 4)
def afterTime : ℝ := 1 / 4

theorem ri_collar (u v : ℝ) (i : Fin 1) {s : ℝ} (h : 3 / 2 ≤ |s|) :
    riTemplate u i s = riTemplate v i s := by
  simp [riTemplate, cutoff_zero h]

theorem rii_collar (u v : ℝ) (i : Fin 2) {s : ℝ} (h : 3 / 2 ≤ |s|) :
    riiTemplate u i s = riiTemplate v i s := by
  simp [riiTemplate, cutoff_zero h]

theorem riii_collar (u v : ℝ) (i : Fin 3) {s : ℝ} (h : 3 / 2 ≤ |s|) :
    riiiTemplate u i s = riiiTemplate v i s := by
  simp [riiiTemplate, cutoff_zero h]

/-- The lower endpoint has no root in the scalar tangency equation. -/
theorem quadratic_before_pos (s : ℝ) : 0 < s ^ 2 - beforeTime * cutoff s := by
  by_cases hs : s = 0
  · subst s
    norm_num [beforeTime, cutoff_one (by norm_num : |(0 : ℝ)| ≤ 1)]
  · have hsq : 0 < s ^ 2 := sq_pos_of_ne_zero hs
    have hb := cutoff_nonneg s
    dsimp [beforeTime]
    nlinarith

/-- The upper endpoint has exactly the two roots `±1/2`; no roots can
hide in the cutoff collar. -/
theorem quadratic_after_zero_iff (s : ℝ) :
    s ^ 2 - afterTime * cutoff s = 0 ↔ s = 1 / 2 ∨ s = -(1 / 2) := by
  constructor
  · intro h
    have hb := cutoff_le_one s
    have hsmall : |s| ≤ 1 := by
      apply abs_le.mpr
      dsimp [afterTime] at h
      constructor <;> nlinarith
    rw [cutoff_one hsmall] at h
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    dsimp [afterTime] at h
    nlinarith
  · rintro (rfl | rfl) <;>
      norm_num [afterTime, cutoff_one (by norm_num : |(1 / 2 : ℝ)| ≤ 1), cutoff_neg]

/-- The RI source arc before the move has no self-crossing. -/
theorem ri_before_injective : Function.Injective (riTemplate beforeTime 0) := by
  intro s t h
  have hx : s ^ 2 = t ^ 2 := congrFun h 0
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with hst | hst
  · exact hst
  · have ht : t = -s := by linarith
    subst t
    have hy := congrFun h 1
    change s ^ 3 - beforeTime * cutoff s * s =
      (-s) ^ 3 - beforeTime * cutoff (-s) * (-s) at hy
    rw [cutoff_neg] at hy
    have hf : s * (s ^ 2 - beforeTime * cutoff s) = 0 := by nlinarith [hy]
    have hz : s = 0 := (mul_eq_zero.mp hf).resolve_right (ne_of_gt (quadratic_before_pos s))
    simp [hz]

/-- The RI source arc after the move has exactly one unordered double pair. -/
theorem ri_after_double_iff (s t : ℝ) (hne : s ≠ t) :
    riTemplate afterTime 0 s = riTemplate afterTime 0 t ↔
      (s = 1 / 2 ∧ t = -(1 / 2)) ∨ (s = -(1 / 2) ∧ t = 1 / 2) := by
  constructor
  · intro h
    have hx : s ^ 2 = t ^ 2 := congrFun h 0
    have hst := (sq_eq_sq_iff_eq_or_eq_neg.mp hx).resolve_left hne
    have ht : t = -s := by linarith
    have hs : s ≠ 0 := by intro hs; apply hne; rw [hs, ht, hs]; norm_num
    subst t
    have hy := congrFun h 1
    change s ^ 3 - afterTime * cutoff s * s =
      (-s) ^ 3 - afterTime * cutoff (-s) * (-s) at hy
    rw [cutoff_neg] at hy
    have hf : s * (s ^ 2 - afterTime * cutoff s) = 0 := by nlinarith [hy]
    rcases (quadratic_after_zero_iff s).mp ((mul_eq_zero.mp hf).resolve_left hs) with hp | hm
    · left; exact ⟨hp, by rw [hp]⟩
    · right; exact ⟨hm, by rw [hm]; ring⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      norm_num [riTemplate, afterTime,
        cutoff_one (by norm_num : |(1 / 2 : ℝ)| ≤ 1), cutoff_neg]

/-- The RII strands are disjoint before the move. -/
theorem rii_before_disjoint (s t : ℝ) :
    riiTemplate beforeTime 0 s ≠ riiTemplate beforeTime 1 t := by
  intro h
  have hy := congrFun h 1
  have hp := quadratic_before_pos t
  norm_num [riiTemplate] at hy
  linarith

/-- The RII strands meet at exactly the two indicated parameter pairs. -/
theorem rii_after_crossing_iff (s t : ℝ) :
    riiTemplate afterTime 0 s = riiTemplate afterTime 1 t ↔
      s = t ∧ (t = 1 / 2 ∨ t = -(1 / 2)) := by
  constructor
  · intro h
    have hx := congrFun h 0
    have hy := congrFun h 1
    norm_num [riiTemplate] at hx hy
    exact ⟨hx, (quadratic_after_zero_iff t).mp hy.symm⟩
  · rintro ⟨rfl, ht⟩
    have hy := (quadratic_after_zero_iff s).mpr ht
    simp [riiTemplate, hy]
/-- The shifted diagonal meets the horizontal axis only in the region where
the cutoff is one. This excludes accidental RIII collar crossings. -/
theorem linear_cutoff_zero_iff (u s : ℝ) (hu : |u| ≤ 1 / 4) :
    s + u * cutoff s = 0 ↔ s = -u := by
  constructor
  · intro h
    have hb : |cutoff s| ≤ 1 := by
      rw [abs_of_nonneg (cutoff_nonneg s)]
      exact cutoff_le_one s
    have hs : |s| ≤ 1 := by
      calc
        |s| = |-(u * cutoff s)| := congrArg abs (by linarith)
        _ = |u| * |cutoff s| := by rw [abs_neg, abs_mul]
        _ ≤ (1 / 4) * 1 := mul_le_mul hu hb (abs_nonneg _) (by norm_num)
        _ ≤ 1 := by norm_num
    rw [cutoff_one hs] at h
    linarith
  · rintro rfl
    have hu' : |-u| ≤ 1 := by rw [abs_neg]; linarith
    simp [cutoff_one hu']

/-- First and second RIII strands meet only at their coordinate origins. -/
theorem riii_zero_one_crossing_iff (u s t : ℝ) :
    riiiTemplate u 0 s = riiiTemplate u 1 t ↔ s = 0 ∧ t = 0 := by
  constructor
  · intro h
    exact ⟨congrFun h 0, (congrFun h 1).symm⟩
  · rintro ⟨rfl, rfl⟩
    simp [riiiTemplate]

/-- First and third RIII strands have exactly their indicated crossing. -/
theorem riii_zero_two_crossing_iff (u s t : ℝ) (hu : |u| ≤ 1 / 4) :
    riiiTemplate u 0 s = riiiTemplate u 2 t ↔ s = t ∧ t = -u := by
  constructor
  · intro h
    have hx : s = t := congrFun h 0
    have hy : 0 = t + u * cutoff t := congrFun h 1
    exact ⟨hx, (linear_cutoff_zero_iff u t hu).mp hy.symm⟩
  · rintro ⟨rfl, ht⟩
    have hy := (linear_cutoff_zero_iff u s hu).mpr ht
    simp [riiiTemplate, hy]

/-- Second and third RIII strands have exactly their indicated crossing. -/
theorem riii_one_two_crossing_iff (u s t : ℝ) :
    riiiTemplate u 1 s = riiiTemplate u 2 t ↔ s = u ∧ t = 0 := by
  constructor
  · intro h
    have hx : 0 = t := congrFun h 0
    have hy : s = t + u * cutoff t := congrFun h 1
    subst t
    simp only [cutoff_one (by norm_num : |(0 : ℝ)| ≤ 1), mul_one, zero_add] at hy
    exact ⟨hy, rfl⟩
  · rintro ⟨rfl, rfl⟩
    simp [riiiTemplate, cutoff_one (by norm_num : |(0 : ℝ)| ≤ 1)]
/-- The Euclidean disk of radius five in coordinate form. This avoids silently
using the sup-norm ball on the function type `Fin 2 → ℝ`. -/
def modelDisk : Set Plane := {p | p 0 ^ 2 + p 1 ^ 2 < 25}

/-- A genuine smooth source coordinate on an open arc. Its parameter domain
is larger than the disk, so agreement holds on a whole attachment collar. -/
structure SourceArc where
  chart : OpenPartialHomeomorph ℝ Circle
  source_eq : chart.source = Ioo (-10 : ℝ) 10
  smooth : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ chart chart.source
  inverse_smooth : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ chart.symm chart.target

/-- Source points covered by a specified finite list of local arcs. -/
def covered {n : ℕ} (arcs : Fin n → SourceArc) (x : Circle) : Prop :=
  ∃ i s, s ∈ Ioo (-10 : ℝ) 10 ∧ (arcs i).chart s = x

/-- Matching fixed planar templates inside a disk, with the same actual source
attachments, no extra strands, identical exterior, and all local over choices.
`planeChart` may reflect both templates together; this is not a global mirror
move on a diagram. No three-dimensional predicate occurs in this structure. -/
structure LocalTangleReplacement (n : ℕ)
    (before after : Fin n → ℝ → Plane)
    (localOver : Fin n → ℝ → Fin n → ℝ → Bool) (D E : Diagram) where
  planeChart : Plane ≃ₘ⟮𝓘(ℝ, Plane), 𝓘(ℝ, Plane)⟯ Plane
  arcs : Fin n → SourceArc
  disjoint_arcs : ∀ i j, i ≠ j →
    Disjoint (arcs i).chart.target (arcs j).chart.target
  before_eq : ∀ i s, s ∈ Ioo (-10 : ℝ) 10 →
    D.curve ((arcs i).chart s) = planeChart (before i s)
  after_eq : ∀ i s, s ∈ Ioo (-10 : ℝ) 10 →
    E.curve ((arcs i).chart s) = planeChart (after i s)
  no_other_strands : ∀ x,
    D.curve x ∈ planeChart '' modelDisk ∨ E.curve x ∈ planeChart '' modelDisk →
    covered arcs x
  exterior_eq : ∀ x, ¬ covered arcs x → E.curve x = D.curve x
  change_in_disk : ∀ x, D.curve x ≠ E.curve x →
    D.curve x ∈ planeChart '' modelDisk ∧ E.curve x ∈ planeChart '' modelDisk
  exterior_over : ∀ (c : OrderedDouble D.curve) (d : OrderedDouble E.curve),
    c.val = d.val → D.curve c.val.1 ∉ planeChart '' modelDisk → D.over c = E.over d
  before_over : ∀ i j s t, s ∈ Ioo (-10 : ℝ) 10 → t ∈ Ioo (-10 : ℝ) 10 →
    ∀ c : OrderedDouble D.curve,
      c.val = ((arcs i).chart s, (arcs j).chart t) →
      D.over c = localOver i s j t
  after_over : ∀ i j s t, s ∈ Ioo (-10 : ℝ) 10 → t ∈ Ioo (-10 : ℝ) 10 →
    ∀ c : OrderedDouble E.curve,
      c.val = ((arcs i).chart s, (arcs j).chart t) →
      E.over c = localOver i s j t

/-- Either choice of the upper branch of an RI kink is permitted. -/
def riOver (earlierOver : Bool) (_ : Fin 1) (s : ℝ) (_ : Fin 1) (t : ℝ) : Bool :=
  if s < t then earlierOver else !earlierOver

/-- One fixed strand lies above the other at both crossings of RII. -/
def riiOver (firstOver : Bool) (i : Fin 2) (_ : ℝ) (j : Fin 2) (_ : ℝ) : Bool :=
  if i < j then firstOver else !firstOver

/-- A single strict total height order supplies all three RIII crossings.
Cyclic pairwise over/under choices cannot be expressed by this template. -/
def riiiOver (heightRank : Equiv.Perm (Fin 3)) (i : Fin 3) (_ : ℝ)
    (j : Fin 3) (_ : ℝ) : Bool := decide (heightRank j < heightRank i)

def I (D E : Diagram) : Prop :=
  ∃ b : Bool, Nonempty (LocalTangleReplacement 1
    (riTemplate beforeTime) (riTemplate afterTime) (riOver b) D E)

def II (D E : Diagram) : Prop :=
  ∃ b : Bool, Nonempty (LocalTangleReplacement 2
    (riiTemplate beforeTime) (riiTemplate afterTime) (riiOver b) D E)

def III (D E : Diagram) : Prop :=
  ∃ rank : Equiv.Perm (Fin 3), Nonempty (LocalTangleReplacement 3
    (riiiTemplate beforeTime) (riiiTemplate afterTime) (riiiOver rank) D E)

/-- The RII template gives exactly the same first-vs-second over value
at any two positions. This includes the two created crossings. -/
theorem rii_same_upper_strand (b : Bool) (s t s' t' : ℝ) :
    riiOver b 0 s 1 t = riiOver b 0 s' 1 t' := rfl

/-- Transitivity forbids a cyclic RIII assignment. -/
theorem riii_no_cycle (rank : Equiv.Perm (Fin 3)) (i j k : Fin 3)
    (s t u : ℝ) (hij : riiiOver rank i s j t = true)
    (hjk : riiiOver rank j t k u = true) : riiiOver rank k u i s = false := by
  simp only [riiiOver, decide_eq_true_eq] at hij hjk
  simp only [riiiOver, decide_eq_false_iff_not]
  exact not_lt_of_ge (le_of_lt (lt_trans hjk hij))

end Reidemeister

/-- Independently specified zero-cost planar generators. -/
inductive FreeStep : Diagram → Diagram → Prop
  | source {D E} : SourceReparametrization D E → FreeStep D E
  | planar {D E} : PlanarMotion D E → FreeStep D E
  | ri {D E} : Reidemeister.I D E → FreeStep D E
  | rii {D E} : Reidemeister.II D E → FreeStep D E
  | riii {D E} : Reidemeister.III D E → FreeStep D E

/-- Finite symmetric reflexive transitive closure of the independent generators. -/
def FreeEquiv : Diagram → Diagram → Prop := Relation.EqvGen FreeStep

theorem freeEquiv_equivalence : Equivalence FreeEquiv := Relation.EqvGen.is_equivalence FreeStep

@[refl] theorem FreeEquiv.refl (D : Diagram) : FreeEquiv D D :=
  Relation.EqvGen.refl D

@[symm] theorem FreeEquiv.symm {D E : Diagram} (h : FreeEquiv D E) : FreeEquiv E D :=
  Relation.EqvGen.symm D E h

@[trans] theorem FreeEquiv.trans {D E F : Diagram}
    (h : FreeEquiv D E) (k : FreeEquiv E F) : FreeEquiv D F :=
  Relation.EqvGen.trans D E F h k
/-- The independent planar equivalence setoid. -/
def freeSetoid : Setoid Diagram := Relation.EqvGen.setoid FreeStep

/-- Diagram classes. Identifying these with all smooth spatial knot types
requires the still-unproved soundness, coverage, and completeness theorems. -/
abbrev DiagramKnot := Quotient freeSetoid

def diagramMk (D : Diagram) : DiagramKnot := Quotient.mk freeSetoid D

theorem diagramMk_eq_iff (D E : Diagram) : diagramMk D = diagramMk E ↔ FreeEquiv D E :=
  Quotient.eq

theorem FreeStep.freeEquiv {D E : Diagram} (h : FreeStep D E) : FreeEquiv D E :=
  Relation.EqvGen.rel D E h

end KnotHolonomy.Unknotting.DiagramEquivalence






