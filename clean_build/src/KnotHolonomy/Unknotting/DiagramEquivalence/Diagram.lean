import KnotHolonomy.Unknotting.CircleRegularity
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ImmersionDiff
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic

/-!
# Independent smooth planar diagrams

A diagram is an actual smooth regular planar curve with finitely many double
pairs, no triple point, transverse planar branch tangents, and coherent
over/under choices. It contains no spatial knot, height realization, ambient
equivalence, Reidemeister theorem, or unknotting conclusion.

The ordered double-pair set contains every actual collision away from the
diagonal. Flipping a crossing changes both orderings of one unordered pair and
leaves the planar curve and all other crossing choices unchanged.
-/

noncomputable section
open Set
open scoped Manifold ContDiff

namespace KnotHolonomy.Unknotting.DiagramEquivalence

attribute [local instance] Classical.propDecidable finrank_real_complex_fact'

/-- The actual real coordinate plane. -/
abbrev Plane := Fin 2 → ℝ

/-- All ordered non-diagonal double pairs of a planar curve. -/
def orderedDouble (curve : Circle → Plane) : Set (Circle × Circle) :=
  {p | p.1 ≠ p.2 ∧ curve p.1 = curve p.2}

/-- An ordered pair of distinct preimages of the same actual planar point. -/
abbrev OrderedDouble (curve : Circle → Plane) := ↥(orderedDouble curve)

/-- Reverse the order of the two preimages at a crossing. -/
def swapDouble {curve : Circle → Plane} (c : OrderedDouble curve) :
    OrderedDouble curve :=
  ⟨(c.val.2, c.val.1), c.property.1.symm, c.property.2.symm⟩

@[simp] theorem swapDouble_fst {curve : Circle → Plane} (c : OrderedDouble curve) :
    (swapDouble c).val.1 = c.val.2 := rfl

@[simp] theorem swapDouble_snd {curve : Circle → Plane} (c : OrderedDouble curve) :
    (swapDouble c).val.2 = c.val.1 := rfl

@[simp] theorem swapDouble_swapDouble {curve : Circle → Plane} (c : OrderedDouble curve) :
    swapDouble (swapDouble c) = c := by
  apply Subtype.ext
  rfl

@[simp] theorem swapDouble_eq_swapDouble_iff {curve : Circle → Plane}
    (c d : OrderedDouble curve) : swapDouble c = swapDouble d ↔ c = d := by
  constructor
  · intro h
    simpa using congrArg swapDouble h
  · exact congrArg swapDouble

theorem swapDouble_eq_iff {curve : Circle → Plane} (c d : OrderedDouble curve) :
    swapDouble c = d ↔ c = swapDouble d := by
  constructor <;> intro h
  · simpa using congrArg swapDouble h
  · simpa using congrArg swapDouble h

theorem swapDouble_ne_self {curve : Circle → Plane} (c : OrderedDouble curve) :
    swapDouble c ≠ c := by
  intro h
  exact c.property.1 (congrArg (fun d : OrderedDouble curve => d.val.1) h).symm

/-- The derivative of an actual angular source curve through `x`. -/
def angularTangent (curve : Circle → Plane) (x : Circle) : Plane :=
  deriv (fun s : ℝ => curve (x * Circle.exp s)) 0

/-- A genuine one-component smooth planar knot diagram with independent
combinatorial crossing choices. No geometric realization is assumed. -/
structure Diagram where
  curve : Circle → Plane
  smooth : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ curve
  regular : ∀ x, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) curve x
  finite_double : (orderedDouble curve).Finite
  noTriple : ∀ x y z, curve x = curve y → curve x = curve z →
    x = y ∨ x = z ∨ y = z
  transverse : ∀ c : OrderedDouble curve,
    LinearIndependent ℝ ![angularTangent curve c.val.1,
                          angularTangent curve c.val.2]
  «over» : OrderedDouble curve → Bool
  over_swap : ∀ c, «over» (swapDouble c) = !«over» c

namespace Diagram

/-- All source points which participate in a crossing. -/
def crossingPreimages (D : Diagram) : Set Circle :=
  Prod.fst '' orderedDouble D.curve

theorem finite_crossingPreimages (D : Diagram) : D.crossingPreimages.Finite :=
  D.finite_double.image Prod.fst

@[simp] theorem mem_crossingPreimages_iff (D : Diagram) (x : Circle) :
    x ∈ D.crossingPreimages ↔ ∃ y, x ≠ y ∧ D.curve x = D.curve y := by
  constructor
  · rintro ⟨⟨a, b⟩, hab, hax⟩
    subst x
    exact ⟨b, hab⟩
  · rintro ⟨y, hxy⟩
    exact ⟨(x, y), hxy, rfl⟩

/-- The absence of triple points makes each crossing preimage's partner unique. -/
theorem orderedDouble_fst_injective (D : Diagram) :
    Function.Injective (fun c : OrderedDouble D.curve => c.val.1) := by
  intro c d h
  apply Subtype.ext
  apply Prod.ext h
  rcases D.noTriple c.val.1 c.val.2 d.val.2 c.property.2
    ((congrArg D.curve h).trans d.property.2) with h₁ | h₂ | h₃
  · exact False.elim (c.property.1 h₁)
  · exact False.elim (d.property.1 (h.symm.trans h₂))
  · exact h₃

/-- The actual planar points at which two distinct source points meet. -/
def crossingPoints (D : Diagram) : Set Plane :=
  D.curve '' D.crossingPreimages

theorem finite_crossingPoints (D : Diagram) : D.crossingPoints.Finite :=
  D.finite_crossingPreimages.image D.curve

/-- Both source points of every crossing are included in `crossingPreimages`. -/
theorem orderedDouble_fst_mem (D : Diagram) (c : OrderedDouble D.curve) :
    c.val.1 ∈ D.crossingPreimages :=
  (D.mem_crossingPreimages_iff _).mpr ⟨c.val.2, c.property⟩

theorem orderedDouble_snd_mem (D : Diagram) (c : OrderedDouble D.curve) :
    c.val.2 ∈ D.crossingPreimages :=
  D.orderedDouble_fst_mem (swapDouble c)

/-- The two orderings describe one unordered crossing. -/
def SameCrossing (D : Diagram) (c d : OrderedDouble D.curve) : Prop :=
  d = c ∨ d = swapDouble c

@[simp] theorem sameCrossing_self (D : Diagram) (c : OrderedDouble D.curve) :
    D.SameCrossing c c := Or.inl rfl

@[simp] theorem sameCrossing_swap (D : Diagram) (c d : OrderedDouble D.curve) :
    D.SameCrossing c (swapDouble d) ↔ D.SameCrossing c d := by
  simp only [SameCrossing, swapDouble_eq_iff, swapDouble_swapDouble]
  exact or_comm

/-- Switch precisely one crossing, retaining the whole planar curve. -/
def flip (D : Diagram) (c : OrderedDouble D.curve) : Diagram where
  curve := D.curve
  smooth := D.smooth
  regular := D.regular
  finite_double := D.finite_double
  noTriple := D.noTriple
  transverse := D.transverse
  «over» d := if D.SameCrossing c d then !D.over d else D.over d
  over_swap d := by
    by_cases hd : D.SameCrossing c d
    · have hs := (D.sameCrossing_swap c d).mpr hd
      simp only [ite_eq_left hd, ite_eq_left hs, D.over_swap, Bool.not_not]
    · have hs : ¬ D.SameCrossing c (swapDouble d) := by
        simpa only [D.sameCrossing_swap] using hd
      simp only [ite_eq_right hd, ite_eq_right hs, D.over_swap]

@[simp] theorem flip_curve (D : Diagram) (c : OrderedDouble D.curve) :
    (D.flip c).curve = D.curve := rfl

@[simp] theorem flip_over_self (D : Diagram) (c : OrderedDouble D.curve) :
    (D.flip c).over c = !D.over c := by
  simp [flip]

@[simp] theorem flip_over_swap (D : Diagram) (c : OrderedDouble D.curve) :
    (D.flip c).over (swapDouble c) = !D.over (swapDouble c) := by
  simp [flip, SameCrossing]

theorem flip_over_of_not_sameCrossing (D : Diagram)
    (c d : OrderedDouble D.curve) (h : ¬ D.SameCrossing c d) :
    (D.flip c).over d = D.over d := by
  simp only [flip, ite_eq_right h]

/-- The selected ordering is immaterial: both name the same crossing switch. -/
theorem flip_swap (D : Diagram) (c : OrderedDouble D.curve) :
    D.flip (swapDouble c) = D.flip c := by
  cases D
  simp only [flip, SameCrossing, swapDouble_swapDouble]
  congr 1
  funext d
  by_cases h : d = c ∨ d = swapDouble c <;> simp [h, or_comm]

/-- Switching the same crossing twice restores the complete diagram. -/
@[simp] theorem flip_flip (D : Diagram) (c : OrderedDouble D.curve) :
    (D.flip c).flip c = D := by
  cases D
  simp only [flip, SameCrossing]
  congr 1
  funext d
  by_cases h : d = c ∨ d = swapDouble c <;> simp [h]

/-- The usual positively parametrized unit circle in the coordinate plane. -/
def roundCurve (z : Circle) : Plane := ![(z : ℂ).re, (z : ℂ).im]

theorem roundCurve_injective : Function.Injective roundCurve := by
  intro z w h
  exact Circle.ext (Complex.ext (congrFun h 0) (congrFun h 1))

theorem roundCurve_smooth : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ roundCurve := by
  apply contMDiff_pi_space.mpr
  intro i
  fin_cases i
  · exact Complex.reCLM.contMDiff.comp (contMDiff_coe_sphere (E := ℂ) (n := 1))
  · exact Complex.imCLM.contMDiff.comp (contMDiff_coe_sphere (E := ℂ) (n := 1))

theorem roundCurve_angular_hasDerivAt (θ : ℝ) :
    HasDerivAt (roundCurve ∘ Circle.exp) ![-Real.sin θ, Real.cos θ] θ := by
  rw [show roundCurve ∘ Circle.exp = fun t => ![Real.cos t, Real.sin t] by
    funext t
    ext i
    fin_cases i <;>
      simp [roundCurve, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]]
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact Real.hasDerivAt_cos θ
  · exact Real.hasDerivAt_sin θ

theorem roundCurve_angularVelocity_ne_zero (θ : ℝ) :
    (![-Real.sin θ, Real.cos θ] : Plane) ≠ 0 := by
  intro h
  have hs : -Real.sin θ = 0 := congrFun h 0
  have hc : Real.cos θ = 0 := congrFun h 1
  have htrig := Real.sin_sq_add_cos_sq θ
  nlinarith

theorem roundCurve_regular (z : Circle) :
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) roundCurve z :=
  circle_isDiffImmersionAt_of_nonzero_angular_deriv roundCurve_smooth
    roundCurve_angular_hasDerivAt roundCurve_angularVelocity_ne_zero z

theorem roundCurve_orderedDouble_eq_empty : orderedDouble roundCurve = ∅ := by
  ext p
  simp only [orderedDouble, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  exact fun h => h.1 (roundCurve_injective h.2)

/-- The actual crossing-free round circle, without a spatial unknot assumption. -/
def round : Diagram where
  curve := roundCurve
  smooth := roundCurve_smooth
  regular := roundCurve_regular
  finite_double := by
    rw [roundCurve_orderedDouble_eq_empty]
    exact Set.finite_empty
  noTriple x y _ hxy _ := Or.inl (roundCurve_injective hxy)
  transverse c := False.elim (c.property.1 (roundCurve_injective c.property.2))
  «over» c := False.elim (c.property.1 (roundCurve_injective c.property.2))
  over_swap c := False.elim (c.property.1 (roundCurve_injective c.property.2))

@[simp] theorem round_curve : round.curve = roundCurve := rfl

@[simp] theorem round_crossingPreimages_empty : round.crossingPreimages = ∅ := by
  simp only [crossingPreimages, round_curve, roundCurve_orderedDouble_eq_empty,
    Set.image_empty]

end Diagram
end KnotHolonomy.Unknotting.DiagramEquivalence




