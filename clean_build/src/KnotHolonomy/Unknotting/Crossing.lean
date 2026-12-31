import KnotHolonomy.Unknotting.KnotType
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.Fin.VecNotation

/-!
# A geometric single-crossing event in the three-sphere

A jointly smooth family is embedded away from time zero, is an immersion
also at time zero, and has exactly one unordered double pair there.
The two branch directions and their relative time velocity are independent
in ambient R4. Thus the three-variable difference map has rank three:
this is event transversality, not transversality of two 1D submanifolds of S3.

The relation on knot types is saturated over all actual representatives.
No assertion identifying it with planar-diagram moves or proving that every
knot can be unknotted is assumed here.
-/

noncomputable section
open Set
open scoped Manifold ContDiff

namespace KnotHolonomy.Unknotting
open KnotType

abbrev AmbientFour := EuclideanSpace ℝ (Fin 4)

/-- Concrete smooth geometry witnessing one isolated crossing event.
Time reversal is admitted by the relation below. Regularity uses Mathlib's
existing differential-immersion predicate in finite-dimensional manifolds. -/
structure CrossingHomotopy (K L : Representative) where
  family : ℝ → Circle → S3
  smooth : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 1)) (𝓡 3) ∞
    (fun tx : ℝ × Circle => family tx.1 tx.2)
  source : ∀ x, family (-1) x = K x
  target : ∀ x, family 1 x = L x
  regular : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ x,
    IsDiffImmersionAt (𝓡 1) (𝓡 3) (family t) x
  injective_off_event : ∀ t ∈ Icc (-1 : ℝ) 1, t ≠ 0 →
    Function.Injective (family t)
  first : Circle
  second : Circle
  distinct : first ≠ second
  double_point : family 0 first = family 0 second
  only_double_pair : ∀ x y, x ≠ y → family 0 x = family 0 y →
    (x = first ∧ y = second) ∨ (x = second ∧ y = first)
  firstCurve : ℝ → Circle
  secondCurve : ℝ → Circle
  firstCurve_smooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ firstCurve
  secondCurve_smooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ secondCurve
  firstCurve_zero : firstCurve 0 = first
  secondCurve_zero : secondCurve 0 = second
  firstTangent : AmbientFour
  secondTangent : AmbientFour
  firstVelocity : AmbientFour
  secondVelocity : AmbientFour
  firstTangent_deriv : HasDerivAt
    (fun s => (family 0 (firstCurve s) : AmbientFour)) firstTangent 0
  secondTangent_deriv : HasDerivAt
    (fun s => (family 0 (secondCurve s) : AmbientFour)) secondTangent 0
  firstVelocity_deriv : HasDerivAt
    (fun t => (family t first : AmbientFour)) firstVelocity 0
  secondVelocity_deriv : HasDerivAt
    (fun t => (family t second : AmbientFour)) secondVelocity 0
  transverse : LinearIndependent ℝ
    ![firstTangent, secondTangent, firstVelocity - secondVelocity]

/-- Either time direction of a witnessed geometric event is an allowed move. -/
def RepresentativeCrossing (K L : Representative) : Prop :=
  Nonempty (CrossingHomotopy K L) ∨ Nonempty (CrossingHomotopy L K)

@[symm] theorem RepresentativeCrossing.symm {K L : Representative}
    (h : RepresentativeCrossing K L) : RepresentativeCrossing L K := Or.symm h

/-- A single crossing on knot types may use any representatives of its two classes. -/
def Crossing (k l : Knot) : Prop :=
  ∃ K L : Representative, mk K = k ∧ mk L = l ∧ RepresentativeCrossing K L

@[symm] theorem Crossing.symm {k l : Knot} (h : Crossing k l) : Crossing l k := by
  obtain ⟨K, L, hK, hL, h⟩ := h
  exact ⟨L, K, hL, hK, h.symm⟩

theorem Crossing.of_homotopy {K L : Representative} (h : CrossingHomotopy K L) :
    Crossing (mk K) (mk L) := ⟨K, L, rfl, rfl, Or.inl ⟨h⟩⟩

/-- Replacing either endpoint by an ambient-equivalent presentation preserves the move. -/
theorem crossing_mk_congr {K K' L L' : Representative}
    (hK : AmbientEquiv K K') (hL : AmbientEquiv L L') :
    Crossing (mk K) (mk L) ↔ Crossing (mk K') (mk L') := by
  rw [(mk_eq_mk_iff K K').mpr hK, (mk_eq_mk_iff L L').mpr hL]

end KnotHolonomy.Unknotting
