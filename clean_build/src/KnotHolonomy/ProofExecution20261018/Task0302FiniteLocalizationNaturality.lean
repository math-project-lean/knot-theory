import KnotHolonomy.ProofExecution20261018.Task0302TorusPointCalibration
import KnotHolonomy.ProofExecution20261018.Task0302DisjointLocalization

/-!
# Actual pair-map naturality for finite-point localization

These are identities of the original relative singular chain maps and their
homology maps. A neighborhood avoiding a selected point maps to zero in that
point's relative homology because its entire map factors through the puncture
subspace.  No local coefficient, finite-fibre description or degree is an input
to that vanishing statement.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology CategoryTheory CategoryTheory.Limits
universe u

namespace KnotHolonomy.ProofExecution20261018.Task0302.FiniteLocalizationNaturality

open DifferentialGeometry.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- If the whole original map lies in the target subspace, its actual quotient
chain map is zero, by factorization before the original cokernel projection. -/
theorem relativeChainMap_zero_of_range (f : C(X, Y)) (A : Set X) (B : Set Y)
    (hf : MapsTo f A B) (hrange : ∀ x, f x ∈ B) :
    integralRelativeChainMap f hf = 0 := by
  let g : C(X, B) := ⟨fun x => ⟨f x, hrange x⟩, f.continuous.subtype_mk _⟩
  have hfactor : (singularSubspaceInclusion B).comp g = f := rfl
  apply (cancel_epi (cokernel.π
    (integralSingularChainMap (singularSubspaceInclusion A)))).mp
  rw [integralRelativeChainMap_π, comp_zero, ← hfactor,
    integralSingularChainMap_comp, Category.assoc, cokernel.condition, comp_zero]

theorem relativeHomologyMap_zero_of_range (n : ℕ) (f : C(X, Y)) (A : Set X) (B : Set Y)
    (hf : MapsTo f A B) (hrange : ∀ x, f x ∈ B) :
    integralRelativeHomologyMap n f hf = 0 := by
  unfold integralRelativeHomologyMap
  rw [relativeChainMap_zero_of_range f A B hf hrange, HomologicalComplex.homologyMap_zero]
  rfl

theorem complement_mapsTo_pointComplement (P : Set X) (p : X) (hp : p ∈ P) :
    MapsTo (ContinuousMap.id X) Pᶜ ({p}ᶜ : Set X) := by
  intro x hx he
  change x = p at he
  exact hx (he.symm ▸ hp)

/-- The actual identity pair map forgets every puncture except this point. -/
def pointProjection (n : ℕ) (P : Set X) (p : X) (hp : p ∈ P) :
    integralRelativeHomology n Pᶜ →ₗ[ℤ] integralLocalHomology n p :=
  integralRelativeHomologyMap n (ContinuousMap.id X)
    (complement_mapsTo_pointComplement P p hp)

theorem pointProjection_absoluteToRelative (n : ℕ) (P : Set X) (p : X) (hp : p ∈ P)
    (z : integralSingularHomology n X) :
    pointProjection n P p hp (integralAbsoluteToRelative n Pᶜ z) =
      integralAbsoluteToRelative n ({p}ᶜ : Set X) z := by
  have hn := LinearMap.congr_fun
    (integralAbsoluteToRelative_natural n (ContinuousMap.id X)
      (complement_mapsTo_pointComplement P p hp)) z
  simpa only [pointProjection, LinearMap.comp_apply,
    integralSingularHomologyMap_id, LinearMap.id_apply] using hn.symm

theorem pointProjection_inclusion (n : ℕ) (P U : Set X) (p : X) (hp : p ∈ P) :
    (pointProjection n P p hp).comp
      (integralRelativeHomologyMap n (singularSubspaceInclusion U)
        (subspaceIntersection_mapsTo Pᶜ U)) =
    integralRelativeHomologyMap n (singularSubspaceInclusion U)
      ((complement_mapsTo_pointComplement P p hp).comp
        (subspaceIntersection_mapsTo Pᶜ U)) := by
  unfold pointProjection
  rw [← integralRelativeHomologyMap_comp]
  rfl

/-- Every other disjoint neighborhood makes literally zero contribution to
the selected point; this is a quotient-chain statement, not a degree input. -/
theorem pointProjection_inclusion_zero (n : ℕ) (P U : Set X) (p : X)
    (hp : p ∈ P) (hpU : p ∉ U) :
    (pointProjection n P p hp).comp
      (integralRelativeHomologyMap n (singularSubspaceInclusion U)
        (subspaceIntersection_mapsTo Pᶜ U)) = 0 := by
  rw [pointProjection_inclusion]
  apply relativeHomologyMap_zero_of_range
  intro q hq
  change (q : X) = p at hq
  exact hpU (hq ▸ q.property)

/-- The selected neighborhood maps into the original ambient point group. -/
def localPointMap (n : ℕ) (P U : Set X) (p : X) (hp : p ∈ P) :
    integralRelativeHomology n (subspaceIntersection Pᶜ U) →ₗ[ℤ]
      integralLocalHomology n p :=
  integralRelativeHomologyMap n (singularSubspaceInclusion U)
    ((complement_mapsTo_pointComplement P p hp).comp
      (subspaceIntersection_mapsTo Pᶜ U))

theorem pointProjection_inclusion_eq_localPointMap (n : ℕ) (P U : Set X)
    (p : X) (hp : p ∈ P) :
    (pointProjection n P p hp).comp
      (integralRelativeHomologyMap n (singularSubspaceInclusion U)
        (subspaceIntersection_mapsTo Pᶜ U)) = localPointMap n P U p hp :=
  pointProjection_inclusion n P U p hp

omit [TopologicalSpace X] in
/-- A neighborhood containing exactly one of the punctures has the same
relative subspace as its literal point complement. -/
theorem local_subspace_eq_pointComplement (P U : Set X) (p : X) (hpU : p ∈ U)
    (honly : ∀ x ∈ U, x ∈ P ↔ x = p) :
    subspaceIntersection Pᶜ U = ({(⟨p, hpU⟩ : U)}ᶜ : Set U) := by
  ext q
  change ((q : X) ∉ P) ↔ q ≠ ⟨p, hpU⟩
  rw [honly q q.property]
  constructor
  · intro h he
    exact h (congrArg (fun z : U => (z : X)) he)
  · intro h he
    exact h (Subtype.ext he)

/-- Actual open-neighborhood excision proves that this point map is bijective. -/
theorem localPointMap_bijective [T1Space X] (n : ℕ) (P U : Set X) (p : X)
    (hp : p ∈ P) (hU : IsOpen U) (hpU : p ∈ U)
    (honly : ∀ x ∈ U, x ∈ P ↔ x = p) :
    Bijective (localPointMap n P U p hp) := by
  have he := local_subspace_eq_pointComplement P U p hpU honly
  have h := (integralLocalHomologyNeighborhoodIso n p U hU hpU).toLinearEquiv.bijective
  change Bijective (integralRelativeHomologyMap n (singularSubspaceInclusion U)
    (neighborhoodPointComplement_mapsTo p U hpU)) at h
  have H : ∀ hmap : MapsTo (singularSubspaceInclusion U)
      ({(⟨p, hpU⟩ : U)}ᶜ : Set U) ({p}ᶜ : Set X),
      Bijective (integralRelativeHomologyMap n (singularSubspaceInclusion U) hmap) :=
    fun _ => h
  rw [← he] at H
  exact H _

def localPointEquiv [T1Space X] (n : ℕ) (P U : Set X) (p : X)
    (hp : p ∈ P) (hU : IsOpen U) (hpU : p ∈ U)
    (honly : ∀ x ∈ U, x ∈ P ↔ x = p) :
    integralRelativeHomology n (subspaceIntersection Pᶜ U) ≃ₗ[ℤ]
      integralLocalHomology n p :=
  LinearEquiv.ofBijective (localPointMap n P U p hp)
    (localPointMap_bijective n P U p hp hU hpU honly)

theorem localPointEquiv_apply [T1Space X] (n : ℕ) (P U : Set X) (p : X)
    (hp : p ∈ P) (hU : IsOpen U) (hpU : p ∈ U)
    (honly : ∀ x ∈ U, x ∈ P ↔ x = p)
    (z : integralRelativeHomology n (subspaceIntersection Pᶜ U)) :
    localPointEquiv n P U p hp hU hpU honly z = localPointMap n P U p hp z := rfl

end KnotHolonomy.ProofExecution20261018.Task0302.FiniteLocalizationNaturality
