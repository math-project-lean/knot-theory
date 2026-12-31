import KnotHolonomy.ProofExecution20261018.Task0302FiniteDisjointLocalization

/-!
# The actual components of a finite localization of the original class

Pairwise disjoint open neighborhoods containing the specified finite points
give the actual relative inclusion sum.  Projecting to one point kills every
other neighborhood by the quotient-chain range factorization.  Actual point
excision then identifies the remaining component with the original
absolute-to-local class.  This derives the components; it does not prescribe
them as coefficients of a new generator.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
universe u

namespace KnotHolonomy.ProofExecution20261018.Task0302.FiniteSourceComponents

open DifferentialGeometry.Topology
open FiniteDisjointLocalization FiniteLocalizationNaturality

variable {X : Type u} [TopologicalSpace X] {k : ℕ}

theorem finitePoint_complement_open [T1Space X] (p : Fin k → X) :
    IsOpen (Set.range p)ᶜ := (Set.finite_range p).isClosed.isOpen_compl

omit [TopologicalSpace X] in
theorem point_not_mem_other (p : Fin k → X) (U : Fin k → Set X)
    (hmem : ∀ i, p i ∈ U i) (hdisj : Pairwise (fun i j => Disjoint (U i) (U j)))
    (i j : Fin k) (hij : i ≠ j) : p i ∉ U j := by
  intro hx
  exact Set.disjoint_left.mp (hdisj hij) (hmem i) hx

omit [TopologicalSpace X] in
theorem neighborhood_puncture_unique (p : Fin k → X) (U : Fin k → Set X)
    (hmem : ∀ i, p i ∈ U i) (hdisj : Pairwise (fun i j => Disjoint (U i) (U j)))
    (i : Fin k) : ∀ x ∈ U i, x ∈ Set.range p ↔ x = p i := by
  intro x hx
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hji : j = i
    · exact congrArg p hji
    · exact False.elim (point_not_mem_other p U hmem hdisj j i hji hx)
  · rintro rfl
    exact ⟨i, rfl⟩

omit [TopologicalSpace X] in
theorem finitePoint_neighborhood_cover (p : Fin k → X) (U : Fin k → Set X)
    (hmem : ∀ i, p i ∈ U i) : (Set.range p)ᶜ ∪ (⋃ i, U i) = univ := by
  apply eq_univ_of_forall
  intro x
  by_cases hx : x ∈ Set.range p
  · obtain ⟨i, rfl⟩ := hx
    exact Or.inr (mem_iUnion.mpr ⟨i, hmem i⟩)
  · exact Or.inl hx

/-- The identity projection to the selected point is the corresponding actual
local inclusion map, since the other summands have range in its complement. -/
theorem pointProjection_finiteRelativeSum (n : ℕ) (p : Fin k → X) (U : Fin k → Set X)
    (hmem : ∀ i, p i ∈ U i) (hdisj : Pairwise (fun i j => Disjoint (U i) (U j)))
    (x : ∀ i, integralRelativeHomology n (subspaceIntersection (Set.range p)ᶜ (U i)))
    (i : Fin k) :
    pointProjection n (Set.range p) (p i) ⟨i, rfl⟩
      (finiteRelativeSum n (Set.range p)ᶜ U x) =
      localPointMap n (Set.range p) (U i) (p i) ⟨i, rfl⟩ (x i) := by
  rw [finiteRelativeSum_apply, map_sum]
  calc
    _ = ((pointProjection n (Set.range p) (p i) ⟨i, rfl⟩).comp
        (integralRelativeHomologyMap n (singularSubspaceInclusion (U i))
          (subspaceIntersection_mapsTo (Set.range p)ᶜ (U i)))) (x i) := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        change ((pointProjection n (Set.range p) (p i) ⟨i, rfl⟩).comp
          (integralRelativeHomologyMap n (singularSubspaceInclusion (U j))
            (subspaceIntersection_mapsTo (Set.range p)ᶜ (U j)))) (x j) = 0
        rw [pointProjection_inclusion_zero n (Set.range p) (U j) (p i) ⟨i, rfl⟩
          (point_not_mem_other p U hmem hdisj i j hji.symm)]
        rfl
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    _ = _ := LinearMap.congr_fun
      (pointProjection_inclusion_eq_localPointMap n (Set.range p) (U i) (p i) ⟨i, rfl⟩)
      (x i)

/-- The actual inverse of the finite inclusion sum has these actual local
point images for every absolute class, in every homological degree. -/
theorem finite_component_point_image [T1Space X] (n : ℕ)
    (p : Fin k → X) (U : Fin k → Set X) (hU : ∀ i, IsOpen (U i))
    (hmem : ∀ i, p i ∈ U i) (hdisj : Pairwise (fun i j => Disjoint (U i) (U j)))
    (z : integralSingularHomology n X) (i : Fin k) :
    localPointMap n (Set.range p) (U i) (p i) ⟨i, rfl⟩
      ((finiteRelativeEquiv n (Set.range p)ᶜ U (finitePoint_complement_open p) hU hdisj
        (finitePoint_neighborhood_cover p U hmem)).symm
        (integralAbsoluteToRelative n (Set.range p)ᶜ z) i) =
      integralAbsoluteToRelative n ({p i}ᶜ : Set X) z := by
  let E := finiteRelativeEquiv n (Set.range p)ᶜ U (finitePoint_complement_open p)
    hU hdisj (finitePoint_neighborhood_cover p U hmem)
  have he : finiteRelativeSum n (Set.range p)ᶜ U
      (E.symm (integralAbsoluteToRelative n (Set.range p)ᶜ z)) =
      integralAbsoluteToRelative n (Set.range p)ᶜ z := E.apply_symm_apply _
  have h := congrArg (pointProjection n (Set.range p) (p i) ⟨i, rfl⟩) he
  rw [pointProjection_finiteRelativeSum n p U hmem hdisj,
    pointProjection_absoluteToRelative] at h
  exact h

theorem finite_component_eq_point_excision [T1Space X] (n : ℕ)
    (p : Fin k → X) (U : Fin k → Set X) (hU : ∀ i, IsOpen (U i))
    (hmem : ∀ i, p i ∈ U i) (hdisj : Pairwise (fun i j => Disjoint (U i) (U j)))
    (z : integralSingularHomology n X) (i : Fin k) :
    (finiteRelativeEquiv n (Set.range p)ᶜ U (finitePoint_complement_open p) hU hdisj
      (finitePoint_neighborhood_cover p U hmem)).symm
      (integralAbsoluteToRelative n (Set.range p)ᶜ z) i =
    (localPointEquiv n (Set.range p) (U i) (p i) ⟨i, rfl⟩ (hU i) (hmem i)
      (neighborhood_puncture_unique p U hmem hdisj i)).symm
      (integralAbsoluteToRelative n ({p i}ᶜ : Set X) z) := by
  apply (localPointEquiv n (Set.range p) (U i) (p i) ⟨i, rfl⟩ (hU i) (hmem i)
    (neighborhood_puncture_unique p U hmem hdisj i)).injective
  rw [LinearEquiv.apply_symm_apply]
  exact finite_component_point_image n p U hU hmem hdisj z i

/-- The actual finite sum reconstructs the original absolute-to-relative
class from its actual point localizations and the original point excisions. -/
theorem finite_absolute_class_decomposition [T1Space X] (n : ℕ)
    (p : Fin k → X) (U : Fin k → Set X) (hU : ∀ i, IsOpen (U i))
    (hmem : ∀ i, p i ∈ U i) (hdisj : Pairwise (fun i j => Disjoint (U i) (U j)))
    (z : integralSingularHomology n X) :
    (∑ i, integralRelativeHomologyMap n (singularSubspaceInclusion (U i))
      (subspaceIntersection_mapsTo (Set.range p)ᶜ (U i))
      ((localPointEquiv n (Set.range p) (U i) (p i) ⟨i, rfl⟩ (hU i) (hmem i)
        (neighborhood_puncture_unique p U hmem hdisj i)).symm
        (integralAbsoluteToRelative n ({p i}ᶜ : Set X) z))) =
      integralAbsoluteToRelative n (Set.range p)ᶜ z := by
  have h := finiteRelative_decomposition n (Set.range p)ᶜ U
    (finitePoint_complement_open p) hU hdisj (finitePoint_neighborhood_cover p U hmem)
    (integralAbsoluteToRelative n (Set.range p)ᶜ z)
  simpa only [finite_component_eq_point_excision n p U hU hmem hdisj z] using h

end KnotHolonomy.ProofExecution20261018.Task0302.FiniteSourceComponents
