import KnotHolonomy.ProofExecution20261018.Task0302FiniteGaussLocalization
import KnotHolonomy.ProofExecution20261018.Task0302FinitePointNeighborhoods

/-!
# Finite-fibre consumer for the original torus localization

An actual finite north-pole fibre supplies the global pair-map condition.
Intersecting the prescribed open windows with the preimage of the original
south-pole complement, then applying the metric neighborhood construction,
supplies all local neighborhoods and target chart conditions internally.

The result is the literal finite sum of the original local target-chart maps
on the components of the original integral B-minus-A class.  The ordered-chart
specialization also identifies those same components with the independently
fixed positive local generator through the actual point excisions and actual
translated ordered charts.

This is a consumer of an exact finite-fibre hypothesis.  It neither supplies
that hypothesis for the original Gauss map nor assumes or assigns any local
degree, expected coefficient, or value of the whole 00 term.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.FiniteFiberLocalization

open DifferentialGeometry.Topology
open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap (Torus Sphere2)
open IntegralTorusGaussCycle IntegralSingularLoopClass
open IntegralHurewiczSphereEquator IntegralHurewiczSphereLocalOrientation
open FiniteLocalizationNaturality FiniteSourceComponents LocalSphereComparison
open TorusPointCalibration FiniteGaussLocalization FinitePointNeighborhoods

variable {k : ℕ}

/-- The exact north fibre supplies the global map of point-complement pairs. -/
theorem finite_fiber_mapsTo (p : Fin k → Torus) (f : C(Torus, Sphere2))
    (hfiber : ∀ q, f q = standardNorthPoleZ ↔ q ∈ Set.range p) :
    MapsTo f (Set.range p)ᶜ NorthComplementZ := by
  intro q hq he
  exact hq ((hfiber q).mp he)

/-- Every specified fibre point lies in the original south-pole chart domain. -/
theorem finite_fiber_point_mem_south (p : Fin k → Torus) (f : C(Torus, Sphere2))
    (hfiber : ∀ q, f q = standardNorthPoleZ ↔ q ∈ Set.range p) (i : Fin k) :
    f (p i) ∈ SouthComplementZ := by
  rw [(hfiber (p i)).mpr ⟨i, rfl⟩]
  exact unitSphere_ne_antipode standardNorthPoleZ

/-- The actual finite fibre and the prescribed windows produce all witnesses
needed by the original finite sum formula.  In particular, disjointness and
both target pair-map conditions are conclusions, not supplied certificates. -/
theorem exists_finite_fiber_localization
    (p : Fin k → Torus) (hp : Injective p)
    (f : C(Torus, Sphere2))
    (hfiber : ∀ q, f q = standardNorthPoleZ ↔ q ∈ Set.range p)
    (W : Fin k → Set Torus) (hW : ∀ i, IsOpen (W i)) (hWmem : ∀ i, p i ∈ W i) :
    ∃ (U : Fin k → Set Torus)
      (hU : ∀ i, IsOpen (U i)) (hmem : ∀ i, p i ∈ U i)
      (hdisj : Pairwise (fun i j => Disjoint (U i) (U j)))
      (hglobal : MapsTo f (Set.range p)ᶜ NorthComplementZ)
      (hSouth : ∀ i, ∀ q : U i,
        f ((singularSubspaceInclusion (U i)) q) ∈ SouthComplementZ),
      (∀ i, U i ⊆ W i) ∧
      sphere2EquatorCoordinatesZ (mappedTorus2ClassZ f) =
        ∑ i, northPlaneLocalCoordinatesZ
          (integralRelativeHomologyMap 2
            (localChartMap f (singularSubspaceInclusion (U i)) (hSouth i))
            (localChartMap_mapsTo (Set.range p)ᶜ
              (subspaceIntersection (Set.range p)ᶜ (U i)) f hglobal
              (singularSubspaceInclusion (U i))
              (subspaceIntersection_mapsTo (Set.range p)ᶜ (U i)) (hSouth i))
            (originalLocalTorusComponent p U hU hmem hdisj i)) := by
  let V : Fin k → Set Torus := fun i => W i ∩ f ⁻¹' SouthComplementZ
  have hV : ∀ i, IsOpen (V i) := fun i =>
    (hW i).inter (isOpen_compl_singleton.preimage f.continuous)
  have hVmem : ∀ i, p i ∈ V i := fun i =>
    ⟨hWmem i, finite_fiber_point_mem_south p f hfiber i⟩
  obtain ⟨U, hU, hmem, hsub, hdisj⟩ :=
    exists_disjoint_open_torus_neighborhoods p hp V hV hVmem
  have hSouth : ∀ i, ∀ q : U i,
      f ((singularSubspaceInclusion (U i)) q) ∈ SouthComplementZ := by
    intro i q
    exact (hsub i q.property).2
  have hglobal : MapsTo f (Set.range p)ᶜ NorthComplementZ :=
    finite_fiber_mapsTo p f hfiber
  refine ⟨U, hU, hmem, hdisj, hglobal, hSouth, ?_, ?_⟩
  · intro i q hq
    exact (hsub i hq).1
  · exact original_torus_coordinate_eq_finite_local_sum p U hU hmem hdisj f hglobal hSouth

/-- Choose the neighborhoods inside the actual translated ordered source
charts.  The source components in the same literal sum are simultaneously
calibrated by the fixed positive local generator.  Real lifts retain the
original period-one FIRST, SECOND order; no local coefficient is an input. -/
theorem exists_ordered_finite_fiber_localization
    (s t : Fin k → ℝ) (hp : Injective (fun i => orderedPoint (s i) (t i)))
    (f : C(Torus, Sphere2))
    (hfiber : ∀ q, f q = standardNorthPoleZ ↔
      q ∈ Set.range (fun i => orderedPoint (s i) (t i))) :
    ∃ (U : Fin k → Set Torus)
      (hU : ∀ i, IsOpen (U i)) (hmem : ∀ i, orderedPoint (s i) (t i) ∈ U i)
      (hdisj : Pairwise (fun i j => Disjoint (U i) (U j)))
      (hglobal : MapsTo f (Set.range (fun i => orderedPoint (s i) (t i)))ᶜ NorthComplementZ)
      (hSouth : ∀ i, ∀ q : U i,
        f ((singularSubspaceInclusion (U i)) q) ∈ SouthComplementZ),
      (∀ i, U i ⊆ (orderedPointChart (s i) (t i)).source) ∧
      (∀ i,
        originalLocalTorusComponent (fun j => orderedPoint (s j) (t j)) U hU hmem hdisj i =
          (localPointEquiv 2 (Set.range (fun j => orderedPoint (s j) (t j))) (U i)
            (orderedPoint (s i) (t i)) ⟨i, rfl⟩ (hU i) (hmem i)
            (neighborhood_puncture_unique
              (fun j => orderedPoint (s j) (t j)) U hmem hdisj i)).symm
            ((orderedPointLocalH2Iso (s i) (t i)).toLinearEquiv.symm northPlanePositiveLocalZ)) ∧
      sphere2EquatorCoordinatesZ (mappedTorus2ClassZ f) =
        ∑ i, northPlaneLocalCoordinatesZ
          (integralRelativeHomologyMap 2
            (localChartMap f (singularSubspaceInclusion (U i)) (hSouth i))
            (localChartMap_mapsTo (Set.range (fun j => orderedPoint (s j) (t j)))ᶜ
              (subspaceIntersection (Set.range (fun j => orderedPoint (s j) (t j)))ᶜ (U i))
              f hglobal (singularSubspaceInclusion (U i))
              (subspaceIntersection_mapsTo
                (Set.range (fun j => orderedPoint (s j) (t j)))ᶜ (U i)) (hSouth i))
            (originalLocalTorusComponent
              (fun j => orderedPoint (s j) (t j)) U hU hmem hdisj i)) := by
  obtain ⟨U, hU, hmem, hdisj, hglobal, hSouth, hsub, hsum⟩ :=
    exists_finite_fiber_localization (fun i => orderedPoint (s i) (t i)) hp f hfiber
      (fun i => (orderedPointChart (s i) (t i)).source)
      (fun i => (orderedPointChart (s i) (t i)).open_source)
      (fun i => orderedPoint_mem_chart_source (s i) (t i))
  exact ⟨U, hU, hmem, hdisj, hglobal, hSouth, hsub,
    (fun i => originalLocalTorusComponent_eq_fixed_positive s t U hU hmem hdisj i), hsum⟩

end KnotHolonomy.ProofExecution20261018.Task0302.FiniteFiberLocalization
