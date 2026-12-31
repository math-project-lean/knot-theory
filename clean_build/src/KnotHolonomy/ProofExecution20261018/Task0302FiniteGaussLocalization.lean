import KnotHolonomy.ProofExecution20261018.Task0302FiniteSourceComponents
import KnotHolonomy.ProofExecution20261018.Task0302LocalSphereComparison

/-!
# Finite localization of the original torus Gauss class

The original integral B-A class, original point excisions, original finite
inclusion sum and original sphere/equator coordinate give a literal sum of
local chart images.  Every source component is derived from the original
absolute class.  This is a general localization theorem: an actual Gauss
finite-fibre supplier and the local map computations are separate obligations.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.FiniteGaussLocalization

open DifferentialGeometry.Topology
open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap (Torus Sphere2)
open IntegralTorusGaussCycle IntegralSingularLoopClass
open IntegralHurewiczSphereEquator IntegralHurewiczSphereLocalOrientation
open FiniteLocalizationNaturality FiniteSourceComponents LocalSphereComparison
open TorusPointCalibration

variable {k : ℕ}

/-- The local source class is the inverse of the actual neighborhood-to-point
excision on the original absolute-to-point class. -/
def originalLocalTorusComponent (p : Fin k → Torus) (U : Fin k → Set Torus)
    (hU : ∀ i, IsOpen (U i)) (hmem : ∀ i, p i ∈ U i)
    (hdisj : Pairwise (fun i j => Disjoint (U i) (U j))) (i : Fin k) :
    integralRelativeHomology 2 (subspaceIntersection (Set.range p)ᶜ (U i)) :=
  (localPointEquiv 2 (Set.range p) (U i) (p i) ⟨i, rfl⟩ (hU i) (hmem i)
    (neighborhood_puncture_unique p U hmem hdisj i)).symm
    (integralAbsoluteToRelative 2 ({p i}ᶜ : Set Torus) torus2ClassZ)

/-- The fixed original sphere coordinate equals the finite sum of the actual
local target-chart images, with no assumed source coefficient or degree. -/
theorem original_torus_coordinate_eq_finite_local_sum
    (p : Fin k → Torus) (U : Fin k → Set Torus)
    (hU : ∀ i, IsOpen (U i)) (hmem : ∀ i, p i ∈ U i)
    (hdisj : Pairwise (fun i j => Disjoint (U i) (U j)))
    (f : C(Torus, Sphere2)) (hf : MapsTo f (Set.range p)ᶜ NorthComplementZ)
    (hSouth : ∀ i, ∀ q : U i,
      f ((singularSubspaceInclusion (U i)) q) ∈ SouthComplementZ) :
    sphere2EquatorCoordinatesZ (mappedTorus2ClassZ f) =
      ∑ i, northPlaneLocalCoordinatesZ
        (integralRelativeHomologyMap 2
          (localChartMap f (singularSubspaceInclusion (U i)) (hSouth i))
          (localChartMap_mapsTo (Set.range p)ᶜ
            (subspaceIntersection (Set.range p)ᶜ (U i)) f hf
            (singularSubspaceInclusion (U i))
            (subspaceIntersection_mapsTo (Set.range p)ᶜ (U i)) (hSouth i))
          (originalLocalTorusComponent p U hU hmem hdisj i)) := by
  rw [← torus2ClassZ_naturality, sphere2EquatorCoordinatesZ_eq_local,
    sphereNorthGlobalToLocalZ_apply]
  change northPlaneLocalCoordinatesZ (sphereNorthLocalToPlaneZ
    (integralAbsoluteToRelative 2 NorthComplementZ
      (integralSingularHomologyMap 2 f torus2ClassZ))) = _
  have hnat := LinearMap.congr_fun
    (integralAbsoluteToRelative_natural 2 f hf) torus2ClassZ
  change integralAbsoluteToRelative 2 NorthComplementZ
      (integralSingularHomologyMap 2 f torus2ClassZ) =
    integralRelativeHomologyMap 2 f hf
      (integralAbsoluteToRelative 2 (Set.range p)ᶜ torus2ClassZ) at hnat
  rw [hnat]
  have hdecomp := finite_absolute_class_decomposition 2 p U hU hmem hdisj torus2ClassZ
  rw [← hdecomp, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg northPlaneLocalCoordinatesZ
  exact local_target_comparison_apply (Set.range p)ᶜ
    (subspaceIntersection (Set.range p)ᶜ (U i)) f hf
    (singularSubspaceInclusion (U i))
    (subspaceIntersection_mapsTo (Set.range p)ᶜ (U i)) (hSouth i)
    (originalLocalTorusComponent p U hU hmem hdisj i)

/-- In the actual translated ordered chart, the original absolute point
class is the inverse image of the independently fixed positive generator. -/
theorem original_point_class_eq_fixed_positive (s t : ℝ) :
    integralAbsoluteToRelative 2 ({orderedPoint s t}ᶜ : Set Torus) torus2ClassZ =
      (orderedPointLocalH2Iso s t).toLinearEquiv.symm northPlanePositiveLocalZ := by
  apply (orderedPointLocalH2Iso s t).toLinearEquiv.injective
  rw [LinearEquiv.apply_symm_apply]
  exact original_class_orderedPoint_positive s t

/-- The finite source component has coefficient +1 in the same actual
ordered point chart, transported by actual neighborhood excision. -/
theorem originalLocalTorusComponent_eq_fixed_positive
    (s t : Fin k → ℝ) (U : Fin k → Set Torus)
    (hU : ∀ i, IsOpen (U i)) (hmem : ∀ i, orderedPoint (s i) (t i) ∈ U i)
    (hdisj : Pairwise (fun i j => Disjoint (U i) (U j))) (i : Fin k) :
    originalLocalTorusComponent (fun j => orderedPoint (s j) (t j)) U hU hmem hdisj i =
      (localPointEquiv 2 (Set.range (fun j => orderedPoint (s j) (t j))) (U i)
        (orderedPoint (s i) (t i)) ⟨i, rfl⟩ (hU i) (hmem i)
        (neighborhood_puncture_unique (fun j => orderedPoint (s j) (t j)) U hmem hdisj i)).symm
        ((orderedPointLocalH2Iso (s i) (t i)).toLinearEquiv.symm northPlanePositiveLocalZ) := by
  unfold originalLocalTorusComponent
  rw [original_point_class_eq_fixed_positive]

end KnotHolonomy.ProofExecution20261018.Task0302.FiniteGaussLocalization
