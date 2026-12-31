import KnotHolonomy.ProofExecution20261018.Task0302FiniteFiberLocalization
import KnotHolonomy.ProofExecution20261018.Task0302FlattenedRootNorthChart
import KnotHolonomy.ProofExecution20261018.Task0302FiniteRootSourceCalibration
import KnotHolonomy.ProofExecution20261018.Task0302TriangularLocalSign

/-!
# The numerical value of the original actual 00 entry

The actual closed Gauss homotopies identify the original 00 class with
rootGauss. Its whole north fibre is exactly the injective family indexed by
Fin m. The finite neighborhood supplier selects disjoint open neighborhoods
inside the actual ordered source charts and their actual target-sign windows.

On every such neighborhood the literal north stereographic chart has the
verified triangular signs. Its relative H2 map is therefore minus the map
of the SAME original ordered source chart. That chart sends the original
finite local B-minus-A torus component to the independently fixed positive
north-plane class. Original finite localization thus sums m copies of -1.

The final theorem has only m and its positivity as inputs. No finite-fibre,
local-degree, source-coefficient, separation, or homotopy certificate is an
input to the numerical result. The original FIRST/SECOND order, original
target coefficient space, and original actualGaussMatrixZ are retained.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.ActualZeroZeroNumericValue

open DifferentialGeometry.Topology
open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap (Torus Sphere2)
open IntegralTorusGaussCycle IntegralSingularLoopClass
open IntegralHurewiczSphereEquator IntegralHurewiczSphereLocalOrientation
open FiniteGaussLocalization FiniteFiberLocalization LocalSphereComparison
open FiniteRootSourceCalibration TriangularLocalSign
open StandardClosedRootPoints FlattenedGaussFiber FlattenedRootNorthChart
open TorusPointCalibration

local notation "P" => NorthEquatorPlaneZ
local notation "E3" => TargetLinkingGaussMap.E3

variable (m : ℕ) (hm : 0 < m)

/-- Every actual root neighborhood inside its verified sign window has
coefficient -1 on the original finite local torus component. The pair-map
proofs here are the same structural witnesses used by finite localization. -/
theorem localChart_component_eq_neg_positive
    (U : Fin m → Set Torus) (hU : ∀ i, IsOpen (U i))
    (hmem : ∀ i, rootPoint m hm i ∈ U i)
    (hdisj : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hsub : ∀ i, U i ⊆ rootWindow m hm i)
    (hglobal : MapsTo (rootGauss m hm) (Set.range (rootPoint m hm))ᶜ NorthComplementZ)
    (hSouth : ∀ i, ∀ q : U i,
      rootGauss m hm ((singularSubspaceInclusion (U i)) q) ∈ SouthComplementZ)
    (i : Fin m) :
    integralRelativeHomologyMap 2
      (localChartMap (rootGauss m hm) (singularSubspaceInclusion (U i)) (hSouth i))
      (localChartMap_mapsTo (Set.range (rootPoint m hm))ᶜ
        (subspaceIntersection (Set.range (rootPoint m hm))ᶜ (U i))
        (rootGauss m hm) hglobal (singularSubspaceInclusion (U i))
        (subspaceIntersection_mapsTo (Set.range (rootPoint m hm))ᶜ (U i)) (hSouth i))
      (originalLocalTorusComponent (rootPoint m hm) U hU hmem hdisj i) =
      -northPlanePositiveLocalZ := by
  have hUs : ∀ j, U j ⊆
      (orderedPointChart (rootFirstLift m hm j) (rootSecondLift m hm j)).source :=
    fun j => (hsub j).trans (rootWindow_subset_source m hm j)
  let A : Set (U i) := subspaceIntersection (Set.range (rootPoint m hm))ᶜ (U i)
  let c : C(U i, P) := actualChart (rootFirstLift m hm) (rootSecondLift m hm) U hUs i
  let F : C(U i, P) :=
    localChartMap (rootGauss m hm) (singularSubspaceInclusion (U i)) (hSouth i)
  have hc : MapsTo c A ({0}ᶜ : Set P) :=
    actualChart_mapsTo (rootFirstLift m hm) (rootSecondLift m hm) U hUs i
  have hsign (q : U i) :
      ((c q : E3) 0 ≠ 0 → 0 < (c q : E3) 0 * (F q : E3) 1) ∧
      ((c q : E3) 0 = 0 → (c q : E3) 1 ≠ 0 →
        0 < (c q : E3) 1 * (F q : E3) 0) := by
    exact rootWindow_chart_signs m hm i q (hsub i q.property) (hSouth i q)
  have hmap := relative_h2_eq_neg_pullback A c F hc
    (fun q _ => (hsign q).1) (fun q _ => (hsign q).2)
  calc
    _ = -(integralRelativeHomologyMap 2 c hc
        (originalLocalTorusComponent (rootPoint m hm) U hU hmem hdisj i)) :=
      LinearMap.congr_fun hmap _
    _ = -northPlanePositiveLocalZ := congrArg (fun z => -z)
      (actualChart_component_positive (rootFirstLift m hm) (rootSecondLift m hm)
        U hU hmem hdisj hUs i)

/-- The actual finite fibre, actual local signs, original source calibration,
and original finite localization give the entire flattened Gauss coordinate. -/
theorem rootGauss_coordinate :
    sphere2EquatorCoordinatesZ (mappedTorus2ClassZ (rootGauss m hm)) = -(m : ℤ) := by
  obtain ⟨U, hU, hmem, hdisj, hglobal, hSouth, hsub, hsum⟩ :=
    exists_finite_fiber_localization (rootPoint m hm) (rootPoint_injective m hm)
      (rootGauss m hm) (rootGauss_north_iff m hm)
      (rootWindow m hm) (rootWindow_isOpen m hm) (rootPoint_mem_rootWindow m hm)
  rw [hsum]
  simp only [localChart_component_eq_neg_positive m hm U hU hmem hdisj hsub hglobal hSouth,
    map_neg, northPlaneLocalCoordinatesZ_positive]
  simp

/-- The literal original actual 00 matrix entry equals -m. All geometric,
finite-fibre, local-sign, and source-calibration suppliers are internal. -/
theorem actualGauss00_goal :
    KnotHolonomy.ProofContracts20261013.Classical.actualGaussMatrixZ m hm 0 0 = -(m : ℤ) :=
  (actualGauss00_coordinate_eq_rootGauss m hm).trans (rootGauss_coordinate m hm)

end KnotHolonomy.ProofExecution20261018.Task0302.ActualZeroZeroNumericValue
