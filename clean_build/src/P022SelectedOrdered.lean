import P022SelectedSupport
import P022SelectedCover
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

open Set Function CategoryTheory CategoryTheory.Limits Opposite Manifold
open scoped Topology ContDiff Manifold Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P022SelectedOrdered
open SC20Actual SC01 DR01 GC01 AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059
open P009Applications P009Relative P022SelectedSupport
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledChartedSpace
open SourceCapBranchedCarrier SourceCapFilledSmoothManifold
open DR02OriginalRelativeZeroActualConsumer DR02RelativeWeightedOpenExtension
open DR02RelativeWeightRestriction DR02ActualRelativeHorizontal

attribute [local irreducible] rawSelected
attribute [local instance] Classical.propDecidable

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)

local notation "Label" => P023DR04Labels.Label x d n hn raw
local notation "P" => rawSelected x d n hn raw
local notation "copy₁" => GC01.inclusion (actualBoundary x d n hn) true

local instance : LinearOrder Label := slotOrder x d n hn raw

theorem quasiIso_homOfLE_congr {Z : SSet.{0}} {A B A' B' : Z.Subcomplex}
    (h : A ≤ B) (h' : A' ≤ B') (eA : A = A') (eB : B = B')
    (hi : QuasiIso (SSet.chainComplexMap (SSet.Subcomplex.homOfLE h') rationalCoeff)) :
    QuasiIso (SSet.chainComplexMap (SSet.Subcomplex.homOfLE h) rationalCoeff) := by
  subst A'
  subst B'
  exact hi

/-- Local hypotheses consumed by the finite P009 total comparison: these are
the literal original actualIntersectionSpecies inclusion maps. -/
theorem actual_intersection_quasiIso {k : ℕ}
    (l : actualOrderedLabels (ι:=Fin (count x d n hn raw)) (k+1)) :
    QuasiIso (SSet.chainComplexMap (SSet.Subcomplex.homOfLE
      (intersectionLE (cover x d n hn raw) (show filledSmoothSingular x d n hn ≤ ⊤ from le_top) l))
        rationalCoeff) := by
  apply quasiIso_homOfLE_congr _
    (supportLE (K:=filledSmoothSingular x d n hn) le_top
      (W x d n hn raw (indexSet x d n hn raw l)))
  · rw [actual_intersection_positive, intersection_readback]
  · rw [actual_intersection_positive, intersection_readback]
  · exact actual_supported_quasiIso x d n hn raw _ (indexSet_nonempty x d n hn raw l)

def boundaryLE : boundarySpecies (subsetSingularInclusion (filledBoundary x d n hn))
    (filledSmoothSingular x d n hn) ≤
      boundarySpecies (subsetSingularInclusion (filledBoundary x d n hn)) ⊤ := by
  dsimp only [boundarySpecies]
  rw [subset_boundary_species_eq, subset_boundary_species_eq]
  exact supportLE le_top _

/-- The boundary absolute rows use the same label opens and the same literal
boundary species, so the original relative quotient is retained downstream. -/
theorem actual_boundary_intersection_quasiIso {k : ℕ}
    (l : actualOrderedLabels (ι:=Fin (count x d n hn raw)) (k+1)) :
    QuasiIso (SSet.chainComplexMap (SSet.Subcomplex.homOfLE
      (intersectionLE (cover x d n hn raw) (boundaryLE x d n hn) l)) rationalCoeff) := by
  apply quasiIso_homOfLE_congr _
    (supportLE (supportLE (K:=filledSmoothSingular x d n hn) le_top
      (filledBoundary x d n hn)) (W x d n hn raw (indexSet x d n hn raw l)))
  · rw [actual_intersection_positive]
    dsimp only [boundarySpecies]
    rw [subset_boundary_species_eq, intersection_readback]
  · rw [actual_intersection_positive]
    dsimp only [boundarySpecies]
    rw [subset_boundary_species_eq, intersection_readback]
  · exact actual_supported_boundary_quasiIso x d n hn raw _ (indexSet_nonempty x d n hn raw l)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P022SelectedOrdered
