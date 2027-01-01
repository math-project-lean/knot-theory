import P022SelectedLocalComparison
import P023DR04SelectionReadback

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

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P022SelectedCells
open SC20Actual P013Actual P013Local P013SmoothPrism P022SelectedLocal
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledChartedSpace
open SourceCapBranchedCarrier SourceActualCapInteriorModel GC01 SC01 DR01
open DR02OriginalRelativeZeroActualConsumer DR02RelativeWeightedOpenExtension
open DR02ActualDR01LocalSupplier

attribute [local irreducible] rawSelected

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
  (s : Finset (P023DR04Labels.Label x d n hn raw)) (hs : s.Nonempty)

/-- The P013-certified retained selection has the original DR02 open sets
and geometric labels. These are proved equal via the complete original GC12
selector; no choice from AD04's weaker existential is equated definitionally. -/
theorem original_selected_cover :
    (P023Actual.selection x d n hn raw).core.S = (rawSelected x d n hn raw).S ∧
      (P023Actual.selection x d n hn raw).core.labels = (rawSelected x d n hn raw).a := by
  constructor
  · exact (P023Actual.parent_cover x d n hn raw).1.symm.trans (same_S x d n hn raw)
  · exact (P023Actual.parent_cover x d n hn raw).2.symm.trans (same_a x d n hn raw)

/-- The exact P023 selected local datum, transported only along its proved
equality with DR02's original W. Its certificate still contains the original
P013 ordinary/admissible prisms and the proven selected-core identification. -/
def actualCellData (hW : Nonempty (W x d n hn raw s)) :
    P023Actual.AbsoluteData x d n hn (W x d n hn raw s) :=
  Eq.mp (congrArg (P023Actual.AbsoluteData x d n hn)
    (P023DR04.W_readback x d n hn raw s))
    (P023Actual.actualAbsolute x d n hn raw (geometricCenters x d n hn raw s)
      (centers_nonempty x d n hn raw s hs) (centers_in_DR01_cover x d n hn raw s)
      (qualifying_intersection_of_centers_subset x d n hn raw s
        (centers_in_DR01_cover x d n hn raw s) hW))

/-- Absolute equivalence on a nonempty actual DR02 cell. -/
def nonemptyAbsoluteEquiv (hW : Nonempty (W x d n hn raw s)) :
    HomotopyEquiv
      ((P023LocalIntegration.originalPair x d n hn (W x d n hn raw s)).right.chainComplex rationalCoeff)
      ((P023LocalIntegration.originalOrdinaryPair x d n hn (W x d n hn raw s)).right.chainComplex rationalCoeff) :=
  let A := actualCellData x d n hn raw s hs hW
  absoluteEquiv x d n hn (P023OriginalLocalIntegration.openFace x d n hn (W x d n hn raw s))
    (P023OriginalLocalIntegration.inclusion x d n (W x d n hn raw s))
    A.point A.homotopy A.faceLaw A.certificate

/-- Boundary equivalence on exactly the same original cell face. -/
def nonemptyBoundaryEquiv (hW : Nonempty (W x d n hn raw s)) :
    HomotopyEquiv
      ((P023LocalIntegration.originalPair x d n hn (W x d n hn raw s)).left.chainComplex rationalCoeff)
      ((P023LocalIntegration.originalOrdinaryPair x d n hn (W x d n hn raw s)).left.chainComplex rationalCoeff) :=
  let A := actualCellData x d n hn raw s hs hW
  boundaryEquiv x d n hn (P023OriginalLocalIntegration.openFace x d n hn (W x d n hn raw s))
    (P023OriginalLocalIntegration.inclusion x d n (W x d n hn raw s))
    A.point A.homotopy A.faceLaw A.certificate

/-- Relative equivalence uses the literal quotient pair map, without any
extra assumption that the local comparison is a quasi-isomorphism. -/
def nonemptyRelativeEquiv (hW : Nonempty (W x d n hn raw s)) :
    HomotopyEquiv
      ((P023LocalIntegration.originalPair x d n hn (W x d n hn raw s)).chainComplex rationalCoeff)
      ((P023LocalIntegration.originalOrdinaryPair x d n hn (W x d n hn raw s)).chainComplex rationalCoeff) :=
  let A := actualCellData x d n hn raw s hs hW
  relativeEquiv x d n hn (P023OriginalLocalIntegration.openFace x d n hn (W x d n hn raw s))
    (P023OriginalLocalIntegration.inclusion x d n (W x d n hn raw s))
    A.point A.homotopy A.faceLaw A.certificate

include hs in
/-- Every nonempty label set is handled, including geometrically empty
intersections, whose original ordinary and admissible simplicial sets are empty. -/
theorem absolute_quasiIso : QuasiIso
    (SSet.chainComplexMap
      (P023LocalIntegration.originalAdmissibleInclusion x d n hn (W x d n hn raw s)).right rationalCoeff) := by
  classical
  by_cases hW : Nonempty (W x d n hn raw s)
  · exact (nonemptyAbsoluteEquiv x d n hn raw s hs hW).quasiIso_hom
  · letI : IsEmpty (W x d n hn raw s) := not_nonempty_iff.mp hW
    exact (emptyAbsoluteEquiv x d n hn
      (P023OriginalLocalIntegration.openFace x d n hn (W x d n hn raw s))
      (P023OriginalLocalIntegration.inclusion x d n (W x d n hn raw s))).quasiIso_hom

include hs in
theorem boundary_quasiIso : QuasiIso
    (SSet.chainComplexMap
      (P023LocalIntegration.originalAdmissibleInclusion x d n hn (W x d n hn raw s)).left rationalCoeff) := by
  classical
  by_cases hW : Nonempty (W x d n hn raw s)
  · exact (nonemptyBoundaryEquiv x d n hn raw s hs hW).quasiIso_hom
  · letI : IsEmpty (W x d n hn raw s) := not_nonempty_iff.mp hW
    exact (emptyBoundaryEquiv x d n hn
      (P023OriginalLocalIntegration.openFace x d n hn (W x d n hn raw s))
      (P023OriginalLocalIntegration.inclusion x d n (W x d n hn raw s))).quasiIso_hom

include hs in
theorem relative_quasiIso : QuasiIso
    (SSetPair.chainComplexMap
      (P023LocalIntegration.originalAdmissibleInclusion x d n hn (W x d n hn raw s)) rationalCoeff) := by
  classical
  by_cases hW : Nonempty (W x d n hn raw s)
  · exact (nonemptyRelativeEquiv x d n hn raw s hs hW).quasiIso_hom
  · letI : IsEmpty (W x d n hn raw s) := not_nonempty_iff.mp hW
    exact (emptyRelativeEquiv x d n hn
      (P023OriginalLocalIntegration.openFace x d n hn (W x d n hn raw s))
      (P023OriginalLocalIntegration.inclusion x d n (W x d n hn raw s))).quasiIso_hom

/-- Literal existing signed-cell quotient identity retained with the newly
proved local quasi-isomorphism, for downstream DR04 use. -/
theorem quotient_readback :
    SSet.chainComplexMap
      (P023LocalIntegration.originalAdmissibleInclusion x d n hn (W x d n hn raw s)).right rationalCoeff ≫
        (P023LocalIntegration.originalOrdinaryPair x d n hn (W x d n hn raw s)).chainComplexπ rationalCoeff =
      (P023LocalIntegration.originalPair x d n hn (W x d n hn raw s)).chainComplexπ rationalCoeff ≫
        SSetPair.chainComplexMap
          (P023LocalIntegration.originalAdmissibleInclusion x d n hn (W x d n hn raw s)) rationalCoeff :=
  P023LocalIntegration.originalComparison_quotient x d n hn (W x d n hn raw s)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P022SelectedCells
