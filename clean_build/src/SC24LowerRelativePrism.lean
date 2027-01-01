import SC24LowerPrismCochain
import SC24RelativePrism
import SC24LowerRelativeWedge

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
open Set CategoryTheory CategoryTheory.Limits Manifold Convexity
open scoped Simplicial BigOperators Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
open Universal SC20Actual SC22 SC22R1 SC22Deck
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

theorem lowerPairIntegral_boundary_left (l : LowerSplit) (a : SC01.Erel x d n hn l.left)
    (b : SC01.OmegaF x d n hn l.right)
    (s : (filledSmoothBoundaryPair x d n hn).left _⦋l.degree⦌)
    (t : (actualSmoothSingular x d n hn) _⦋l.degree⦌) :
    lowerPairIntegral x d n hn l a.val b
      ((filledSmoothBoundaryPair x d n hn).hom.app _ s) t = 0 := by
  let sf := (filledSmoothBoundaryPair x d n hn).hom.app _ s
  have hz := relative_affineReadback_zero x d n hn l.degree l.left sf.val sf.property a
    (boundary_generator_mem x d n hn l.degree s)
    (pullbackCoefficient x d n hn l.degree l.left sf a.val)
    (simplexCoefficient_smooth x d n hn l.degree l.left sf.val sf.property a.val).continuousOn
    (simplexCoefficient_readback x d n hn l.degree l.left sf.val sf.property a.val)
  have he : EqOn (lowerPairCoefficient x d n hn l.degree l a.val b sf t) 0
      (IF01.coordinateSimplex l.degree) := by
    intro z hsz
    exact (congrArg (fun A => lowerWedge l A (pullbackCoefficient x d n hn l.degree l.right t b z))
      (hz hsz)).trans (lowerWedge_zero_left l _)
  unfold lowerPairIntegral
  rw [coefficientIntegral_congr l.degree _ _ he]
  simp [coefficientIntegral]

theorem lowerCellEvaluation_boundary_left (m : ℕ) (l : LowerSplit)
    (a : SC01.Erel x d n hn l.left) (b : SC01.OmegaF x d n hn l.right)
    (s : (filledSmoothBoundaryPair x d n hn).left _⦋m⦌)
    (c : Universal.Chain) (hc : c ∈ Good m l.degree) :
    lowerCellEvaluation x d n hn m l a.val b
      ((filledSmoothBoundaryPair x d n hn).hom.app _ s) c = 0 := by
  apply good_evaluation_congr m l.degree _ 0 _ c hc
  intro t ht
  rw [lowerCellEvaluation_valid x d n hn m l a.val b _ t ht]
  have he := realizeCell_natural (filledSmoothBoundaryPair x d n hn).hom m l.degree s t ht false
  exact (congrArg (fun z => lowerPairIntegral x d n hn l a.val b z
    (realizeCell (actualSmoothSingular x d n hn) m l.degree
      ((filledSmoothBoundaryPair x d n hn).hom.app _ s) t ht true)) he).trans
    (lowerPairIntegral_boundary_left x d n hn l a b _ _)

theorem lowerPrismCochain_boundary_zero (l : LowerSplit) (a : SC01.Erel x d n hn l.left)
    (b : SC01.OmegaF x d n hn l.right) :
    (SSet.chainComplexMap (filledSmoothBoundaryPair x d n hn).hom rationalCoeff).f l.pred ≫
      lowerPrismCochain x d n hn l a.val b = 0 := by
  apply cochainOfValues_boundary_zero
  intro s
  exact lowerCellEvaluation_boundary_left x d n hn l.pred l a b s (prism l.pred) (lower_prev_prism_good l)

def relativeLowerPrismCochain (l : LowerSplit) (a : SC01.Erel x d n hn l.left)
    (b : SC01.OmegaF x d n hn l.right) :
    RelativeCochain (filledSmoothBoundaryPair x d n hn) l.pred :=
  relativeDesc _ l.pred (lowerPrismCochain x d n hn l a.val b) (lowerPrismCochain_boundary_zero x d n hn l a b)

theorem relativeLowerPrismCochain_forget (l : LowerSplit) (a : SC01.Erel x d n hn l.left)
    (b : SC01.OmegaF x d n hn l.right) :
    relativeForget (filledSmoothBoundaryPair x d n hn) l.pred (relativeLowerPrismCochain x d n hn l a b) =
      lowerPrismCochain x d n hn l a.val b := relativeDesc_forget _ _ _ _

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
