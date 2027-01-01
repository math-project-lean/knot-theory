import DG061025ClosedDiagonalV2
import DG061025ActualReceiverV3
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG06Reentry1025
open DG04Reentry1025
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.FullContracts20261013.Completion
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open Geometry.GP02 Geometry.GP03 GC01 PD06 PD05 GC02
attribute [local instance] quotientTopology
/-- Original Sigma diagonal, closed remaining base support and true projection.
The sole new row consumed is canonical DG04.actual, not a new Thom supplier. -/
theorem sigma_normal_support (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (G : Geometry d.disk) (Z : Set (OriginalSigma x d G)) (hZ : IsClosed Z) :
    ClosedDiagonalTest SC20.actual PD01Data.actual PD02Data.actual
      (TopCat.of (OriginalSigma x d G)) Z 2 := by
  let := originalSigmaHausdorff x d G
  exact closed_diagonal_test SC20.actual PD01Data.actual PD02Data.actual DG04Data.actual
    (TopCat.of (OriginalSigma x d G)) Z hZ 2 (Or.inl rfl)
/-- Original four-dimensional double's normal diagonal with the same support projection. -/
theorem double_normal_support (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n) (Z : Set (ActualAuxiliaryDouble x d n hn)) (hZ : IsClosed Z) :
    ClosedDiagonalTest SC20.actual PD01Data.actual PD02Data.actual
      (TopCat.of (ActualAuxiliaryDouble x d n hn)) Z 4 := by
  let := actualBoundaryChartedSpace x d n hn
  let := censusCapT2 (actualGC01Data x d n hn)
  exact closed_diagonal_test SC20.actual PD01Data.actual PD02Data.actual DG04Data.actual
    (TopCat.of (ActualAuxiliaryDouble x d n hn)) Z hZ 4 (Or.inr rfl)
#print axioms sigma_normal_support
#print axioms double_normal_support
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG06Reentry1025
