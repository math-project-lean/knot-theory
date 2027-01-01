import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22NativeArcReplacement
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22LoopData
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22AxisData
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22FilledData
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapPositiveMeridian
open SourceActualCapCyclicCover SourceCapCyclicMonodromy SourceActualCapPositiveDeck
open SourceActualCapNormalCharts SourceActualCapCyclicFibers
open SourceActualCapContractibleCharts SourceActualCapLocalNativeTube
open SourceCapBranchedCarrier SourceCapBranchedTopology
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Topology.CircleFundamentalGroup
open Geometry.GG20 Geometry.GG22

/-- Same fixed GG22 contract, in three bounded original-map packets. -/
structure GG22Data (x : TargetSpectralPoint) (d : SourceWorkingDisk x) where
  loops : GG22LoopData x d
  axis : GG22AxisData x d
  filled : GG22FilledData x d
  native_arc : ∃ h, h=actualNativePuncturedArc x d

def GG22Data.ofOriginal (x : TargetSpectralPoint) (d : SourceWorkingDisk x) : GG22Data x d :=
  ⟨GG22LoopData.ofOriginal x d,GG22AxisData.ofOriginal x d,GG22FilledData.ofOriginal x d,⟨actualNativePuncturedArc x d,rfl⟩⟩

theorem GG22Data.verified_projectedBoundaryLinking_multiple
    {x : TargetSpectralPoint} {d : SourceWorkingDisk x} (D : GG22Data x d)
    (n : ℕ) (a : ActualBoundaryCover x d n) (gamma : Path a a) :
    ∃ k : ℤ, projectedBoundaryLinking x d n a gamma=(n:ℤ)*k :=
  D.loops.verified_projectedBoundaryLinking_multiple n a gamma

/-- Retrieve the exact original filling supplied by the proof packet. -/
noncomputable def GG22Data.axisFilling {x : TargetSpectralPoint} {d : SourceWorkingDisk x}
    (D : GG22Data x d) : GG22AxisFillingFamily x d :=
  Classical.choose D.axis.original_axis_filling

theorem GG22Data.axisFilling_actual {x : TargetSpectralPoint} {d : SourceWorkingDisk x}
    (D : GG22Data x d) : D.axisFilling=actualNativeAxisFilling x d :=
  Classical.choose_spec D.axis.original_axis_filling

noncomputable def GG22Data.normalLoopFilling {x : TargetSpectralPoint} {d : SourceWorkingDisk x}
    (D : GG22Data x d) : GG22NormalLoopFillingFamily x d :=
  Classical.choose D.axis.original_loop_filling

theorem GG22Data.normalLoopFilling_actual {x : TargetSpectralPoint} {d : SourceWorkingDisk x}
    (D : GG22Data x d) : D.normalLoopFilling=actualNativeNormalLoopFilling x d :=
  Classical.choose_spec D.axis.original_loop_filling

noncomputable def GG22Data.filledBoundaryHomeomorph
    {x : TargetSpectralPoint} {d : SourceWorkingDisk x} (D : GG22Data x d) (n : ℕ) :
    ActualBoundaryCover x d n ≃ₜ ActualFilledPuncturedBoundary x d n :=
  (Classical.choose D.filled.original_homeomorph) n

theorem GG22Data.filledBoundaryHomeomorph_actual
    {x : TargetSpectralPoint} {d : SourceWorkingDisk x} (D : GG22Data x d) (n : ℕ) :
    D.filledBoundaryHomeomorph n=actualFilledBoundaryHomeomorph x d n :=
  congrFun (Classical.choose_spec D.filled.original_homeomorph) n

end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG22Data.ofOriginal

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG22Data.axisFilling_actual
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG22Data.normalLoopFilling_actual

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG22Data.filledBoundaryHomeomorph_actual
