import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41
import GG39bNativeChartClosure

/-! The fixed finite boundary charts are precisely P015's original native
charts. Both genuine square partitions are constructed here on those actual
compact boundaries; neither partition is an additional hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open Set Function Topology Filter
open scoped ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bActualBoundary
open Geometry Geometry.GG41Original Geometry.GG41Product
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open GG39bFixedGrid GG39bSquareCover GG39bNativeClosure

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

local instance p037BoundaryCapT2 : T2Space (CapFilledCarrier x d n) :=
  SourceCapFilledHausdorff.capFilled_t2Space x d n
local instance p037OldBoundaryCompact : CompactSpace (GC01.actualBoundary x d n hn) :=
  isCompact_iff_compactSpace.mp (GC01.actualBoundary_compact x d n hn)
def outgoingCover :
    letI := outgoingBoundaryChartedSpace x d n hn
    GG39bSquareCover.Data 𝓘(ℝ,BoundaryCoord) (OutgoingBoundary x d n)
    (OutgoingChartIndex x d n hn) univ (fun i => (outgoingFixedBoundaryChart x d n hn i).source) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  letI := outgoingBoundary_smoothAtlas x d n hn
  letI : T2Space (OutgoingBoundary x d n) := (outgoingBoundaryHomeomorph x d n hn).t2Space
  letI : CompactSpace (OutgoingBoundary x d n) := (outgoingBoundaryHomeomorph x d n hn).compactSpace
  apply Classical.choice
  apply GG39bSquareCover.exists_data isClosed_univ
    (fun i => (outgoingFixedBoundaryChart x d n hn i).source)
    (fun i => (outgoingFixedBoundaryChart x d n hn i).open_source)
  intro y _
  obtain ⟨i,hi⟩ := outgoingFixedBoundaryChart_cover x d n hn y
  exact mem_iUnion.mpr ⟨i,hi⟩

def incomingCover : GG39bSquareCover.Data (𝓡 3) IncomingBoundary IncomingChartIndex univ
    (fun i => (incomingFixedBoundaryChart i).source) := by
  apply Classical.choice
  apply GG39bSquareCover.exists_data isClosed_univ
    (fun i => (incomingFixedBoundaryChart i).source)
    (fun i => (incomingFixedBoundaryChart i).open_source)
  intro y _
  obtain ⟨i,hi⟩ := incomingFixedBoundaryChart_cover y
  exact mem_iUnion.mpr ⟨i,hi⟩

def outgoingCompact : CompactSpace (OutgoingBoundary x d n) :=
  (outgoingBoundaryHomeomorph x d n hn).compactSpace

def outgoingBoundaryScalar (i : OutgoingChartIndex x d n hn) : OutgoingBoundary x d n → ℝ := by
  letI := outgoingBoundaryChartedSpace x d n hn
  exact (outgoingCover x d n hn).scalar i

def outgoingCoordinate (i : OutgoingChartIndex x d n hn) : BoundaryCoord → ℝ := by
  letI := outgoingBoundaryChartedSpace x d n hn
  exact coordinate (outgoingFixedBoundaryChart x d n hn i) ((outgoingCover x d n hn).scalar i)

def incomingCoordinate (i : IncomingChartIndex) : BoundaryCoord → ℝ :=
  coordinate (incomingFixedBoundaryChart i) (incomingCover.scalar i)

theorem outgoingCoordinate_compact (i : OutgoingChartIndex x d n hn) :
    HasCompactSupport (outgoingCoordinate x d n hn i) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  letI : CompactSpace (OutgoingBoundary x d n) := (outgoingBoundaryHomeomorph x d n hn).compactSpace
  exact coordinate_compact _ _ (HasCompactSupport.of_compactSpace _)
    ((outgoingCover x d n hn).support_subordinate i)

theorem incomingCoordinate_compact (i : IncomingChartIndex) :
    HasCompactSupport (incomingCoordinate i) :=
  coordinate_compact _ _ (HasCompactSupport.of_compactSpace _)
    (incomingCover.support_subordinate i)

theorem outgoingCoordinate_smooth (i : OutgoingChartIndex x d n hn) :
    ContDiff ℝ ∞ (outgoingCoordinate x d n hn i) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  letI := outgoingBoundary_smoothAtlas x d n hn
  letI : CompactSpace (OutgoingBoundary x d n) := (outgoingBoundaryHomeomorph x d n hn).compactSpace
  exact coordinate_smooth _ _ (HasCompactSupport.of_compactSpace _)
    ((outgoingCover x d n hn).support_subordinate i) ((outgoingCover x d n hn).smooth i)
    (outgoingFixedBoundaryChart_native_smooth x d n hn i).2

theorem incomingCoordinate_smooth (i : IncomingChartIndex) :
    ContDiff ℝ ∞ (incomingCoordinate i) :=
  coordinate_smooth _ _ (HasCompactSupport.of_compactSpace _)
    (incomingCover.support_subordinate i) (incomingCover.smooth i)
    (incomingFixedBoundaryChart_native_smooth i).2

/-- Actual cylinder scalars use the unchanged native boundary point and raw clock. -/
def outgoingScalar (i : OutgoingChartIndex x d n hn) (k : ℤ)
    (p : OutgoingCylinder x d n) : ℝ := by
  letI := outgoingBoundaryChartedSpace x d n hn
  exact (outgoingCover x d n hn).scalar i p.1 * translated (k : ℝ) p.2

def incomingScalar (i : IncomingChartIndex) (k : ℤ) (p : IncomingCylinder) : ℝ :=
  incomingCover.scalar i p.1 * translated (k : ℝ) p.2

theorem outgoing_square_sum (p : OutgoingCylinder x d n) :
    ∑ i, ∑ k ∈ activeGrid p.2, outgoingScalar x d n hn i k p ^ 2 = 1 := by
  letI := outgoingBoundaryChartedSpace x d n hn
  simp only [outgoingScalar, mul_pow]
  simp_rw [← Finset.mul_sum, grid_square_sum, mul_one]
  exact (outgoingCover x d n hn).square_sum p.1 (mem_univ _)

theorem incoming_square_sum (p : IncomingCylinder) :
    ∑ i, ∑ k ∈ activeGrid p.2, incomingScalar i k p ^ 2 = 1 := by
  simp only [incomingScalar, mul_pow]
  simp_rw [← Finset.mul_sum, grid_square_sum, mul_one]
  exact incomingCover.square_sum p.1 (mem_univ _)

def outgoingDerivativeBound (m : ℕ) : ℝ :=
  chartDerivativeBound (outgoingCoordinate x d n hn) m

def incomingDerivativeBound (m : ℕ) : ℝ :=
  chartDerivativeBound incomingCoordinate m

theorem outgoing_finite_order_bound (m k : ℕ) (hk : k ≤ m)
    (i : OutgoingChartIndex x d n hn) (a : ℝ) (q : Model) :
    ‖iteratedFDeriv ℝ k (chartTranslated (outgoingCoordinate x d n hn i) a) q‖ ≤
      outgoingDerivativeBound x d n hn m :=
  chartTranslated_derivative_bound (outgoingCoordinate x d n hn)
    (outgoingCoordinate_compact x d n hn) (outgoingCoordinate_smooth x d n hn) m k hk i a q

theorem incoming_finite_order_bound (m k : ℕ) (hk : k ≤ m)
    (i : IncomingChartIndex) (a : ℝ) (q : Model) :
    ‖iteratedFDeriv ℝ k (chartTranslated (incomingCoordinate i) a) q‖ ≤ incomingDerivativeBound m :=
  chartTranslated_derivative_bound incomingCoordinate incomingCoordinate_compact
    incomingCoordinate_smooth m k hk i a q

#print axioms outgoingCover
#print axioms incomingCover
#print axioms outgoing_square_sum
#print axioms incoming_square_sum
#print axioms outgoing_finite_order_bound
#print axioms incoming_finite_order_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bActualBoundary
