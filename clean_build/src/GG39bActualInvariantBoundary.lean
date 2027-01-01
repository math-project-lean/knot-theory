import GG39bActualFiniteBoundary
import GG39bActualPositiveDeck
import GG39bOutgoingBoundaryDeckSmooth
import GG39bFiniteChartFamily

/-! The original positive finite actions are used to construct invariant
native-boundary square partitions. The finite orbit union is recorded in the
cover type. All coordinate norms continue to use the unchanged P015 charts. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 2000000
open Set Function Topology Filter
open scoped ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bInvariantBoundary
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG41Original Geometry.GG41Product
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open GG39bFixedGrid GG39bActualDeck GG39bActualBoundary

def incomingCover (n : ℕ) (hn : 0<n) :=
  GG39bFiniteOrbit.data (incomingPositive n) (incomingPositive_smooth n) n hn
    GG39bActualBoundary.incomingCover

def incomingScalar (n : ℕ) (hn : 0<n) (j : IncomingChartIndex) (k : ℤ)
    (p : IncomingCylinder) : ℝ := (incomingCover n hn).scalar j p.1 * translated (k : ℝ) p.2

def incomingGuard (n : ℕ) (hn : 0<n) (j : IncomingChartIndex) (k : ℤ)
    (p : IncomingCylinder) : ℝ :=
  (incomingCover n hn).guard j p.1 * translatedGuard (k : ℝ) p.2

theorem incoming_scalar_invariant (n : ℕ) (hn : 0<n) (j : IncomingChartIndex) (k : ℤ)
    (p : IncomingCylinder) :
    incomingScalar n hn j k (incomingPositive n p.1,p.2) = incomingScalar n hn j k p := by
  change GG39bFiniteOrbit.scalar (incomingPositive n) n GG39bActualBoundary.incomingCover j
    (incomingPositive n p.1) * translated (k : ℝ) p.2 =
    GG39bFiniteOrbit.scalar (incomingPositive n) n GG39bActualBoundary.incomingCover j p.1 *
      translated (k : ℝ) p.2
  rw [GG39bFiniteOrbit.scalar_invariant _ n (incomingPositive_period n hn)]

theorem incoming_guard_invariant (n : ℕ) (hn : 0<n) (j : IncomingChartIndex) (k : ℤ)
    (p : IncomingCylinder) :
    incomingGuard n hn j k (incomingPositive n p.1,p.2) = incomingGuard n hn j k p := by
  change GG39bFiniteOrbit.guard (incomingPositive n) n GG39bActualBoundary.incomingCover j
    (incomingPositive n p.1) * translatedGuard (k : ℝ) p.2 =
    GG39bFiniteOrbit.guard (incomingPositive n) n GG39bActualBoundary.incomingCover j p.1 *
      translatedGuard (k : ℝ) p.2
  rw [GG39bFiniteOrbit.guard_invariant _ n (incomingPositive_period n hn)]

theorem incoming_square_sum (n : ℕ) (hn : 0<n) (p : IncomingCylinder) :
    ∑ j, ∑ k ∈ activeGrid p.2, incomingScalar n hn j k p ^ 2 = 1 := by
  simp only [incomingScalar,mul_pow]
  simp_rw [← Finset.mul_sum,grid_square_sum,mul_one]
  exact (incomingCover n hn).square_sum p.1 (mem_univ _)

def incomingCoordinate (n : ℕ) (hn : 0<n) (ij : IncomingChartIndex × IncomingChartIndex) :
    BoundaryCoord → ℝ :=
  GG39bFiniteChartFamily.coordinate incomingFixedBoundaryChart GG39bActualBoundary.incomingCover
    (incomingCover n hn).scalar ij

theorem incomingCoordinate_compact (n : ℕ) (hn : 0<n)
    (ij : IncomingChartIndex × IncomingChartIndex) :
    HasCompactSupport (incomingCoordinate n hn ij) :=
  GG39bFiniteChartFamily.coordinate_compact _ _ _ ij

theorem incomingCoordinate_smooth (n : ℕ) (hn : 0<n)
    (ij : IncomingChartIndex × IncomingChartIndex) :
    ContDiff ℝ ∞ (incomingCoordinate n hn ij) :=
  GG39bFiniteChartFamily.coordinate_smooth _ _ _ (incomingCover n hn).smooth
    (fun i => (incomingFixedBoundaryChart_native_smooth i).2) ij

def incomingDerivativeBound (n : ℕ) (hn : 0<n) (m : ℕ) : ℝ :=
  chartDerivativeBound (incomingCoordinate n hn) m

theorem incoming_finite_order_bound (n : ℕ) (hn : 0<n) (m k : ℕ) (hk : k≤m)
    (i j : IncomingChartIndex) (a : ℝ) (q : Model)
    (hz : q.1 ∈ (incomingFixedBoundaryChart i).target)
    (hx : (incomingFixedBoundaryChart i).symm q.1 ∈
      tsupport (GG39bActualBoundary.incomingCover.scalar i)) :
    ‖iteratedFDeriv ℝ k (fun z =>
      (incomingCover n hn).scalar j ((incomingFixedBoundaryChart i).symm z.1) *
        translated a z.2) q‖ ≤ incomingDerivativeBound n hn m :=
  GG39bFiniteChartFamily.native_finite_order_bound _ _ _ (incomingCover n hn).smooth
    (fun i => (incomingFixedBoundaryChart_native_smooth i).2) m k hk i j a q hz hx

#print axioms incoming_scalar_invariant
#print axioms incoming_guard_invariant
#print axioms incoming_square_sum
#print axioms incoming_finite_order_bound

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

def outgoingCover :
    letI := outgoingBoundaryChartedSpace x d n hn
    GG39bSquareCover.Data 𝓘(ℝ,BoundaryCoord) (OutgoingBoundary x d n)
      (OutgoingChartIndex x d n hn) univ
      (fun i => GG39bFiniteOrbit.orbitSet (outgoingPositive x d n hn) n
        (outgoingFixedBoundaryChart x d n hn i).source) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  exact GG39bFiniteOrbit.data (outgoingPositive x d n hn) (outgoingPositive_smooth x d n hn)
    n hn (GG39bActualBoundary.outgoingCover x d n hn)

def outgoingScalar (j : OutgoingChartIndex x d n hn) (k : ℤ)
    (p : OutgoingCylinder x d n) : ℝ := by
  letI := outgoingBoundaryChartedSpace x d n hn
  exact (outgoingCover x d n hn).scalar j p.1 * translated (k : ℝ) p.2

def outgoingGuard (j : OutgoingChartIndex x d n hn) (k : ℤ)
    (p : OutgoingCylinder x d n) : ℝ := by
  letI := outgoingBoundaryChartedSpace x d n hn
  exact (outgoingCover x d n hn).guard j p.1 * translatedGuard (k : ℝ) p.2

theorem outgoing_scalar_invariant (j : OutgoingChartIndex x d n hn) (k : ℤ)
    (p : OutgoingCylinder x d n) :
    outgoingScalar x d n hn j k (outgoingPositive x d n hn p.1,p.2) =
      outgoingScalar x d n hn j k p := by
  letI := outgoingBoundaryChartedSpace x d n hn
  change GG39bFiniteOrbit.scalar (outgoingPositive x d n hn) n
    (GG39bActualBoundary.outgoingCover x d n hn) j (outgoingPositive x d n hn p.1) *
      translated (k : ℝ) p.2 =
    GG39bFiniteOrbit.scalar (outgoingPositive x d n hn) n
      (GG39bActualBoundary.outgoingCover x d n hn) j p.1 * translated (k : ℝ) p.2
  rw [GG39bFiniteOrbit.scalar_invariant _ n (outgoingPositive_period x d n hn)]

theorem outgoing_guard_invariant (j : OutgoingChartIndex x d n hn) (k : ℤ)
    (p : OutgoingCylinder x d n) :
    outgoingGuard x d n hn j k (outgoingPositive x d n hn p.1,p.2) =
      outgoingGuard x d n hn j k p := by
  letI := outgoingBoundaryChartedSpace x d n hn
  change GG39bFiniteOrbit.guard (outgoingPositive x d n hn) n
    (GG39bActualBoundary.outgoingCover x d n hn) j (outgoingPositive x d n hn p.1) *
      translatedGuard (k : ℝ) p.2 =
    GG39bFiniteOrbit.guard (outgoingPositive x d n hn) n
      (GG39bActualBoundary.outgoingCover x d n hn) j p.1 * translatedGuard (k : ℝ) p.2
  rw [GG39bFiniteOrbit.guard_invariant _ n (outgoingPositive_period x d n hn)]

theorem outgoing_square_sum (p : OutgoingCylinder x d n) :
    ∑ j, ∑ k ∈ activeGrid p.2, outgoingScalar x d n hn j k p ^ 2 = 1 := by
  letI := outgoingBoundaryChartedSpace x d n hn
  simp only [outgoingScalar,mul_pow]
  simp_rw [← Finset.mul_sum,grid_square_sum,mul_one]
  exact (outgoingCover x d n hn).square_sum p.1 (mem_univ _)

def outgoingCoordinate (ij : OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) :
    BoundaryCoord → ℝ := by
  letI := outgoingBoundaryChartedSpace x d n hn
  exact GG39bFiniteChartFamily.coordinate (outgoingFixedBoundaryChart x d n hn)
    (GG39bActualBoundary.outgoingCover x d n hn) (outgoingCover x d n hn).scalar ij

theorem outgoingCoordinate_compact
    (ij : OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) :
    HasCompactSupport (outgoingCoordinate x d n hn ij) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  letI := GG39bActualBoundary.outgoingCompact x d n hn
  exact GG39bFiniteChartFamily.coordinate_compact _ _ _ ij

theorem outgoingCoordinate_smooth
    (ij : OutgoingChartIndex x d n hn × OutgoingChartIndex x d n hn) :
    ContDiff ℝ ∞ (outgoingCoordinate x d n hn ij) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  letI := GG39bActualBoundary.outgoingCompact x d n hn
  exact GG39bFiniteChartFamily.coordinate_smooth _ _ _ (outgoingCover x d n hn).smooth
    (fun i => (outgoingFixedBoundaryChart_native_smooth x d n hn i).2) ij

def outgoingDerivativeBound (m : ℕ) : ℝ := chartDerivativeBound (outgoingCoordinate x d n hn) m

theorem outgoing_finite_order_bound (m k : ℕ) (hk : k≤m)
    (i j : OutgoingChartIndex x d n hn) (a : ℝ) (q : Model)
    (hz : q.1 ∈ (outgoingFixedBoundaryChart x d n hn i).target)
    (hx : (outgoingFixedBoundaryChart x d n hn i).symm q.1 ∈
      tsupport (GG39bActualBoundary.outgoingBoundaryScalar x d n hn i)) :
    letI := outgoingBoundaryChartedSpace x d n hn
    ‖iteratedFDeriv ℝ k (fun z =>
      (outgoingCover x d n hn).scalar j ((outgoingFixedBoundaryChart x d n hn i).symm z.1) *
        translated a z.2) q‖ ≤ outgoingDerivativeBound x d n hn m := by
  letI := outgoingBoundaryChartedSpace x d n hn
  letI := GG39bActualBoundary.outgoingCompact x d n hn
  exact GG39bFiniteChartFamily.native_finite_order_bound _ _ _ (outgoingCover x d n hn).smooth
    (fun i => (outgoingFixedBoundaryChart_native_smooth x d n hn i).2) m k hk i j a q hz hx

#print axioms outgoing_scalar_invariant
#print axioms outgoing_guard_invariant
#print axioms outgoing_square_sum
#print axioms outgoing_finite_order_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bInvariantBoundary
