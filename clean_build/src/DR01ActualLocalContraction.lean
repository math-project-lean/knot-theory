import DR01ActualBoundaryHomotopy
import DR01LocalContractionCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000

open Set Function Filter Manifold Topology
open scoped ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01

open GC01 GC02 GC03 GC04 GC05 GC06 GC07 GC12
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel
open KnotHolonomy.Dots.SharedGeometry

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

local notation "F" => CapFilledCarrier x d n
local notation "B" => actualBoundary x d n hn
local notation "DM" => ActualAuxiliaryDouble x d n hn
local notation "IF" => modelWithCornersEuclideanHalfSpace 4
local notation "DF" => range (inclusion B true)
local notation "DI" => range (actualInteriorInclusion x d n hn)

/-- Joint smoothness within the actual closed time cylinder, using the
original filled atlas. Keeping this predicate named avoids elaborating the
entire actual atlas again inside each structure projection. -/
def ActualLocalMapSmooth (V : TopologicalSpace.Opens F) (f : ℝ × V → F) : Prop :=
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  ContMDiffOn (𝓘(ℝ, ℝ).prod IF) IF ∞ f (Icc (0 : ℝ) 1 ×ˢ (univ : Set V))

/-- The carrier, face and smoothness predicate are the original SC01 ones.
The constructor in DR01ActualGC12LocalData supplies the same GC12 homotopy. -/
abbrev ActualLocalContraction (V : TopologicalSpace.Opens F) :=
  LocalOpenFaceContraction V B (ActualLocalMapSmooth x d n hn V)

namespace ActualLocalContraction

variable {x d n hn}
variable {V : TopologicalSpace.Opens (CapFilledCarrier x d n)}

theorem ambient_maps (A : ActualLocalContraction x d n hn V) :
    MapsTo A.ambient (Icc (0 : ℝ) 1 ×ˢ (univ : Set V)) V := by
  intro q hq
  let t : unitInterval := ⟨q.1, hq.1⟩
  rw [A.ambient_agrees (t, q.2)]
  exact (A.homotopy (t, q.2)).property

theorem ambient_face (A : ActualLocalContraction x d n hn V) :
    MapsTo (fun q : ℝ × actualOpenBoundary x d n hn V =>
        A.ambient (q.1, localBoundaryInclusion x d n hn V q.2))
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set (actualOpenBoundary x d n hn V))) B := by
  intro q hq
  let t : unitInterval := ⟨q.1, hq.1⟩
  change A.ambient (q.1, localBoundaryInclusion x d n hn V q.2) ∈ B
  rw [A.ambient_agrees (t, localBoundaryInclusion x d n hn V q.2)]
  exact A.preserves_boundary (t, localBoundaryInclusion x d n hn V q.2) q.2.val.property

/-- A total map whose restriction to the closed cylinder is exactly GC12's
homotopy transported into the original open filled manifold. -/
def map (A : ActualLocalContraction x d n hn V) : ℝ × V → V :=
  openLift V A.ambient A.point

theorem map_agrees (A : ActualLocalContraction x d n hn V)
    (q : unitInterval × V) : A.map (q.1.val, q.2) = A.homotopy q := by
  apply Subtype.ext
  rw [map, openLift_val V A.ambient A.point _
    (A.ambient_maps ⟨q.1.property, mem_univ _⟩)]
  exact A.ambient_agrees q

theorem map_smooth (A : ActualLocalContraction x d n hn V) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    ContMDiffOn (𝓘(ℝ, ℝ).prod IF) IF ∞ A.map
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set V)) := by
  let := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  exact openLift_contMDiffOn IF (𝓘(ℝ, ℝ).prod IF) V A.ambient A.point
    (Icc (0 : ℝ) 1 ×ˢ (univ : Set V)) A.ambient_maps A.ambient_smooth

theorem map_zero (A : ActualLocalContraction x d n hn V) (p : V) :
    A.map (0, p) = p :=
  (A.map_agrees (0, p)).trans (A.homotopy.map_zero_left p)

theorem map_one (A : ActualLocalContraction x d n hn V) (p : V) :
    A.map (1, p) = A.point :=
  (A.map_agrees (1, p)).trans (A.homotopy.map_one_left p)

end ActualLocalContraction


#print axioms ActualLocalContraction.map_smooth
#print axioms ActualLocalContraction.map_zero
#print axioms ActualLocalContraction.map_one

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01
