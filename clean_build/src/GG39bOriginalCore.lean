import GG39bCoreTailJoin
import GG39bActualInvariantBoundary

/-! The actual original noncompact A, including its surface, has its own
compact core. This construction uses the original completion's manifold and
proper attached clock, never compactness of the punctured complement and
never the compact capped theta as a replacement for all of A. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 2000000
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bOriginalCore
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110 SourceActualCompletionCompactSublevel001
open Geometry Geometry.GG41Original Geometry.GG41Product GG39bCoreJoin

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)


def height : Completion.Ambient d.disk → ℝ := actualAttachedTime d.disk

theorem height_continuous : Continuous (height x d) := actualAttachedTime_continuous d.disk

theorem height_sublevel_compact (r : ℝ) : IsCompact ((height x d) ⁻¹' Iic r) := by
  apply (actualAttachedTime_sublevel_isCompact d.disk (max r 0) (le_max_right _ _)).of_isClosed_subset
    (isClosed_Iic.preimage (height_continuous x d))
  intro a ha
  exact (show height x d a ≤ r from ha).trans (le_max_left _ _)

def originalEnds : Set (Completion.Ambient d.disk) :=
  ⋃ side : Bool, (actualEndOpen S.completion side : Set (Completion.Ambient d.disk))

theorem originalEnds_open : IsOpen (originalEnds x d n S) :=
  isOpen_iUnion (fun side => (actualEndOpen S.completion side).isOpen)

theorem originalEnds_far : (height x d) ⁻¹' Ioi (2 : ℝ) ⊆ originalEnds x d n S := by
  intro a ha
  have h : 1 < actualAttachedTime d.disk a := by
    change 2 < actualAttachedTime d.disk a at ha
    linarith
  exact mem_iUnion.mpr (Geometry.GG13StrictEndLocation.actualAttachedTime_gt_one_mem_end S.completion a h)

/-- Finite native ordinary chart domains are selected from the compact core of
this original A; the remaining open set is exactly its two genuine ends. -/
def data : letI := S.completion.ambientCharts
    FiniteCoreData (I := 𝓘(ℝ,E4)) (chartAt E4 : Completion.Ambient d.disk → _)
      (height x d) 2 (originalEnds x d n S) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  letI := S.completion.ambientSecondCountable
  letI := ChartedSpace.locallyCompactSpace E4 (Completion.Ambient d.disk)
  exact finiteCoreData (chartAt E4) (fun a => ⟨a,mem_chart_source E4 a⟩)
    (height x d) (height_continuous x d) (height_sublevel_compact x d) 2
    (originalEnds x d n S) (originalEnds_open x d n S) (originalEnds_far x d n S)

def indices : Finset (Completion.Ambient d.disk) := by
  letI := S.completion.ambientCharts
  exact (data x d n S).indices

def coreScalar (i : indices x d n S) (a : Completion.Ambient d.disk) : ℝ := by
  letI := S.completion.ambientCharts
  exact (data x d n S).partition.scalar (some i) a

def coreGuard (i : indices x d n S) (a : Completion.Ambient d.disk) : ℝ := by
  letI := S.completion.ambientCharts
  exact (data x d n S).partition.guard (some i) a

def tailScalar (a : Completion.Ambient d.disk) : ℝ := by
  letI := S.completion.ambientCharts
  exact (data x d n S).partition.scalar none a

def tailGuard (a : Completion.Ambient d.disk) : ℝ := by
  letI := S.completion.ambientCharts
  exact (data x d n S).partition.guard none a

theorem scalar_compact (i : indices x d n S) :
    HasCompactSupport (coreScalar x d n S i) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  letI := S.completion.ambientSecondCountable
  letI := ChartedSpace.locallyCompactSpace E4 (Completion.Ambient d.disk)
  exact GG39bCoreJoin.core_compact (data x d n S) (height_sublevel_compact x d) i

theorem guard_compact (i : indices x d n S) :
    HasCompactSupport (coreGuard x d n S i) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  letI := S.completion.ambientSecondCountable
  letI := ChartedSpace.locallyCompactSpace E4 (Completion.Ambient d.disk)
  exact GG39bCoreJoin.core_guard_compact (data x d n S) (height_sublevel_compact x d) i

theorem square_sum (a : Completion.Ambient d.disk) :
    tailScalar x d n S a ^ 2+∑ i,coreScalar x d n S i a ^ 2=1 := by
  letI := S.completion.ambientCharts
  simpa only [Fintype.sum_option,tailScalar,coreScalar,indices] using (data x d n S).partition.square_sum a (mem_univ _)

theorem tail_one_far (a : Completion.Ambient d.disk) (ha : 3≤height x d a) :
    tailScalar x d n S a=1 := by
  letI := S.completion.ambientCharts
  have hz : ∀ i : indices x d n S, coreScalar x d n S i a=0 := by
    intro i
    apply image_eq_zero_of_notMem_tsupport
    intro hi
    have hh := ((data x d n S).partition.support_subordinate (some i) hi).2
    change height x d a < 2+1 at hh
    linarith
  have hsum := square_sum x d n S a
  simp only [hz,zero_pow (by decide : 2≠0),Finset.sum_const_zero,add_zero] at hsum
  have hnonneg := (data x d n S).partition.nonnegative none a
  change 0≤tailScalar x d n S a at hnonneg
  nlinarith

#print axioms data
#print axioms scalar_compact
#print axioms square_sum
#print axioms tail_one_far
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bOriginalCore
