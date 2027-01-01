import GG39bNativeWeights
import P026OriginalContext

/-! The actual GC10 compact native partition on the literal SAME selected
D7. Its projections and native domains are exactly the retained originals;
the square and guard normalization changes only scalar weights. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 2000000
open Set Function Filter Topology
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bNativeCore
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open GG39bNativeWeights
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (D7 : GG07Data x d n S hn)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

def weights : Native1087Data x d n S hn D7 :=
  Classical.choice (native1087_canonical x d n S hn D7)

def index : Type := (weights x d n S hn D7).labels
instance index_fintype : Fintype (index x d n S hn D7) :=
  inferInstanceAs (Fintype (weights x d n S hn D7).labels)

def weightData : WeightData
    (fun j => ((actual1085Atlas x d n S hn D7).chart j).projection)
    (fun j => ((actual1085Atlas x d n S hn D7).chart j).domain)
    (fun i : index x d n S hn D7 =>
      (D7.charts.chart ((weights x d n S hn D7).index i)).projection ''
        (D7.charts.chart ((weights x d n S hn D7).index i)).domain) where
  weight i := (weights x d n S hn D7).weight i.val
  continuous := (weights x d n S hn D7).continuous
  nonnegative := (weights x d n S hn D7).nonnegative
  sum_one y := by
    exact (Finset.sum_coe_sort (weights x d n S hn D7).labels (fun q => (weights x d n S hn D7).weight q y)).trans
      ((weights x d n S hn D7).unity y (mem_univ y))
  smooth := (weights x d n S hn D7).smooth
  support := (weights x d n S hn D7).subordinate

def scalar (i : index x d n S hn D7) : ActualTwoCapAttachment x d S.completion → ℝ :=
  GG39bNativeWeights.scalar (weightData x d n S hn D7) i
def guard (i : index x d n S hn D7) : ActualTwoCapAttachment x d S.completion → ℝ :=
  GG39bNativeWeights.guard (weightData x d n S hn D7) i

theorem square_sum (y : ActualTwoCapAttachment x d S.completion) :
    ∑ i,scalar x d n S hn D7 i y^2=1 := GG39bNativeWeights.square_sum _ y
theorem guard_one_nhds (i : index x d n S hn D7) :
    ∀ᶠ y in 𝓝ˢ (tsupport (scalar x d n S hn D7 i)),guard x d n S hn D7 i y=1 :=
  GG39bNativeWeights.guard_one_nhds _ i

theorem native_scalar_smooth (i : index x d n S hn D7) (j : D7.native.Chart) :
    ContDiffOn ℝ ∞ (scalar x d n S hn D7 i ∘ D7.native.projection j) (D7.native.domain j) := by
  have h := GG39bNativeWeights.scalar_smooth (weightData x d n S hn D7) i j
  change ContDiffOn ℝ ∞ (scalar x d n S hn D7 i ∘
    ((actual1085Atlas x d n S hn D7).chart j).projection)
    ((actual1085Atlas x d n S hn D7).chart j).domain at h
  rw [(native1087_actual_projection x d n S hn D7 j).1,
    (native1087_actual_projection x d n S hn D7 j).2] at h
  exact h

theorem native_guard_smooth (i : index x d n S hn D7) (j : D7.native.Chart) :
    ContDiffOn ℝ ∞ (guard x d n S hn D7 i ∘ D7.native.projection j) (D7.native.domain j) := by
  have h := GG39bNativeWeights.guard_smooth (weightData x d n S hn D7) i j
  change ContDiffOn ℝ ∞ (guard x d n S hn D7 i ∘
    ((actual1085Atlas x d n S hn D7).chart j).projection)
    ((actual1085Atlas x d n S hn D7).chart j).domain at h
  rw [(native1087_actual_projection x d n S hn D7 j).1,
    (native1087_actual_projection x d n S hn D7 j).2] at h
  exact h

theorem native_scalar_deck (i : index x d n S hn D7) (j : Fin D7.charts.finite.size)
    (g : ZMod ((actual1085Atlas x d n S hn D7).chart j).order)
    (z : E4) (hz : z∈((actual1085Atlas x d n S hn D7).chart j).domain) :
    scalar x d n S hn D7 i (((actual1085Atlas x d n S hn D7).chart j).projection
      (((actual1085Atlas x d n S hn D7).chart j).deck g z))=
    scalar x d n S hn D7 i (((actual1085Atlas x d n S hn D7).chart j).projection z) :=
  congrArg (scalar x d n S hn D7 i)
    (((actual1085Atlas x d n S hn D7).chart j).deck_projection g z hz)

#print axioms weightData
#print axioms native_scalar_smooth
#print axioms native_scalar_deck
#check GC10Primitive1085.construct
#check GC10Primitive1085.all_chart_seed
#check GC10Primitive1085.positive_seed
#check GC10Primitive1085.section_extension
#check GC10Primitive1085.orbit_bump
#check GC10Primitive1085.cross_germ
#check GC10Primitive1085.coarse_continuous
#check GC10Primitive1085.descend_readback
#check GC10Primitive1085.descend_outside
#check GC10Primitive1085.average_compact_support
#check actual1085_orbit_seed
#print Native1087Data
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bNativeCore
