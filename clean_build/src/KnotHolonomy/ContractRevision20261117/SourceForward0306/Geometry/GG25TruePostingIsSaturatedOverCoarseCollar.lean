import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25TruePhysicalPostingSaturatedByEveryClock
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25TrueFilledPostingContinuation
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualIncomingAttachment001
open GG25Canonical GP01 GG13 GG22 GG24

open GG17 GG13CoverNative SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeNormalRadial SourceActualCapNativeCoverTransition
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
open SourceActualSeifertCap SourceActualCapCyclicCover SourceActualCapPositiveDeck
open SourceActualCapNormalCharts SourceActualCapLocalNativeTube SourceActualCapContractibleCharts
open ASDNormalConventions
universe u
namespace Geometry.GG25Canonical
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) (hPositive : PositiveNormalConvention S)


open GG14 GG16 GG25Axis ASDSectors
variable (hAb : AbelianBoundary S)

/-- Membership in the shrunk filled posting is exactly membership of the actual coarse collar pair in its coarse image; no fibrewise identification of colour vectors. -/
theorem full_physical_posting_range_is_saturated [NeZero n] (p : Completion.Surface d.disk) (a : axisPlane)
    (P : FullClockedPosting x d n (NeZero.pos n) S p a) {r : ℝ} (le : r≤P.r)
    (w : ActualOutgoingFilledSeam x d n) (q : axisBox a r) (same : (P.F (boxIncl le q)).val.1=w.val.1) :
    w∈range (P.F ∘ boxIncl (a:=a) le) := by
  let v := P.F (boxIncl le q)
  by_cases hz : q.2.val=0
  · have knot := (P.branch (boxIncl le q)).mpr hz
    have branch : v.val.2∈range (capBranchInclusion x d n) := (capBranchedProjection_divisor_iff x d n _).mp (by
      rw [v.property]; exact (collarKnot_divisor x d _).mpr knot)
    exact ⟨q,unique_filled_posting_at_true_branch x d n v w same branch⟩
  · have reg : v.val.1.1∉range d.representative := fun h=>hz ((P.branch (boxIncl le q)).mp h)
    let u : regularInterior x d n := ⟨v,reg⟩
    let z : regularInterior x d n := ⟨w,fun h=>reg (same ▸ h)⟩
    obtain ⟨k,_,ck⟩ := true_seam_whole_overlap_one_residue x d n S.completion (ContinuousMap.const Unit u)
      (ContinuousMap.const Unit z) () (fun _=>same)
    let c : punctBox (a:=a) (R:=r) := (q.1,⟨q.2.val,hz,q.2.property⟩)
    exact ⟨incDiskBox ((origPositive n)^[k] c),(actual_posting_rotated_entire_orbit x d n S p a P le c k).trans (ck ())⟩
#print axioms full_physical_posting_range_is_saturated
end Geometry.GG25Canonical
end KnotHolonomy.ContractRevision20261117.SourceForward0306
