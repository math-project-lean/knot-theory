import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25TrueFilledPostingContinuation
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25SingleCapResidueOnWholeOverlap
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01Data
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



open SourceCapLocalNativeLift
include S in
theorem two_full_native_postings_match_by_one_clock [NeZero n] {a : axisPlane} {r : ℝ} (hr : 0<r)
    (X Y : C(axisBox a r,ActualOutgoingFilledSeam x d n))
    (phys : ∀ q,(X q).val.1=(Y q).val.1)
    (knot : ∀ q,(X q).val.1.1∈range d.representative ↔ q.2.val=0) :
    ∃ k : ℕ,k<n ∧ ∀ q,(actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n))^[k] (X q)=Y q := by
  let A (z : punctBox (a:=a) (R:=r)) : regularInterior x d n :=
    ⟨X (incDiskBox z),fun h=>z.2.property.1 ((knot _).mp h)⟩
  let B (z : punctBox (a:=a) (R:=r)) : regularInterior x d n := ⟨Y (incDiskBox z),by
    intro h; exact z.2.property.1 ((knot _).mp (by rwa [phys]))⟩
  have ci : Continuous (incDiskBox (a:=a) (R:=r)) := continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  let z := polarPoint (r/2,0)
  have nz : ‖z‖=r/2 := by rw [show z=polarPoint (r/2,0) from rfl,polarPoint_norm,abs_of_pos (half_pos hr)]
  let w : punctBox (a:=a) (R:=r) := (⟨a,Metric.mem_ball_self hr⟩,⟨z,norm_pos_iff.mp (nz ▸ half_pos hr),nz ▸ half_lt_self hr⟩)
  letI : PreconnectedSpace (Metric.ball a r) := isPreconnected_iff_preconnectedSpace.mp (convex_ball a r).isPreconnected
  letI := nativeDisk_pathConnected w.2
  obtain ⟨k,kn,all⟩ := true_seam_whole_overlap_one_residue x d n S.completion
    ⟨A,(X.continuous.comp ci).subtype_mk _⟩ ⟨B,(Y.continuous.comp ci).subtype_mk _⟩ w (fun q=>phys (incDiskBox q))
  refine ⟨k,kn,true_filled_overlap_extends_deck x d n (NeZero.pos n) X Y k phys ?_⟩
  intro q reg
  have no0 : q.2.val≠0 := by
    intro h
    apply reg
    apply (capBranchedProjection_divisor_iff x d n _).mp
    rw [(X q).property]; exact (collarKnot_divisor x d _).mpr ((knot q).mpr h)
  exact all (q.1,⟨q.2.val,no0,q.2.property⟩)
#print axioms two_full_native_postings_match_by_one_clock
end Geometry.GG25Canonical
end KnotHolonomy.ContractRevision20261117.SourceForward0306
