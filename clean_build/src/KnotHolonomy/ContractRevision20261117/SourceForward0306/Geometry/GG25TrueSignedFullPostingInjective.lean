import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25GenuineSignedFullChartData
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualFullChartShrinkToFlatBox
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

include hS hAb in
theorem actual_filled_posting_locally_injective [NeZero n] (p : Completion.Surface d.disk) (a : axisPlane)
    (ha : a.val∈actualStrictTail S p) (P : FullClockedPosting x d n (NeZero.pos n) S p a) :
    ∃ r : ℝ,0<r ∧ ∃ le : r≤P.r,Injective (P.F ∘ boxIncl (a:=a) le) := by
  obtain ⟨r,hr,le,fit⟩ := shrink_actual_full_flat_box x d n S hS hAb p a ha P.r P.hr
  refine ⟨r,hr,le,?_⟩; intro q w he
  let C := (S.atlas.charts p).chart
  have eq : P.F (boxIncl le q)=P.F (boxIncl le w) := he
  have bb : q.2.val=0 ↔ w.2.val=0 := by
    have h := (P.branch (boxIncl le q)).symm.trans ((congrArg (fun z : ActualOutgoingFilledSeam x d n=>z.val.1.1∈range d.representative) eq).to_iff.trans (P.branch (boxIncl le w)))
    exact h
  by_cases zq : q.2.val=0
  · have zw := bb.mp zq
    have n0 (y : axisBox a r) (hy : y.2.val=0) := normalUniformizingCoordinates_eq_self_of_axis n (boxPost y) ((join_normproj (y.1.val,y.2.val)).trans hy)
    have e : uniformizingMap S.completion n C (boxPost q)=uniformizingMap S.completion n C (boxPost w) :=
      (P.physical (boxIncl le q)).symm.trans ((congrArg (fun z : ActualOutgoingFilledSeam x d n=>originalCollarAmbient x d S.completion true z.val.1) eq).trans (P.physical (boxIncl le w)))
    have eu := C.chart.injOn (fit q).2.1 (fit w).2.1 e
    have full := (n0 q zq).symm.trans (eu.trans (n0 w zw))
    have pair : (q.1.val,q.2.val)=(w.1.val,w.2.val) := (boxSplit_join _).symm.trans ((congrArg boxSplit full).trans (boxSplit_join _))
    exact Prod.ext (Subtype.ext (congrArg Prod.fst pair)) (Subtype.ext (congrArg Prod.snd pair))
  · have zw : w.2.val≠0 := fun h=>zq (bb.mpr h)
    let u : punctBox (a:=a) (R:=r) := (q.1,⟨q.2.val,zq,q.2.property⟩)
    let v : punctBox (a:=a) (R:=r) := (w.1,⟨w.2.val,zw,w.2.property⟩)
    have E := (P.agrees (punctResize le u)).symm.trans (eq.trans (P.agrees (punctResize le v)))
    have pp := P.H.injective (Subtype.ext E)
    exact Prod.ext (Subtype.ext (congrArg (fun z : punctBox (a:=a) (R:=P.R)=>z.1.val) pp)) (Subtype.ext (congrArg (fun z : punctBox (a:=a) (R:=P.R)=>z.2.val) pp))
#print axioms actual_filled_posting_locally_injective
end Geometry.GG25Canonical
end KnotHolonomy.ContractRevision20261117.SourceForward0306
