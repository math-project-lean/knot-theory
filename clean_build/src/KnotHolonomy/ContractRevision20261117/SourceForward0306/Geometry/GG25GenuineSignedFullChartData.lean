import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ExactFullExtensionOfPrescribedPosting
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25PrescribedGG24SignedClockWitness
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



structure FullClockedPosting (p : Completion.Surface d.disk) (a : axisPlane) where
  R : ℝ
  hR : 0<R
  openRange : Set (ActualOutgoingFilledSeam x d n)
  isOpen_range : IsOpen openRange
  H : punctBox (a:=a) (R:=R) ≃ₜ openRange
  lift : C(punctBox (a:=a) (R:=R),ActualOutgoingLiftedEnd x d S.completion n)
  lift_read : ∀ q,(lift q).val.2.val.val=uniformizingMap S.completion n (S.atlas.charts p).chart (origPunctPos q)
  off_axis : ∀ q : punctBox (a:=a) (R:=R),origPunctPos q∈OffAxisSource n (S.atlas.charts p).chart
  regular : ∀ q, ∃ b : regularInterior x d n,b.val=(H q).val ∧ actualGG24FromRegularSeam x d n S.completion b=lift q
  clock : ∀ q,(H (origPositive n q)).val.val.2=actualFullCapPositiveDeckHomeomorph x d n hn (H q).val.val.2
  r : ℝ
  hr : 0<r
  le : r≤R
  F : C(axisBox a r,ActualOutgoingFilledSeam x d n)
  agrees : ∀ q,F (incDiskBox q)=(H (punctResize le q)).val
  physical : ∀ q,originalCollarAmbient x d S.completion true (F q).val.1=uniformizingMap S.completion n (S.atlas.charts p).chart (boxPost q)
  branch : ∀ q,(F q).val.1.1∈range d.representative ↔ q.2.val=0
include hS hPositive in
theorem actual_full_clocked_posting [NeZero n] (p : Completion.Surface d.disk) (a : axisPlane)
    (ha : a.val∈(S.atlas.charts p).chart.chart.source)
    (hp : (S.atlas.charts p).chart.chart a.val∈range (originalCollarAmbient x d S.completion true)) :
    Nonempty (FullClockedPosting x d n (NeZero.pos n) S p a) := by
  obtain ⟨R,rp,U,ou,H,L,h⟩ := prescribed_GG24_clocked_posting x d n (NeZero.pos n) S hS hPositive p a ha hp
  have rg (q) := (h q).2.2.2.2
  have reg (q) : (H q).val.val.1.1∉range d.representative := by
    obtain ⟨b,e,_⟩ := rg q; exact e ▸ b.property
  let B : C(punctBox (a:=a) (R:=R),regularInterior x d n) := ⟨fun q=>⟨(H q).val,reg q⟩,
    (continuous_subtype_val.comp H.continuous).subtype_mk _⟩
  have ph (q) : originalCollarAmbient x d S.completion true (B q).val.val.1=uniformizingMap S.completion n (S.atlas.charts p).chart (origPunctPos q) := by
    obtain ⟨b,e,bl⟩ := rg q
    have eq := actualGG24FromRegularSeam_physical x d n S.completion b
    rw [e,bl] at eq
    exact eq.symm.trans (h q).1
  obtain ⟨r,hr,le,F,all,post⟩ := extend_same_prescribed_seam x d n S p a ha hp rp B ph
  exact ⟨⟨R,rp,U,ou,H,L,fun q=>(h q).1,fun q=>(h q).2.2.1,rg,fun q=>(h q).2.2.2.1,r,hr,le,F,all,fun q=>(post q).1,fun q=>(post q).2⟩⟩
#print axioms actual_full_clocked_posting
end Geometry.GG25Canonical
end KnotHolonomy.ContractRevision20261117.SourceForward0306
