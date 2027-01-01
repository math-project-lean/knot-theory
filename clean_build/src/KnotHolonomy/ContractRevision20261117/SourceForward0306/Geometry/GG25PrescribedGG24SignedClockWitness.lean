import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25PrescribedOriginalSeamSheet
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

include hn hS hPositive in
theorem prescribed_GG24_clocked_posting (p : Completion.Surface d.disk) (a : axisPlane)
    (ha : a.val∈(S.atlas.charts p).chart.chart.source)
    (hp : (S.atlas.charts p).chart.chart a.val∈range (originalCollarAmbient x d S.completion true)) :
    ∃ r : ℝ,0<r ∧ ∃ U : Set (ActualOutgoingFilledSeam x d n),IsOpen U ∧
      ∃ H : punctBox (a:=a) (R:=r) ≃ₜ U,
      ∃ L : C(punctBox (a:=a) (R:=r),ActualOutgoingLiftedEnd x d S.completion n), ∀ q,
      (L q).val.2.val.val=uniformizingMap S.completion n (S.atlas.charts p).chart (origPunctPos q) ∧
      capCoverInclusion x d n (actualBoundaryCoverCap x d n (L q).val.1)=
        (originalFullCollarBackward x d n (H q).val).1.val.1 ∧
      origPunctPos q∈OffAxisSource n (S.atlas.charts p).chart ∧
      (H (origPositive n q)).val.val.2=actualFullCapPositiveDeckHomeomorph x d n hn (H q).val.val.2 ∧
      ∃ b : regularInterior x d n,b.val=(H q).val ∧ actualGG24FromRegularSeam x d n S.completion b=L q := by
  obtain ⟨r,hr,U,ou,H,pos,_,rot,_⟩ := actualSignedOutgoingHomeomorphism x d n hn S hS hPositive p a ha hp
  have reg (q) : (H q).val.val.1.1 ∉ range d.representative := by
    intro hk
    have hd := (collarKnot_divisor x d _).mpr hk
    apply (pos q).1
    apply (capBranchedProjection_divisor_iff x d n _).mp
    rwa [(H q).val.property] 
  let T : punctBox (a:=a) (R:=r) → regularInterior x d n := fun q=>⟨(H q).val,reg q⟩
  have ct : Continuous T := (continuous_subtype_val.comp H.continuous).subtype_mk _
  let L := (⟨actualGG24FromRegularSeam x d n S.completion,actualGG24FromRegularSeam_cont x d n S.completion⟩ :
    C(regularInterior x d n,ActualOutgoingLiftedEnd x d S.completion n)).comp ⟨T,ct⟩
  refine ⟨r,hr,U,ou,H,L,fun q=>⟨?_, actualGG24FromRegularSeam_cap x d n S.completion (T q),(pos q).2.1,rot q,T q,rfl,rfl⟩⟩
  exact (actualGG24FromRegularSeam_physical x d n S.completion (T q)).trans (pos q).2.2
#print axioms prescribed_GG24_clocked_posting
end Geometry.GG25Canonical
end KnotHolonomy.ContractRevision20261117.SourceForward0306
