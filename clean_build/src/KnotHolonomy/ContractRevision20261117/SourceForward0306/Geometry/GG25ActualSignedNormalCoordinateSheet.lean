import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01OutgoingDeckReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25LiteralSignedChartGG24Lift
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


open SourceCapLocalNativeLift SourceActualCapCyclicFibers
include hn hS hPositive in
theorem actual_prescribed_normal_coordinate_lift (p : Completion.Surface d.disk) (a : axisPlane)
    (ha : a.val∈(S.atlas.charts p).chart.chart.source)
    (hp : (S.atlas.charts p).chart.chart a.val∈range (originalCollarAmbient x d S.completion true)) :
    ∃ R : ℝ,0<R ∧ let U := range (origPunctPos (a:=a) (R:=R))
    IsOpen U ∧ (∀ _ : U, IsPreconnected U) ∧
      ∃ L : C(U,ActualOutgoingLiftedEnd x d S.completion n), ∀ y,
        (L y).val.2.val.val=uniformizingMap S.completion n (S.atlas.charts p).chart y.val ∧ y.val∈OffAxisSource n (S.atlas.charts p).chart := by
  obtain ⟨R,rp,A,_,H,L,h⟩ := prescribed_GG24_on_signed_puncture x d n hn S hS hPositive p a ha hp
  let j := origPunctPos (a:=a) (R:=R)
  let e := (punctBoxPos_open a R).isEmbedding.toHomeomorph
  refine ⟨R,rp,(punctBoxPos_open a R).isOpen_range,?_,L.comp ⟨e.symm,e.symm.continuous⟩,?_⟩
  · intro w
    let w' := e.symm w
    letI : PreconnectedSpace (Metric.ball a R) := isPreconnected_iff_preconnectedSpace.mp (convex_ball a R).isPreconnected
    letI := nativeDisk_pathConnected w'.2
    exact isPreconnected_range (origPunctPos_continuous (a:=a) (R:=R))
  · intro y
    have hj : j (e.symm y)=y.val := congrArg Subtype.val (e.apply_symm_apply y)
    exact ⟨(h (e.symm y)).1.trans (congrArg _ hj),hj ▸ (h (e.symm y)).2.2⟩
#print axioms actual_prescribed_normal_coordinate_lift
end Geometry.GG25Canonical
end KnotHolonomy.ContractRevision20261117.SourceForward0306
