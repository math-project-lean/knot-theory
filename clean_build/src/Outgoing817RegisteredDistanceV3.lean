import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
import Outgoing813ActualWindow
import Outgoing811WholePunctBox
import Outgoing811PhysicalFullPiece
set_option allowUnsafeReducibility true in
attribute [local reducible] KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.ActualOutgoingFilledSeam KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.punctBox KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.axisPlane
set_option warn.classDefReducibility false in
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.incomingNativeSeamTopology
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open GG13 GG17
open MeasureTheory
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG13CoverNative GG17 GG20 GG24 GG25Canonical
open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
open GG06 GG25Canonical
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
open SourceUnknotNormalCoordinates SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
theorem outgoing817_registered_full_piece (hn:0<n) (k:Circle) (D1:GG01Data x d n hn S)
    (g:∀ _z:CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (σ:Measure (CapFilledCarrier x d n)) (ν:Measure ClosedBall4)
    (W:TopologicalSpace.Opens (CapFilledCarrier x d n)) (V:TopologicalSpace.Opens ClosedBall4)
    (phys:ActualOutgoingPhysicalTuple x d n S hn k g σ ν W V)
    (β:ℝ) (D2:GG02Data x d n hn S g β) (p:Completion.Surface d.disk) (a:axisPlane)
    (ha:a.val∈(S.atlas.charts p).chart.chart.source) (k0:UnitS3 × capAttachmentTimeOpen x d)
    (at0:(S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion true k0) (inside:k0.2.val<β):
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  letI:=capFilledChartedSpace x d n hn
  letI:=capFilledIsManifold x d n hn
  ∃r:ℝ,0<r ∧ ∃U:Set (ActualOutgoingFilledSeam x d n),IsOpen U ∧
    ∃E:punctBox (a:=a) (R:=r) ≃ₜ U, ∃H:Outgoing794Posting x d n S p a r U E,
      Outgoing794Forward x d n S hn p a r U E H g β ∧ Outgoing794Inverse x d n S hn p a r U E H g β ∧
      (∀q,(E (origPositive n q)).val.val.2=actualFullCapPositiveDeckHomeomorph x d n hn (E q).val.val.2) ∧
      ∃δ:ℝ,0<δ ∧ ∃hδ:δ≤r, ∃Uδ:Set (ActualOutgoingFilledSeam x d n),IsOpen Uδ ∧
      ∃F:punctBox (a:=a) (R:=δ) ≃ₜ Uδ, (∀q,(F q).val=(E (signed770_shrink hδ q)).val) ∧
      (∀q,(F q).val.val.1.2.val<β) ∧ ∃B:C(axisBox a δ,CapFilledCarrier x d n),IsOpenEmbedding B ∧
       (∀q:punctBox (a:=a) (R:=δ),B (incDiskBox q)=(F q).val.val.2) ∧
       (∀q:axisBox a δ,B q∈range (capBranchInclusion x d n) ↔ q.2.val=0) ∧
       ∀u v:punctBox (a:=a) (R:=δ),
        ambientIntrinsic 𝓘(ℝ,Model 4) (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p))
          (range (originalBoxPos (a:=a) (R:=δ))) (origPunctPos u) (origPunctPos v)=
        ambientIntrinsic (𝓡∂ 4) g (range B) (B (incDiskBox u)) (B (incDiskBox v)):=by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  letI:=capFilledChartedSpace x d n hn
  letI:=capFilledIsManifold x d n hn
  obtain ⟨r,hr,U,hU,E,H,_,deck,_⟩:=D1.outgoing p a ha ⟨k0,at0.symm⟩
  obtain ⟨δ,hd,hδ,Uδ,hUδ,_,F,agree,active,B,embed,reg,axis,im⟩:=
    outgoing813_given_active_window x d n S hn p a ha k0 at0 β inside r hr U hU E H deck
  have Hδ:Outgoing794Posting x d n S p a δ Uδ F:=by
    intro q
    rw [agree q]
    exact H (signed770_shrink hδ q)
  have transported:=D2.signedLengths.2 p a r U E H
  refine ⟨r,hr,U,hU,E,H,transported.1,transported.2,deck,δ,hd,hδ,Uδ,hUδ,F,agree,active,B,embed,reg,axis,?_⟩
  intro u v
  have cost:=(outgoing811_whole_punctBox_costs x d n S hn p a δ Uδ hUδ F Hδ g β (D2.signedLengths.2 p a δ Uδ F Hδ).1 active u v).2
  have target:=(outgoing811_physical_full_piece x d n S hn k g σ ν W V phys ⟨range B,embed.isOpen_range⟩
    (range (fun q=>(F q).val.val.2)) im _ _ (Hδ u).1 (Hδ v).1).1
  rw [reg u,reg v]
  exact (D2.removeNormalAxis p a δ u v).1.symm.trans (cost.trans target)
#print axioms outgoing817_registered_full_piece
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
