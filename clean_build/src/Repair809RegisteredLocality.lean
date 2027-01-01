import Repair809SameChartLocality
set_option allowUnsafeReducibility true in
attribute [local reducible] KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.ActualOutgoingFilledSeam KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.punctBox KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.axisPlane
set_option warn.classDefReducibility false in
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.incomingNativeSeamTopology
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Repair809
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
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

def Outgoing874ChartLocality (hn:0<n)
    (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ] E4→L[ℝ]ℝ)
    (a:axisPlane) (δ:ℝ) (L:C(axisBox a δ,ActualOutgoingFilledSeam x d n)):Prop :=
    ∀q:axisBox a δ,
    letI:=capFilledChartedSpace x d n hn
    letI:=capFilledIsManifold x d n hn
    let B:=range (fun z=>(L z).val.2)
    let r:=outgoing865SameInteriorLift x d n hn L q
    let j:=outgoing870Coordinate x d n hn r
    let U:=range j ∩ B
    IsOpen U ∧ (L q).val.2∈U ∧ U⊆B ∧
    ∃V:Set (CapFilledCarrier x d n),IsOpen V ∧ (L q).val.2∈V ∧ V⊆U ∧
    ∀a∈V,∀b∈V,
      ambientIntrinsic (𝓡∂4) g B a b=ambientIntrinsic (𝓡∂4) g U a b ∧
      ambientIntrinsic (𝓡∂4) g univ a b=ambientIntrinsic (𝓡∂4) g U a b
theorem outgoing874_registered_D3_chart_locality (hn:0<n) (k:Circle)
    (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ] E4→L[ℝ]ℝ)
    (σ:Measure (CapFilledCarrier x d n)) (ν:Measure ClosedBall4)
    (W0:TopologicalSpace.Opens (CapFilledCarrier x d n)) (V0:TopologicalSpace.Opens ClosedBall4)
    (phys:ActualOutgoingPhysicalTuple x d n S hn k g σ ν W0 V0) (β:ℝ)
    (D3:GG03Data x d n S hn g β) (p:Completion.Surface d.disk) (a:axisPlane)
    (ha:a.val∈(S.atlas.charts p).chart.chart.source) (k0:UnitS3 × capAttachmentTimeOpen x d)
    (at0:(S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion true k0)
    (inside:k0.2.val<β):
    ∃r:ℝ,0<r ∧ ∃U:Set (ActualOutgoingFilledSeam x d n),IsOpen U ∧ ∃E:punctBox (a:=a) (R:=r) ≃ₜ U,
    ∃δ:ℝ,0<δ ∧ ∃hd:δ≤r,∃W:Set (ActualOutgoingFilledSeam x d n),IsOpen W ∧ W⊆U ∧
    ∃F:punctBox (a:=a) (R:=δ) ≃ₜ W,(∀q,(F q).val=(E (signed770_shrink hd q)).val) ∧
      (∀q,(F q).val.val.1.2.val<β) ∧
    ∃L:C(axisBox a δ,ActualOutgoingFilledSeam x d n),∃emb:IsOpenEmbedding (fun q=>(L q).val.2),
      (∀q:punctBox (a:=a) (R:=δ),L (incDiskBox q)=(F q).val) ∧
      Original829InverseData hd U W E F L (fun z:ActualOutgoingFilledSeam x d n=>z.val.2) (range (capBranchInclusion x d n)) ∧
      Outgoing833WindowDistances x d n S hn g p a δ W F L emb ∧
      Outgoing874ChartLocality x d n hn g a δ L ∧
      (∀q:axisBox a δ,Outgoing870CoordinateMetric x d n hn g (outgoing865SameInteriorLift x d n hn L q)) :=by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  letI:=capFilledChartedSpace x d n hn
  letI:=capFilledIsManifold x d n hn
  obtain ⟨r,hr,U,ou,E,_H,_paths,_invpath,_d0,δ,hd,le,W,ow,wu,F,ag,act,L,_ol,op,agree,_post,_sc,_ax,_im,_deck,_rep,_src,dist,inv,_att,_comp,_uniq⟩:=D3.outgoing p a ha k0 at0 inside
  exact ⟨r,hr,U,ou,E,δ,hd,le,W,ow,wu,F,ag,act,L,op,agree,inv,dist,
    fun q=>outgoing874_same_L_chart_locality x d n S hn k g σ ν W0 V0 phys L op q,
    fun q=>(outgoing870_same_L_metric x d n S hn k g σ ν W0 V0 phys L q).1⟩
#print axioms outgoing874_registered_D3_chart_locality
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Repair809
