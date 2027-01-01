import Center994Readback
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry994
open GG02.G5R812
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
attribute [local reducible] axisBox fullDisk punctBox axisPlane
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam ActualOutgoingFilledSeam
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open GC03
open SourceActualIncomingBallNative001
/-- The incoming central witness keeps the source restriction on its actual signed density. -/
theorem actual950_incoming_centered_packet (hn:0<n) (β:ℝ)
 (p:Completion.Surface d.disk) (a:axisPlane)
 (b:UnitS3 × capAttachmentTimeOpen x d)
 (point:(S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion false b)
 (src:a.val∈uniformizingSource S.completion n (S.atlas.charts p).chart)
 (window:Incoming933SignedNativeWindow x d n S hn β p a):
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 ∃δ:ℝ,∃hδ:0<δ,∃L:C(axisBox a δ,IncomingNativeFilledSeam x d n),
 ∃emb:IsOpenEmbedding (fun q=>incoming773LiftPoint x d n (L q)),
 (L (actual950AxisCenter a hδ)).val.1=b ∧
 incoming773LiftPoint x d n (L (actual950AxisCenter a hδ))∈incomingCapDivisor ∧
 (∀q,originalCollarAmbient x d S.completion false (L q).val.1=
  uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)) ∧
 let q₀:=actual950AxisCenter a hδ
 let es:=original891SourceFrame
 let et:=original891TargetFrame
 let s:=fun q:axisBox a δ=>es.symm (originalBoxPos q)
 let hs:=es.symm.toHomeomorph.isOpenEmbedding.comp (original786_fullBox_openEmbedding a δ)
 let t:=fun q=>incoming773LiftPoint x d n (L q)
 let j:=incoming872CoordinateChart (t q₀) et
 let P:=coordinate880Partial q₀ s hs t emb j
 let wS:=fun v=>normalAmbientOrientationCoefficient S.completion (S.atlas.charts p).chart (normalUniformizingCoordinates n (es v))
 ∃A:Set (Coord 4),IsOpen A ∧ es.symm a.val∈A ∧ A⊆P.source ∧
 ContDiffOn ℝ ∞ P A ∧ ContDiffOn ℝ ∞ P.symm (P '' A) ∧
 ContMDiffOn 𝓘(ℝ,Model 4) 𝓘(ℝ,E4) ∞ (native895Forward es P j) (es '' A) ∧
 ContMDiffOn 𝓘(ℝ,E4) 𝓘(ℝ,Model 4) ∞ (native895Inverse es P j) (j '' (P '' A)) ∧
 Native900Slots 𝓘(ℝ,E4) (native895Forward es P j) (native895Inverse es P j) (es '' A) (j '' (P '' A)) ∧
 let B:=A∩es ⁻¹' uniformizingSource S.completion n (S.atlas.charts p).chart
 IsOpen B ∧ es.symm a.val∈B ∧ ∀v∈B,0<calibrated904 P wS (fun _=>1) v :=by
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 obtain ⟨r,hr,U,ou,E₀,δ,hδ,hd,W,ow,wu,F,ag,act,L,emb,agree,post,inv,deck,ρ,hρ,le,source,packet⟩:=window
 have cp:=actual950_incoming_center_parameter x d n S p a hδ L post b point
 have ax:incoming773LiftPoint x d n (L (actual950AxisCenter a hδ))∈incomingCapDivisor:=by
  apply (actual950_inverse_data_axis hd U W E₀ F L (incoming773LiftPoint x d n) _ inv _).mpr
  rfl
 refine ⟨δ,hδ,L,emb,cp,ax,post,?_⟩
 obtain ⟨A,four,fw,bw,_oU,_oV,_left,_right,slots,sign,_rest⟩:=packet (actual950AxisCenter a hδ)
 refine ⟨A,four.1,?_,four.2.2.1,four.2.2.2.1,four.2.2.2.2.1,fw,bw,slots,sign.1,?_,?_⟩
 · simpa only [actual950_axis_center] using four.2.1
 · have hc:=sign.2.1 (by simpa only [actual950_axis_center] using src)
   simpa only [actual950_axis_center] using hc
 · intro v hv
   exact (sign.2.2.2 v hv).1
#print axioms actual950_incoming_centered_packet
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry994
