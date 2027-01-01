import Cap1014OriginalGate
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1014
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06.Rescue809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.RetainedRepair809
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

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
open SourceActualCapCyclicCover



open SourceActualBallSmoothAtlas SourceActualBallSmoothInclusion SourceCapFilledChartEmbedding
open SourceCapHalfspaceModel SourceInteriorEuclideanCharts SourceCapFilledChartedSpace


open SourceSmoothCollarInclusions SourceActualTwoCapSmooth001




open GG02.OriginalFrame809 GG06.Reentry981
theorem outgoing1014_parameter_germs
 (f:E4→Completion.Ambient d.disk) (g:E4→E4) (U:Set E4) (oU:IsOpen U) (z:E4) (hz:z∈U)
 (witness:∀u∈U,∃c:capAttachmentBall x d,∃r:capAttachmentOriginalPiece x d S.completion,
  c.val=g u ∧ r.val=f u ∧
  Geometry.GP942.Rescue809.outgoingInclusion x d S.completion c=rightInclusion (actualTwoCapOverlap x d S.completion) r):
 ∃k:E4→UnitS3 × capAttachmentTimeOpen x d,
 (originalCollarAmbient x d S.completion true) ∘ k =ᶠ[𝓝 z] f ∧
 g =ᶠ[𝓝 z] (physicalAttachmentPoint x d true) ∘ k :=by
 classical
 have ex:∀u∈U,∃b:UnitS3 × capAttachmentTimeOpen x d,
   originalCollarAmbient x d S.completion true b=f u ∧ g u=physicalAttachmentPoint x d true b:=by
  intro u hu
  obtain ⟨c,r,cv,rv,same⟩:=witness u hu
  obtain ⟨b,bc,br,_lo,_hi⟩:=GG02.G5R812.actual950_outgoing_cross_parameter x d S.completion c r same
  refine ⟨b,?_,?_⟩
  · exact (congrArg Subtype.val br.symm).trans rv
  · exact cv.symm.trans (congrArg Subtype.val bc)
 let b0:=Classical.choose (ex z hz)
 let k:E4→UnitS3 × capAttachmentTimeOpen x d:=fun u=>if h:u∈U then Classical.choose (ex u h) else b0
 have good:∀u∈U,originalCollarAmbient x d S.completion true (k u)=f u ∧
   g u=physicalAttachmentPoint x d true (k u):=by
  intro u hu
  simp only [k,dite_eq_left hu]
  exact Classical.choose_spec (ex u hu)
 refine ⟨k,?_,?_⟩
 · exact Filter.eventuallyEq_of_mem (oU.mem_nhds hz) (fun u hu=>(good u hu).1)
 · exact Filter.eventuallyEq_of_mem (oU.mem_nhds hz) (fun u hu=>(good u hu).2)
#print axioms outgoing1014_parameter_germs

theorem incoming1014_parameter_germs
 (f:E4→Completion.Ambient d.disk) (g:E4→E4) (U:Set E4) (oU:IsOpen U) (z:E4) (hz:z∈U)
 (witness:∀u∈U,∃c:incomingCapBall,∃r:capAttachmentOriginalPiece x d S.completion,
  c.val=g u ∧ r.val=f u ∧
  Geometry.GP942.Rescue809.incomingInclusion x d S.completion c=rightInclusion (actualTwoCapOverlap x d S.completion) r):
 ∃k:E4→UnitS3 × capAttachmentTimeOpen x d,
 (originalCollarAmbient x d S.completion false) ∘ k =ᶠ[𝓝 z] f ∧
 g =ᶠ[𝓝 z] (physicalAttachmentPoint x d false) ∘ k :=by
 classical
 have ex:∀u∈U,∃b:UnitS3 × capAttachmentTimeOpen x d,
   originalCollarAmbient x d S.completion false b=f u ∧ g u=physicalAttachmentPoint x d false b:=by
  intro u hu
  obtain ⟨c,r,cv,rv,same⟩:=witness u hu
  obtain ⟨b,bc,br,_lo,_hi⟩:=GG02.G5R812.actual950_incoming_cross_parameter x d S.completion c r same
  refine ⟨b,?_,?_⟩
  · exact (congrArg Subtype.val br.symm).trans rv
  · exact cv.symm.trans (congrArg Subtype.val bc)
 let b0:=Classical.choose (ex z hz)
 let k:E4→UnitS3 × capAttachmentTimeOpen x d:=fun u=>if h:u∈U then Classical.choose (ex u h) else b0
 have good:∀u∈U,originalCollarAmbient x d S.completion false (k u)=f u ∧
   g u=physicalAttachmentPoint x d false (k u):=by
  intro u hu
  simp only [k,dite_eq_left hu]
  exact Classical.choose_spec (ex u hu)
 refine ⟨k,?_,?_⟩
 · exact Filter.eventuallyEq_of_mem (oU.mem_nhds hz) (fun u hu=>(good u hu).1)
 · exact Filter.eventuallyEq_of_mem (oU.mem_nhds hz) (fun u hu=>(good u hu).2)
#print axioms incoming1014_parameter_germs

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1014
