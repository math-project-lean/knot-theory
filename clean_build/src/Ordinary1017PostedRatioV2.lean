import Ordinary1017ParameterSmooth
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1017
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
open GG02.Reentry984
open KnotHolonomy.ContractRevision20261029.ActualCollarFrameVolume
theorem ordinary1017_posted_scalar_ratio
 (q:capAttachmentOriginalPiece x d S.completion) (side:Bool) (z:E4)
 (k:E4→UnitS3 × capAttachmentTimeOpen x d) (f:E4→E4):
 letI:=S.completion.ambientCharts
 letI:=S.completion.ambientManifold
 letI:=S.completion.ambientT2
 z∈(retained949OrdinaryParameter x d n S q).source →
 (originalCollarAmbient x d S.completion side) ∘ k =ᶠ[𝓝 z]
   (retained949OrdinaryParameter x d n S q) →
 f =ᶠ[𝓝 z] (physicalAttachmentPoint x d side) ∘ k →
 ∃c:ℝ,0<c ∧ (if side then (-1:ℝ) else 1)*(fderiv ℝ f z).det=
   c*retained809OrdinaryWeight x d n S q z :=by
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 let :=S.completion.ambientT2
 intro hz same phys
 have ha:ContMDiff ambientEndModel 𝓘(ℝ,E4) ∞ (physicalAttachmentPoint x d side):=by
  cases side
  · exact contMDiff_subtype_val.comp (actualIncomingCapPoint_smooth x d)
  · exact contMDiff_subtype_val.comp (actualOutgoingCapPoint_smooth x d)
 have hb:=contMDiff_subtype_val.comp (actualOriginalSidePoint_smooth x d S.completion side)
 have hk:=ordinary1017_parameter_smooth x d n S q side z k hz same
 obtain ⟨c,hc,h⟩:=posted906_all_slots_chain (physicalCalibratedVolume side)
   S.completion.ambientOrientation.topForm (physicalAttachmentPoint x d side)
   (fun t=>(actualOriginalSidePoint x d S.completion side t).val) k z
   ha.contMDiffAt hb.contMDiffAt hk (actualAttachment_allFrame_orientation x d S.completion side (k z))
 have hpoint:((fun t=>(actualOriginalSidePoint x d S.completion side t).val) ∘ k) z=
   retained949OrdinaryParameter x d n S q z:=same.eq_of_nhds
 have hd:mfderiv 𝓘(ℝ,E4) (𝓡 4)
   ((fun t=>(actualOriginalSidePoint x d S.completion side t).val) ∘ k) z=
   mfderiv 𝓘(ℝ,E4) (𝓡 4) (retained949OrdinaryParameter x d n S q) z:=
  same.mfderiv_eq (I:=𝓘(ℝ,E4)) (I':=𝓡 4)
 have hf:mvfderiv 𝓘(ℝ,E4) f z=mvfderiv 𝓘(ℝ,E4) ((physicalAttachmentPoint x d side) ∘ k) z:=
  phys.mfderiv_eq (I:=𝓘(ℝ,E4)) (I':=𝓘(ℝ,E4))
 have hv:=h incoming909PhysicalBasis
 rw [←hf,hd,hpoint] at hv
 have basis (i:Fin 4):incoming909PhysicalBasis i=EuclideanSpace.basisFun (Fin 4) ℝ i:=by
  ext j
  simp [incoming909PhysicalBasis,original891TargetFrame,EuclideanSpace.basisFun_apply]
 have rhs:S.completion.ambientOrientation.topForm (retained949OrdinaryParameter x d n S q z)
   (fun i=>mfderiv 𝓘(ℝ,E4) (𝓡 4) (retained949OrdinaryParameter x d n S q) z (incoming909PhysicalBasis i))=
   retained809OrdinaryWeight x d n S q z:=by
  simp only [basis]
  rfl
 rw [rhs] at hv
 unfold physicalCalibratedVolume mvfderiv at hv
 rw [mfderiv_eq_fderiv] at hv
 change (if side then (-1:ℝ) else 1)*physicalFourVolume
   (fun i=>fderiv ℝ f z (incoming909PhysicalBasis i))=_ at hv
 rw [incoming909_frame_jacobian] at hv
 exact ⟨c,hc,hv⟩
#print axioms ordinary1017_posted_scalar_ratio
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1017
