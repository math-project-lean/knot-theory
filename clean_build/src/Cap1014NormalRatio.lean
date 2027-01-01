import Cap1014ParameterGermsV2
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
open GG02.Reentry984
open KnotHolonomy.ContractRevision20261029.ActualCollarFrameVolume
theorem normal1014_posted_scalar_ratio (p:Completion.Surface d.disk) (side:Bool)
 (z:E4) (src:z∈OffAxisSource (G:=S.completion) n (S.atlas.charts p).chart)
 (k:E4→UnitS3 × capAttachmentTimeOpen x d)
 (same:(originalCollarAmbient x d S.completion side) ∘ k =ᶠ[𝓝 z]
   uniformizingMap S.completion n (S.atlas.charts p).chart)
 (f:E4→E4) (phys:f =ᶠ[𝓝 z] (physicalAttachmentPoint x d side) ∘ k):
 ∃c:ℝ,0<c ∧ (if side then (-1:ℝ) else 1)*(fderiv ℝ f z).det=
   c*((n:ℝ)*retained984Weight x d n S p z) :=by
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 obtain ⟨c,hc,ratio⟩:=GG02.actual905_posted_projection_positive_ratio x d S p side z src k same f phys
 have src':z∈uniformizingSource S.completion n (S.atlas.charts p).chart ∧ normalProjection z≠0:=by
  rwa [GG13.actualOffAxisSource_eq] at src
 have basis (i:Fin 4):incoming909PhysicalBasis i=EuclideanSpace.basisFun (Fin 4) ℝ i:=by
  ext j
  simp [incoming909PhysicalBasis,original891TargetFrame,EuclideanSpace.basisFun_apply]
 have h:=ratio incoming909PhysicalBasis
 have rhs:=GG06.Reentry981.pullback910_original_uniformizing_ordered S.completion n (S.atlas.charts p).chart z src'.1 src'.2
 rw [show (fun i=>mfderiv 𝓘(ℝ,E4) (𝓡 4) (uniformizingMap S.completion n (S.atlas.charts p).chart) z (incoming909PhysicalBasis i)) =
       (fun i=>mfderiv 𝓘(ℝ,E4) (𝓡 4) (uniformizingMap S.completion n (S.atlas.charts p).chart) z
       ((NormedSpace.fromTangentSpace (𝕜:=ℝ) z).symm (EuclideanSpace.basisFun (Fin 4) ℝ i))) by
         funext i;rw [basis];rfl,rhs] at h
 unfold physicalCalibratedVolume mvfderiv at h
 rw [mfderiv_eq_fderiv] at h
 change (if side then (-1:ℝ) else 1)*physicalFourVolume
   (fun i=>fderiv ℝ f z (incoming909PhysicalBasis i))=_ at h
 rw [incoming909_frame_jacobian] at h
 exact ⟨c,hc,h⟩
#print axioms normal1014_posted_scalar_ratio
theorem outgoing1014_normal_projection_ratio
 (p:Completion.Surface d.disk) (z:E4)
 (src:z∈OffAxisSource (G:=S.completion) n (S.atlas.charts p).chart)
 (f:E4→E4) (U:Set E4) (oU:IsOpen U) (hz:z∈U)
 (witness:∀u∈U,∃c:capAttachmentBall x d,∃r:capAttachmentOriginalPiece x d S.completion,
  c.val=f u ∧ r.val=uniformizingMap S.completion n (S.atlas.charts p).chart u ∧
  Geometry.GP942.Rescue809.outgoingInclusion x d S.completion c=rightInclusion (actualTwoCapOverlap x d S.completion) r):
 ∃c:ℝ,0<c ∧ (-1:ℝ)*(fderiv ℝ f z).det=c*((n:ℝ)*retained984Weight x d n S p z) :=by
 obtain ⟨k,amb,phys⟩:=outgoing1014_parameter_germs x d n S
  (uniformizingMap S.completion n (S.atlas.charts p).chart) f U oU z hz witness
 exact normal1014_posted_scalar_ratio x d n S p true z src k amb f phys
#print axioms outgoing1014_normal_projection_ratio
theorem incoming1014_normal_projection_ratio
 (p:Completion.Surface d.disk) (z:E4)
 (src:z∈OffAxisSource (G:=S.completion) n (S.atlas.charts p).chart)
 (f:E4→E4) (U:Set E4) (oU:IsOpen U) (hz:z∈U)
 (witness:∀u∈U,∃c:incomingCapBall,∃r:capAttachmentOriginalPiece x d S.completion,
  c.val=f u ∧ r.val=uniformizingMap S.completion n (S.atlas.charts p).chart u ∧
  Geometry.GP942.Rescue809.incomingInclusion x d S.completion c=rightInclusion (actualTwoCapOverlap x d S.completion) r):
 ∃c:ℝ,0<c ∧ (1:ℝ)*(fderiv ℝ f z).det=c*((n:ℝ)*retained984Weight x d n S p z) :=by
 obtain ⟨k,amb,phys⟩:=incoming1014_parameter_germs x d n S
  (uniformizingMap S.completion n (S.atlas.charts p).chart) f U oU z hz witness
 exact normal1014_posted_scalar_ratio x d n S p false z src k amb f phys
#print axioms incoming1014_normal_projection_ratio
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1014
