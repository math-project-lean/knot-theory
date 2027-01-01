import Ordinary1011GermDensityV3
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1013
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
theorem retained1013_mixed_germ_density
 (p:Completion.Surface d.disk) (q:capAttachmentOriginalPiece x d S.completion)
 (P:E4→E4) (z:E4)
 (src:z∈uniformizingSource S.completion n (S.atlas.charts p).chart)
 (off:normalProjection z≠0):
 letI:=S.completion.ambientCharts
 letI:=S.completion.ambientManifold
 letI:=S.completion.ambientT2
 let f:=uniformizingMap S.completion n (S.atlas.charts p).chart
 let h:=retained949OrdinaryParameter x d n S q
 P z∈h.source → DifferentiableAt ℝ P z →
 (h ∘ P)=ᶠ[𝓝 z] f →
 retained809OrdinaryWeight x d n S q (P z)*(fderiv ℝ P z).det=
 (n:ℝ)*retained984Weight x d n S p z :=by
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 let :=S.completion.ambientT2
 intro f h hm df germ
 have dh:MDifferentiableAt (𝓡 4) (𝓡 4) h (P z):=
  (h.contMDiffOn_toFun.contMDiffAt (h.open_source.mem_nhds hm)).mdifferentiableAt (by simp)
 let D:E4→L[ℝ]E4:=fderiv ℝ P z
 let T:E4→L[ℝ]E4:=mfderiv (𝓡 4) (𝓡 4) h (P z)
 let F:E4→L[ℝ]E4:=mfderiv (𝓡 4) (𝓡 4) f z
 have chain:T.comp D=F:=by
  have hh:=mfderiv_comp z dh (mdifferentiableAt_iff_differentiableAt.mpr df)
  rw [mfderiv_eq_fderiv] at hh
  exact hh.symm.trans (germ.mfderiv_eq (I:=𝓡 4) (I':=𝓡 4))
 let b:=EuclideanSpace.basisFun (Fin 4) ℝ
 let A:E4 [⋀^Fin 4]→L[ℝ]ℝ:=
  (S.completion.ambientOrientation.topForm (h (P z))).compContinuousLinearMap T
 have ht:A b=retained809OrdinaryWeight x d n S q (P z):=rfl
 have hs:=GG06.Reentry981.pullback910_original_uniformizing_ordered S.completion n (S.atlas.charts p).chart z src off
 have eval:A (fun i=>D (b i))=(n:ℝ)*retained984Weight x d n S p z:=by
  change S.completion.ambientOrientation.topForm (h (P z)) (fun i=>T (D (b i)))=_
  have eq:(fun i=>T (D (b i)))=(fun i=>F (b i)):=by
   funext i
   exact congrArg (fun L:E4→L[ℝ]E4=>L (b i)) chain
  have point:h (P z)=f z:=germ.eq_of_nhds
  rw [eq,point]
  exact hs
 rw [GG06.Reentry981.pullback910_ordered_factor A D,ht] at eval
 exact (mul_comm _ _).trans eval
#print axioms retained1013_mixed_germ_density
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1013
