import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG07
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1025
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




open GG02.OriginalFrame809 GG06.Reentry981 GG02.Reentry983
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GG07Reentry998
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GG07SelectedDirect822
open GG02.NormalizedFamily809
open GG02.OriginalWeight809 GG02.Outgoing809

open GG02.Reentry1001 GG02.Reentry1003 GG02.Reentry1004 GG02.Reentry1005
open GG02.Reentry1009 GG02.Reentry1010 GG02.Reentry1012 GG02.Reentry1013
open GG02.Reentry1015 GG02.Reentry1016 GG02.Reentry1018 GG02.Reentry1019



open Filter

theorem gg08_1025_actual_regular_dictionary (hn:0<n) (D:GG07Data x d n S hn)
 (a:D.native.Arrow) (z:E4) (hz:z∈D.native.arrowDomain a)
 (reg:D.native.projection (D.native.sourceChart a) z∉actualTwoCapDivisor x d S.completion):
 letI:=S.completion.ambientCharts
 letI:=S.completion.ambientManifold
 ∃P Q:PartialDiffeomorph (𝓡 4) (𝓡 4) E4 (ActualTwoCapComplement x d S.completion) ∞,
 z∈P.source ∧ D.native.arrow a z∈Q.source ∧
 (∀u∈P.source,u∈D.native.domain (D.native.sourceChart a)→(P u).val=D.native.projection (D.native.sourceChart a) u) ∧
 (∀u∈Q.source,u∈D.native.domain (D.native.targetChart a)→(Q u).val=D.native.projection (D.native.targetChart a) u) ∧
 P=ᶠ[nhds z] (Q ∘ D.native.arrow a) ∧
 mfderiv (𝓡 4) (𝓡 4) P z=
   (mfderiv (𝓡 4) (𝓡 4) Q (D.native.arrow a z)).comp
    ((NormedSpace.fromTangentSpace (𝕜:=ℝ) (D.native.arrow a z)).symm.toContinuousLinearMap.comp
      ((D.native.derivative a z).toContinuousLinearMap.comp
       (NormedSpace.fromTangentSpace (𝕜:=ℝ) z).toContinuousLinearMap)):=by
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 let A:=D.charts
 let F:E4→E4:=D.native.arrow a
 have src:z∈(A.chart (D.native.sourceChart a)).domain:=D.native.arrowDomain_subset a hz
 have tgt:F z∈(A.chart (D.native.targetChart a)).domain:=D.native.arrow_mem a z hz
 have rg:(A.chart (D.native.targetChart a)).projection (F z)∉actualTwoCapDivisor x d S.completion:=by
  change D.native.projection (D.native.targetChart a) (F z)∉_
  rw [D.native.arrow_projection a z hz]
  exact reg
 obtain ⟨P,zP,rP⟩:=A.regular_Xreg (D.native.sourceChart a) z src reg
 obtain ⟨Q,zQ,rQ⟩:=A.regular_Xreg (D.native.targetChart a) (F z) tgt rg
 have cf:ContDiffAt ℝ ∞ F z:=(D.native.arrow_smooth a).contDiffAt
   ((D.native.arrowDomain_open a).mem_nhds hz)
 have qnear:∀ᶠu in nhds z,F u∈Q.source:=cf.continuousAt.tendsto.eventually (Q.open_source.mem_nhds zQ)
 have germ:P=ᶠ[nhds z] (Q ∘ F):=by
  filter_upwards [P.open_source.mem_nhds zP,(D.native.arrowDomain_open a).mem_nhds hz,qnear] with u hu ha hq
  apply Subtype.ext
  exact (rP u hu (D.native.arrowDomain_subset a ha)).trans
   ((D.native.arrow_projection a u ha).symm.trans (rQ (F u) hq (D.native.arrow_mem a u ha)).symm)
 have dq:MDifferentiableAt (𝓡 4) (𝓡 4) Q (F z):=
  (Q.contMDiffOn_toFun.contMDiffAt (Q.open_source.mem_nhds zQ)).mdifferentiableAt (by simp)
 have df:MDifferentiableAt (𝓡 4) (𝓡 4) F z:=
  mdifferentiableAt_iff_differentiableAt.mpr (cf.differentiableAt (by simp))
 have chain:=mfderiv_comp z dq df
 rw [mfderiv_eq_fderiv] at chain
 have de:(D.native.derivative a z).toContinuousLinearMap=fderiv ℝ F z:=by
  rw [D.native.derivative_eq a z hz,fderivWithin_of_isOpen (D.native.arrowDomain_open a) hz]
 exact ⟨P,Q,zP,zQ,rP,rQ,germ,(germ.mfderiv_eq (I:=𝓡 4) (I':=𝓡 4)).trans (chain.trans (by rw [de]))⟩
#print axioms gg08_1025_actual_regular_dictionary
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1025
