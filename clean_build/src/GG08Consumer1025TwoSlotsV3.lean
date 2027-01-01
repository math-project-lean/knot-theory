import GG08Consumer1025DictionaryV3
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
set_option allowUnsafeReducibility true in
attribute [local reducible] GG07Data.native GG07Data.charts


/-- Actual GG07 lift_complete is consumed at arbitrary same-projection regular
lifts; the SAME supplied ordinary metric is transported in two independent slots.
No full-axis native metric or covariance premise is assumed. -/
theorem gg08_1025_actual_two_slot_consumer (hn:0<n) (D:GG07Data x d n S hn)
 (i j:Fin D.charts.finite.size) (z w:E4)
 (hz:z∈(D.charts.chart i).domain) (hw:w∈(D.charts.chart j).domain)
 (same:(D.charts.chart i).projection z=(D.charts.chart j).projection w)
 (reg:(D.charts.chart i).projection z∉actualTwoCapDivisor x d S.completion):
 letI:=S.completion.ambientCharts
 letI:=S.completion.ambientManifold
 ∀gX:SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion),
 ∃(a:D.native.Arrow) (P Q:PartialDiffeomorph (𝓡 4) (𝓡 4) E4 (ActualTwoCapComplement x d S.completion) ∞),
 D.native.sourceChart a=i ∧ D.native.targetChart a=j ∧
 z∈D.native.arrowDomain a ∧ D.native.arrow a z=w ∧
 z∈P.source ∧ w∈Q.source ∧
 (∀u∈P.source,u∈D.native.domain i→(P u).val=D.native.projection i u) ∧
 (∀u∈Q.source,u∈D.native.domain j→(Q u).val=D.native.projection j u) ∧ P z=Q w ∧
 (∀u v:E4,gX.tensor (P z) (mfderiv (𝓡 4) (𝓡 4) P z ((NormedSpace.fromTangentSpace (𝕜:=ℝ) z).symm u)) (mfderiv (𝓡 4) (𝓡 4) P z ((NormedSpace.fromTangentSpace (𝕜:=ℝ) z).symm v))=
  gX.tensor (Q w) (mfderiv (𝓡 4) (𝓡 4) Q w ((NormedSpace.fromTangentSpace (𝕜:=ℝ) w).symm (D.native.derivative a z u)))
    (mfderiv (𝓡 4) (𝓡 4) Q w ((NormedSpace.fromTangentSpace (𝕜:=ℝ) w).symm (D.native.derivative a z v)))):=by
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 intro gX
 obtain ⟨a,hi,hj,ha,hit⟩:=D.laws.lift_complete i j z w hz hw same
 have regular:D.native.projection (D.native.sourceChart a) z∉actualTwoCapDivisor x d S.completion:=by
  rw [hi]
  exact reg
 obtain ⟨P,Q,zP,zQ,rP,rQ,germ,chain⟩:=gg08_1025_actual_regular_dictionary x d n S hn D a z ha regular
 have base:P z=Q w:=by
  have h:=germ.self_of_nhds
  change P z=Q (D.native.arrow a z) at h
  exact h.trans (congrArg Q hit)
 rw [hit] at chain zQ
 rw [hi] at rP
 rw [hj] at rQ
 refine ⟨a,P,Q,hi,hj,ha,hit,zP,zQ,rP,rQ,base,?_⟩
 intro u v
 rw [chain,base]
 change gX.tensor (Q w)
   (mfderiv (𝓡 4) (𝓡 4) Q w ((NormedSpace.fromTangentSpace (𝕜:=ℝ) w).symm
    (D.native.derivative a z ((NormedSpace.fromTangentSpace (𝕜:=ℝ) z) ((NormedSpace.fromTangentSpace (𝕜:=ℝ) z).symm u)))))
   (mfderiv (𝓡 4) (𝓡 4) Q w ((NormedSpace.fromTangentSpace (𝕜:=ℝ) w).symm
    (D.native.derivative a z ((NormedSpace.fromTangentSpace (𝕜:=ℝ) z) ((NormedSpace.fromTangentSpace (𝕜:=ℝ) z).symm v)))))=_
 rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]
#print axioms gg08_1025_actual_two_slot_consumer
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1025
