import Regular822LocalPairV2
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG07SelectedDirect822
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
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

open Registry809 Geometry.GG02.NormalizedFamily809 Geometry.GG02.FieldTransport809


/-- At any two chosen finite chart representatives of a common physical regular
point, one actual chart change is the composition through the literal Xreg.
The displayed V is open and every point of V reads both actual projections. -/
theorem selected_regular_overlap (hn : 0<n) (A:GG06Data x d n S hn)
 (i j:Fin A.finite.size) (z w:E4) (hz:z∈(A.chart i).domain) (hw:w∈(A.chart j).domain)
 (same:(A.chart i).projection z=(A.chart j).projection w)
 (hreg:(A.chart i).projection z∉actualTwoCapDivisor x d S.completion) :
 ∃R:PartialDiffeomorph (𝓡 4) (𝓡 4) E4 E4 ∞,
 z∈R.source ∧ R z=w ∧ w∈R.target ∧ R.symm w=z ∧
 ∃V:Set E4, IsOpen V ∧ z∈V ∧ V⊆R.source ∧
 ∀v∈V,v∈(A.chart i).domain ∧ R v∈(A.chart j).domain ∧
 (A.chart i).projection v=(A.chart j).projection (R v) :=by
 let := S.completion.ambientCharts
 let := S.completion.ambientManifold
 have hrw:(A.chart j).projection w∉actualTwoCapDivisor x d S.completion:=same ▸ hreg
 obtain ⟨P,hp,hP⟩:=A.regular_Xreg i z hz hreg
 obtain ⟨Q,hq,hQ⟩:=A.regular_Xreg j w hw hrw
 exact Registry809.true_regular_pair822 (A.chart i) (A.chart j)
   (fun p:ActualTwoCapComplement x d S.completion=>p.val) Subtype.val_injective
   P Q z w hz hw hp hq hP hQ same
#print axioms selected_regular_overlap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG07SelectedDirect822
