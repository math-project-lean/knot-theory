import OutgoingField809AxisCoordinates
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OutgoingFields809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Outgoing809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Repair809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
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



open SourceCapHalfspaceModel SourceActualCapNormalCharts SourceCapHalfspaceModel
theorem actual966_normal_slots (a b:E2):nativeCapModelCoordinates (a,b) 2=b 0 ∧
 nativeCapModelCoordinates (a,b) 3=b 1:=by
 constructor <;> rfl

theorem actual966_cover_excludes_exact_zero (p:CapSurface x)(a:CapFullChartDomain x d p):
 capFullChartMap x d n p a∈range (capCoverInclusion x d n) ↔ a.2.val≠0:=by
 by_cases hz:a.2.val=0
 · simp only [hz,ne_eq,not_true_eq_false,iff_false]
   rintro ⟨e,he⟩
   unfold capFullChartMap at he
   rw [dite_eq_left hz] at he
   exact capCoverInclusion_ne_branch x d n e a.1.val he
 · refine iff_of_true ?_ hz
   unfold capFullChartMap
   rw [dite_eq_right hz]
   exact mem_range_self _

theorem actual966_axis_standard_plane (hn:0<n)(p:CapSurface x)
 (hm:(Sum.inr p:CapFilledCarrier x d n)∈actual962FullPiece x d n)
 (v:E4)(hv:v∈(actual962ChartAtAxis x d n S hn p hm).domain):
 (actual962ChartAtAxis x d n S hn p hm).projection v∈actualTwoCapDivisor x d S.completion ↔ v 2=0 ∧ v 3=0:=by
 obtain ⟨a,ha,coord⟩:=actual966_axis_chart_coordinates x d n hn p hm v hv.1
 have inpiece:=((actual962_window_data x d n hn ⟨.inr p,hm⟩ rfl).2.2.1 hv.2).2
 have non:=actual966_nondivisor_iff x d n S hn ⟨.inr p,hm⟩ v inpiece
 rw [←ha,actual966_cover_excludes_exact_zero] at non
 have eq0: (actual962ChartAtAxis x d n S hn p hm).projection v∈actualTwoCapDivisor x d S.completion ↔ a.2.val=0:=by
   change actual962SameX x d n S hn ⟨.inr p,hm⟩ v∈actualTwoCapDivisor x d S.completion ↔ _
   exact not_iff_not.mp non
 rw [eq0,←coord]
 obtain ⟨u,w⟩:=actual966_normal_slots (capContractibleModelMap x d p a.1).val a.2.val
 rw [u,w]
 constructor
 · rintro h;rw [h];exact ⟨rfl,rfl⟩
 · rintro ⟨h,k⟩
   ext i
   fin_cases i
   · exact h
   · exact k
#print axioms actual966_axis_standard_plane
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OutgoingFields809
