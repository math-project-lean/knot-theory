import Incoming1004ActualPair
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1010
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
open GG02.Reentry994 GG02.Reentry992 GG02.Reentry993 GG02.Reentry983 GG02.Reentry990
open GG06.Rescue809 GG02.OriginalFrame809 GG02.OriginalBeta809 GG02.Reentry984
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open GG02.Reentry996 GG02.Reentry993
open GG02.Reentry999 GG02.Reentry997
open GG02.Reentry995 GG02.G5R812
open GG02.Reentry1000
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GG07Reentry998
open GG02.NormalizedFamily809
open GG02.Reentry1004 GG02.Incoming809
theorem incoming1010_all_pair (hn:0<n) (a b:incomingCapBall) (v u:Model 4)
 (hv:v∈(incoming949Chart x d n S hn a).domain)
 (hu:u∈(incoming949Chart x d n S hn b).domain)
 (same:(incoming949Chart x d n S hn a).projection v=(incoming949Chart x d n S hn b).projection u):
 ∃R:OpenPartialHomeomorph (Model 4) (Model 4),
 v∈R.source ∧ R v=u ∧
 R.source⊆(incoming949Chart x d n S hn a).domain ∧
 R.target⊆(incoming949Chart x d n S hn b).domain ∧
 ContDiffOn ℝ ∞ R R.source ∧ ContDiffOn ℝ ∞ R.symm R.target ∧
 (∀z∈R.source,0<(fderiv ℝ R z).det) ∧
 (∀z∈R.source,(incoming949Chart x d n S hn b).projection (R z)=
   (incoming949Chart x d n S hn a).projection z) :=by
 let C:=incoming949Chart x d n S hn a
 let D:=incoming949Chart x d n S hn b
 have domains:C.domain=D.domain:=
  (incoming949_chart_exact a).1.trans (incoming949_chart_exact b).1.symm
 have hua:u∈C.domain:=domains.symm ▸ hu
 have eq:C.projection v=C.projection u:=same.trans (incoming1004_projection_agrees x d n S hn a b u hua hu)
 obtain ⟨k,hit⟩:=(C.projection_fibres v u hv hua).mp eq
 let e:=actual958AmbientCLE n k
 let P:=e.toHomeomorph.toOpenPartialHomeomorph
 let R:=P.restr C.domain
 have rs:R.source=C.domain:=by
  change univ∩interior C.domain=C.domain
  rw [C.domain_open.interior_eq,univ_inter]
 have target:R.target⊆D.domain:=by
  intro z hz
  have h:e.symm z∈C.domain:=interior_subset hz.2
  have mem:=C.deck_mem k (e.symm z) h
  change e (e.symm z)∈C.domain at mem
  rw [e.apply_symm_apply] at mem
  exact domains ▸ mem
 have vr:v∈R.source:=rs.symm ▸ hv
 refine ⟨R,vr,hit,?_,target,e.contDiff.contDiffOn,e.symm.contDiff.contDiffOn,?_,?_⟩
 · rw [rs]
 · intro z _
   change 0<(fderiv ℝ e z).det
   rw [e.hasFDerivAt.fderiv]
   exact actual958_deck_det_pos n k
 · intro z hz
   have zm:z∈C.domain:=rs ▸ hz
   have dm:e z∈C.domain:=C.deck_mem k z zm
   have dn:e z∈D.domain:=domains ▸ dm
   exact (incoming1004_projection_agrees x d n S hn a b (e z) dm dn).trans (C.deck_projection k z zm)
#print axioms incoming1010_all_pair
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1010
