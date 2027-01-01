import Outgoing1002OverlapSign
import Outgoing1002Regularity
import Dense1002Positive
import Native998Operations
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1002
open GG02 GG02.Outgoing809 GG02.Repair809 GG02.OutgoingFields809 GG02.OriginalWeight809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GG07Reentry998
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
/- The genuine calibrated sign extends to every branch point of the same open physical overlap. -/
include S in
theorem actual950_outgoing_overlap_full_sign (hn:0<n) (q r:actual962FullPiece x d n)
 (k:Fin n) (U:TopologicalSpace.Opens E4)
 (sub:∀u∈U,u∈(actual950OutgoingOverlap x d n hn q r k).source ∧
  actual962Chart x d n hn q u∈actual962FullPiece x d n) :
 ∀u∈U,0<actual950OutgoingWeight x d n hn r (actual950OutgoingOverlap x d n hn q r k u)*
  (fderiv ℝ (actual950OutgoingOverlap x d n hn q r k) u).det / actual950OutgoingWeight x d n hn q u :=by
 let P:=actual950OutgoingOverlap x d n hn q r k
 let ws:=actual950OutgoingWeight x d n hn q
 let wt:=actual950OutgoingWeight x d n hn r
 let f:=fun u:E4=>wt (P u)*(fderiv ℝ P u).det/ws u
 have smooth:=actual950_outgoing_overlap_smooth x d n hn q r k
 have ps:(U:Set E4)⊆P.source:=fun u hu=>(sub u hu).1
 have qs:(U:Set E4)⊆(actual962Chart x d n hn q).source:=fun u hu=>(sub u hu).1.1
 have rt:MapsTo P (U:Set E4) (actual962Chart x d n hn r).source:=fun u hu=>(P.map_source (ps hu)).1.1
 have source:=actual950_outgoing_weight_data x d n hn q
 have target:=actual950_outgoing_weight_data x d n hn r
 have nz:∀u∈U,f u≠0:=by
  intro u hu
  have hi:=native950_derivative_inverse P smooth.1 smooth.2 u (ps hu)
  have hd:=congrArg (fun L:E4→L[ℝ]E4=>L.det) hi.1
  rw [native950_det_comp,native950_det_id] at hd
  have dn:(fderiv ℝ P u).det≠0:=by
   intro bad
   rw [bad,mul_zero] at hd
   exact zero_ne_one hd
  exact div_ne_zero (mul_ne_zero (target.2 _ (rt hu)) dn) (source.2 _ (qs hu))
 have cd:ContinuousOn (fun u=>(fderiv ℝ P u).det) (U:Set E4):=
  (ContinuousLinearMap.continuous_det.comp_continuousOn
   (smooth.1.continuousOn_fderiv_of_isOpen P.open_source (by simp))).mono ps
 have ct:ContinuousOn f (U:Set E4):=
  ((target.1.comp (P.continuousOn.mono ps) rt).mul cd).div (source.1.mono qs)
   (fun u hu=>source.2 u (qs hu))
 have dense:=actual966_dense_on_domain x d n S hn q U (fun u hu=>⟨qs hu,(sub u hu).2⟩)
 have cont:Continuous (fun u:U=>f u.val):=continuousOn_iff_continuous_domRestrict.mp ct
 have pos:∀u:U,actual962SameX x d n S hn q u.val∉actualTwoCapDivisor x d S.completion→0<f u.val:=by
  intro u hu
  have reg:actual962Chart x d n hn q u.val∈range (capCoverInclusion x d n):=
   (actual966_nondivisor_iff x d n S hn q u.val (sub u u.property).2).mp hu
  have off:actual962Chart x d n hn q u.val∉range (capBranchInclusion x d n):=by
   obtain ⟨e,he⟩:=reg
   rw [←he]
   rintro ⟨a,ha⟩
   cases ha
  exact actual950_outgoing_overlap_regular_sign x d n hn q r k u.val (ps u.property) off
   (actual950_overlap_preserves_regular x d n hn q r k u.val (ps u.property) off)
 have final:=dense950_positive _ (fun u:U=>f u.val) dense cont (fun u=>nz u u.property) pos
 intro u hu
 exact final ⟨u,hu⟩
#print axioms actual950_outgoing_overlap_full_sign
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1002
