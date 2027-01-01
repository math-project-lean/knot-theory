import Selected1022RegularDeck
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1022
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



open GG02.Reentry1020



open GG02.Reentry1002

theorem selected1022_deck_derivative_readback (hn:0<n) (A:GG06Data x d n S hn)
 (i:Fin A.finite.size) (g:ZMod (A.chart i).order) (z:E4) (hz:z∈(A.chart i).domain):
 ((A.chart i).deckDerivative g z).toContinuousLinearMap=fderiv ℝ ((A.chart i).deck g) z:=by
 rw [(A.chart i).deckDerivative_eq g z hz,
   fderivWithin_of_isOpen (A.chart i).domain_open hz]

theorem selected1022_full_deck_positive (hn:0<n) (A:GG06Data x d n S hn)
 (gmetric:∀_z:CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ)
 (D5:GG05Data x d n S hn gmetric A.beta)
 (i:Fin A.finite.size) (g:ZMod (A.chart i).order) (z:E4)
 (hz:z∈(A.chart i).domain):
 0<(fderiv ℝ ((A.chart i).deck g) z).det ∧
 0<LinearMap.det ((A.chart i).deckDerivative g z).toLinearEquiv.toLinearMap:=by
 let C:=A.chart i
 let f:E4→ℝ:=fun u=>(fderiv ℝ (C.deck g) u).det
 have cont:ContinuousOn f C.domain:=ContinuousLinearMap.continuous_det.comp_continuousOn
   ((C.deck_smooth g).continuousOn_fderiv_of_isOpen C.domain_open (by simp))
 have nz:∀u:C.domain,f u.val≠0:=by
  intro u
  change (fderiv ℝ (C.deck g) u.val).det≠0
  rw [←selected1022_deck_derivative_readback x d n S hn A i g u.val u.property]
  let e:=C.deckDerivative g u.val
  have inv:e.symm.toContinuousLinearMap.comp e.toContinuousLinearMap=ContinuousLinearMap.id ℝ E4:=by
   apply ContinuousLinearMap.ext
   intro v
   exact e.symm_apply_apply v
  have det:=congrArg (fun L:E4→L[ℝ]E4=>L.det) inv
  rw [native950_det_comp,native950_det_id] at det
  intro bad
  rw [bad,mul_zero] at det
  exact zero_ne_one det
 have pos:∀u:C.domain,C.projection u.val∉actualTwoCapDivisor x d S.completion→0<f u.val:=
  fun u hu=>selected1022_regular_deck_positive x d n S hn A gmetric D5 i g u.val u.property hu
 have all:=dense950_positive
   {u:C.domain|C.projection u.val∉actualTwoCapDivisor x d S.completion}
   (fun u:C.domain=>f u.val) (A.regular_dense i)
   (continuousOn_iff_continuous_domRestrict.mp cont) nz pos
 have positive:0<(fderiv ℝ (C.deck g) z).det:=all ⟨z,hz⟩
 refine ⟨positive,?_⟩
 change 0<((C.deckDerivative g z).toContinuousLinearMap).det
 rw [selected1022_deck_derivative_readback x d n S hn A i g z hz]
 exact positive
#print axioms selected1022_deck_derivative_readback
#print axioms selected1022_full_deck_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1022
