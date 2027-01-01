import Axis903PhysicalFixed
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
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
attribute [local reducible] ActualOutgoingFilledSeam punctBox axisPlane axisBox fullDisk
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff



open GC03 GC06

open SourceActualIncomingMetricDeck001




theorem outgoing903_same_L_axis_neighborhood (hn:0<n) (a:axisPlane) (δ:ℝ)
 (L:C(axisBox a δ,ActualOutgoingFilledSeam x d n))
 (emb:IsOpenEmbedding (fun q=>(L q).val.2))
 (deck:∀q,(L (full779_positive n q)).val.2=capFilledPositiveDeck x d n (L q).val.2)
 (q₀:axisBox a δ) (axis:q₀.2.val=0)
 (es:Coord 4≃L[ℝ]Model 4) (et:Coord 4≃L[ℝ]E4)
 (A:Set (Coord 4)) (oA:IsOpen A) (center:es.symm (originalBoxPos q₀)∈A) :
 letI:=capFilledChartedSpace x d n hn
 let P:=outgoing884Pair x d n hn a δ L emb q₀ es et
 let J:=outgoing877CoordinateChart x d n hn (outgoing865SameInteriorLift x d n hn L q₀) et
 A⊆P.source → MapsTo P A J.source →
 ContDiffOn ℝ ∞ P A → ContDiffOn ℝ ∞ P.symm (P '' A) →
 ∃A':Set (Coord 4),IsOpen A' ∧ es.symm (originalBoxPos q₀)∈A' ∧ A'⊆A ∧
 ∀v∈A',capFilledPositiveDeck x d n (native895Forward es P J (es v))∈J '' (P '' A) ∧
 Deck898Germ (𝓡∂4) (native895Forward es P J) (native895Inverse es P J)
  (capFilledPositiveDeck x d n) (es v) := by
 letI:=capFilledChartedSpace x d n hn
 intro P J sub maps sp sip
 have mem:(L q₀).val.2∈J.target:=
   outgoing877_chart_center_mem x d n hn (outgoing865SameInteriorLift x d n hn L q₀) et
 have fy:= (outgoing895_literal_maps x d n hn a δ L emb q₀ es et q₀ mem).1
 have fix:capFilledPositiveDeck x d n
   (native895Forward es P J (es (es.symm (originalBoxPos q₀))))=
   native895Forward es P J (es (es.symm (originalBoxPos q₀))):=by
   rw [es.apply_symm_apply,fy]
   exact outgoing903_axis_physical_fixed x d n a δ L deck q₀ axis
 have cj:=outgoing877_coordinate_smooth_infty x d n hn (outgoing865SameInteriorLift x d n hn L q₀) et
 exact axis903_fixed_native_neighborhood (𝓡∂4) es P J A oA sub maps sp sip cj.1 cj.2
  _ (capFilledPositiveDeck_smooth x d n hn) _ center fix

set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology

theorem incoming903_same_L_axis_neighborhood (hn:0<n) (a:axisPlane) (δ:ℝ)
 (L:C(axisBox a δ,IncomingNativeFilledSeam x d n))
 (emb:IsOpenEmbedding (fun q=>incoming773LiftPoint x d n (L q)))
 (dd:Incoming829DeckData x d n hn L) (q₀:axisBox a δ) (axis:q₀.2.val=0)
 (es:Coord 4≃L[ℝ]Model 4) (et:Coord 4≃L[ℝ]E4)
 (A:Set (Coord 4)) (oA:IsOpen A) (center:es.symm (originalBoxPos q₀)∈A) :
 let s:=fun v:axisBox a δ=>es.symm (originalBoxPos v)
 let hs:=es.symm.toHomeomorph.isOpenEmbedding.comp (original786_fullBox_openEmbedding a δ)
 let t:=fun v=>incoming773LiftPoint x d n (L v)
 let J:=incoming872CoordinateChart (t q₀) et
 let P:=coordinate880Partial q₀ s hs t emb J
 A⊆P.source → MapsTo P A J.source →
 ContDiffOn ℝ ∞ P A → ContDiffOn ℝ ∞ P.symm (P '' A) →
 ∃A':Set (Coord 4),IsOpen A' ∧ es.symm (originalBoxPos q₀)∈A' ∧ A'⊆A ∧
 ∀v∈A',incomingMetricDeck n 1 (native895Forward es P J (es v))∈J '' (P '' A) ∧
 Deck898Germ 𝓘(ℝ,E4) (native895Forward es P J) (native895Inverse es P J)
  (incomingMetricDeck n 1) (es v) := by
 intro s hs t J P sub maps sp sip
 have mem:t q₀∈J.target:=by
   change t q₀∈(incoming863InverseChart (t q₀)).target ∧
     (incoming863InverseChart (t q₀)).symm (t q₀)∈et.toHomeomorph.toOpenPartialHomeomorph.target
   constructor
   · rw [(incoming863_chart_geometry (t q₀)).2.1];trivial
   · trivial
 have fw:=coordinate880_forward_readback q₀ s hs t emb J q₀ mem
 have fy:native895Forward es P J (es (es.symm (originalBoxPos q₀)))=t q₀:=by
   simp only [native895Forward,es.symm_apply_apply]
   rw [fw.2.1,J.right_inv mem]
 have fix:incomingMetricDeck n 1
   (native895Forward es P J (es (es.symm (originalBoxPos q₀))))=
   native895Forward es P J (es (es.symm (originalBoxPos q₀))):=by
   rw [fy]
   exact incoming903_axis_physical_fixed x d n hn a δ L dd q₀ axis
 have cj:=incoming882_chart_infinite (t q₀) et
 exact axis903_fixed_native_neighborhood 𝓘(ℝ,E4) es P J A oA sub maps sp sip cj.1 cj.2
   _ (incomingMetricDeck n 1).contMDiff _ center fix
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
