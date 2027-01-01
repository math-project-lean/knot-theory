import Deck898ActualGerms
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

theorem outgoing898_original_positive_readback (hn:0<n) (a:axisPlane) (δ:ℝ)
 (L:C(axisBox a δ,ActualOutgoingFilledSeam x d n))
 (emb:IsOpenEmbedding (fun q=>(L q).val.2)) (q₀:axisBox a δ)
 (es:Coord 4≃L[ℝ]Model 4) (et:Coord 4≃L[ℝ]E4)
 (deck:∀q,(L (full779_positive n q)).val.2=capFilledPositiveDeck x d n (L q).val.2)
 (q:axisBox a δ) :
 let P:=outgoing884Pair x d n hn a δ L emb q₀ es et
 let J:=outgoing877CoordinateChart x d n hn (outgoing865SameInteriorLift x d n hn L q₀) et
 (L q).val.2∈J.target → (L (full779_positive n q)).val.2∈J.target →
 (native895Inverse es P J ∘ capFilledPositiveDeck x d n ∘ native895Forward es P J)
  (originalBoxPos q)=originalBoxPos (full779_positive n q) := by
 intro P J hq hd
 have f:=outgoing895_literal_maps x d n hn a δ L emb q₀ es et q hq
 have r:=outgoing895_literal_maps x d n hn a δ L emb q₀ es et (full779_positive n q) hd
 change native895Inverse es P J (capFilledPositiveDeck x d n
   (native895Forward es P J (originalBoxPos q)))=_
 rw [f.1,←deck,r.2]

set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology

theorem incoming898_original_positive_readback (hn:0<n) (a:axisPlane) (δ:ℝ)
 (L:C(axisBox a δ,IncomingNativeFilledSeam x d n))
 (emb:IsOpenEmbedding (fun q=>incoming773LiftPoint x d n (L q)))
 (dd:Incoming829DeckData x d n hn L) (q₀:axisBox a δ)
 (es:Coord 4≃L[ℝ]Model 4) (et:Coord 4≃L[ℝ]E4) (q:axisBox a δ) :
 let s:=fun v:axisBox a δ=>es.symm (originalBoxPos v)
 let hs:=es.symm.toHomeomorph.isOpenEmbedding.comp (original786_fullBox_openEmbedding a δ)
 let t:=fun v=>incoming773LiftPoint x d n (L v)
 let J:=incoming872CoordinateChart (t q₀) et
 let P:=coordinate880Partial q₀ s hs t emb J
 t q∈J.target → t (full779_positive n q)∈J.target →
 (native895Inverse es P J ∘ incomingMetricDeck n 1 ∘ native895Forward es P J)
   (originalBoxPos q)=originalBoxPos (full779_positive n q) := by
 intro s hs t J P hq hd
 have deck (v):t (full779_positive n v)=incomingMetricDeck n 1 (t v):=by
   simpa only [Function.iterate_one] using dd.2.1 v 1
 have h:=deck898_same_embedding_readback q₀ s hs t emb es J
   (full779_positive n) (incomingMetricDeck n 1) deck q hq hd
 simpa only [s,ContinuousLinearEquiv.apply_symm_apply] using h
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
