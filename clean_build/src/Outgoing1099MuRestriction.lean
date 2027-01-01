import Outgoing1099NativeFullMeasure
import Outgoing1099PostingImage
import Outgoing1099PostingSaturation
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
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


open Geometry.GG02 SourceActualCapEvenlyCovered
open scoped ENNReal
open SourceActualIncomingBallNative001
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩


open GG09Selected1061
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

open Geometry.GG02.Outgoing809

open Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983


open Geometry.GG02.Repair809 SourceCornerChartMeasure

open GG08Reentry1030 GG08Reentry1031

theorem outgoing1099_mu_sign_restriction (hn:0<n) (k:Circle)
 (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ)
 (sigma:Measure (CapFilledCarrier x d n)) (nu:Measure ClosedBall4)
 (W:TopologicalSpace.Opens (CapFilledCarrier x d n)) (V:TopologicalSpace.Opens ClosedBall4)
 (phys:ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V)
 (beta:ℝ) (mu:Measure (ActualTwoCapAttachment x d S.completion))
 (original:mu=actualDirectPhysicalMeasure x d S beta nu (incomingActualPhysicalMeasure x d S hn))
 (q:actual962FullPiece x d n) (fixed:capFilledPositiveDeck x d n q.val=q.val):
 let F:=fun z=>Geometry.GP942.Rescue809.outgoingInclusion x d S.completion (actual962PiecePoint x d n q z)
 mu.restrict (F '' outgoing1093Region x d n S hn q)=
 (n:ℝ≥0∞)⁻¹ • Measure.map F (sigma.restrict (outgoing1093Region x d n S hn q)) :=by
 intro F
 let Z:=outgoing1093Region x d n S hn q
 let O:=F '' Z
 have ho:MeasurableSet O:=(outgoing1099_posting_image_open x d n S hn q fixed).measurableSet
 have sub:O⊆actualMeasureOutgoing x d S.completion:=outgoing1099_posting_image_subset x d n S hn q
 have rest:(mu.restrict (actualMeasureOutgoing x d S.completion)).restrict O=mu.restrict O:=by
  rw [Measure.restrict_restrict ho,Set.inter_eq_left.mpr sub]
 have patch:mu.restrict (actualMeasureOutgoing x d S.completion)=
  (n:ℝ≥0∞)⁻¹ • Measure.map F (sigma.restrict (actual962FullPiece x d n)):=
  (outgoing1091_full_patch x d n S hn k g sigma nu W V phys beta mu original).trans
   (outgoing1099_native_full_measure x d n S sigma q)
 have hf:AEMeasurable F (sigma.restrict (actual962FullPiece x d n)):=
  ((Geometry.GP942.Rescue809.outgoingInclusion_open x d S.completion).continuous.comp_continuousOn
   (actual962_piece_point_continuous x d n q)).aemeasurable (outgoing1099_full_open x d n).measurableSet
 have sat:F ⁻¹' O ∩ (actual962FullPiece x d n:Set (CapFilledCarrier x d n))=Z:=by
  rw [Set.inter_comm]
  exact outgoing1099_posting_saturation x d n S hn q fixed
 change mu.restrict O=(n:ℝ≥0∞)⁻¹ • Measure.map F (sigma.restrict Z)
 rw [←rest,patch,Measure.restrict_smul,ae1096_restrict_map hf ho,
  Measure.restrict_restrict' (outgoing1099_full_open x d n).measurableSet,sat]
#print axioms outgoing1099_mu_sign_restriction
end KnotHolonomy.ContractRevision20261117.SourceForward0306
