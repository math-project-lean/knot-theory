import OriginalPuncturedWindowFibre
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledDeckSmooth SourceCapMetricBoundaryCoverage
open SourceFiniteCoverQuotientMeasure SourceCornerChartMeasure SourceCapMatchedCollarMetric
open SourceActualCapQuotientNeighborhood
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover SourceActualTwoCapComplement
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006

open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingNativeCapGauge001 SourceActualIncomingNativeDeckIsotropy001
open SourceActualIncomingNativeCapDescent001 SourceActualTwoCapPieceDiffeomorph001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance : BorelSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (BorelSpace ↥(actualTwoCapComplementOpen x d S.completion))
open SourceActualTwoCapDivisor001

open SourceActualSeifertCap SourceCapPuncturedProjection
theorem originalOutgoingOrdinary_eq_filledRelativeOrbit (hn:0<n) (k:Circle)
    (g:∀ _z:CapFilledCarrier x d n,E4→L[ℝ] E4→L[ℝ] ℝ) (sigma:Measure (CapFilledCarrier x d n))
    (nu:Measure ClosedBall4) (W:TopologicalSpace.Opens (CapFilledCarrier x d n)) (V:TopologicalSpace.Opens ClosedBall4)
    (phys:ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V)
    (U:Set (capAttachmentBall x d)) (ou:IsOpen U)
    (u v:outgoingComplementOpen x d) (a b:CapFilledCarrier x d n)
    (ha:capBranchedProjection x d n a=actualOutgoingClosedBallPoint x d u)
    (hb:capBranchedProjection x d n b=actualOutgoingClosedBallPoint x d v):
  letI:=capFilledChartedSpace x d n hn
  letI:=capFilledIsManifold x d n hn
  ambientIntrinsic (𝓡 4) (actualOutgoingMetricTensor x d n hn g) (Subtype.val ⁻¹' U) u v=
  finiteDeckDistance n (capFilledPositiveDeck x d n)
    (ambientIntrinsic (𝓡∂ 4) g (capBranchedProjection x d n ⁻¹' (outgoingAttachmentClosedPoint x d '' U))) a b:=by
  letI:=capFilledChartedSpace x d n hn
  letI:=capFilledIsManifold x d n hn
  let proj:=capBranchedProjection x d n
  let J:=outgoingAttachmentClosedPoint x d
  let j:=actualOutgoingClosedBallPoint x d
  let T:Set (outgoingComplementOpen x d):=Subtype.val ⁻¹' U
  have reg:j '' T⊆capPuncturedBallOpen x d:=by rintro _ ⟨z,_,rfl⟩;exact z.property
  have F:=Outgoing717.original_outgoing_punctured_finite_distance x d n hn g
    (exactR013OutgoingDeck_readback x d n S hn k g sigma nu W V phys)
    (j '' T) reg a b phys.2.2.1
  rw [ha,hb] at F
  refine (originalOrdinaryBall_intrinsic x d n hn g T u v).trans (F.trans ?_)
  have op:IsOpen (proj ⁻¹' (J '' U)):=((outgoingAttachmentClosedPoint_isOpenEmbedding x d).isOpenMap _ ou).preimage (capBranchedProjection_continuous x d n)
  have aoff:a∉range (capBranchInclusion x d n):=by
    apply mt (capBranchedProjection_divisor_iff x d n a).mpr
    rw [ha]
    exact u.property
  apply iInf_congr
  intro f
  let D:=capFilledPositiveDeck x d n
  have ee:proj (D^[f.val] b)=proj b:= (originalFullCapProjection_fiber_iff_orbit x d n hn _ _).mpr ⟨f,rfl⟩
  have off:(D^[f.val] b)∉range (capBranchInclusion x d n):=by
    apply mt (capBranchedProjection_divisor_iff x d n _).mpr
    change (proj (D^[f.val] b)).val∉sourceCapDivisor x d
    rw [ee]
    change (capBranchedProjection x d n b).val∉sourceCapDivisor x d
    rw [hb]
    exact v.property
  rw [show proj ⁻¹' (j '' T)=_ from outgoingPuncturedWindow_preimage x d n U]
  exact outgoing720_actual_global_axisDistance x d n hn g phys.2.1 ⟨_,op⟩ a _ aoff off phys.2.2.1.continuous
#print axioms originalOutgoingOrdinary_eq_filledRelativeOrbit
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
