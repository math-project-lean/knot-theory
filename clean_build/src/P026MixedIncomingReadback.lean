import P026MixedIncomingGlue
import P026MixedIncomingPhysicalFrame
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 15000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedIncomingReadback
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG02 Window812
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

open P026MixedIncomingBase P026GG28ArrowLocality P026GG28IncomingDeck
open ASDCharacteristicNumbers Filter
open Geometry.GG02.Incoming809

open P026GG28RetainedGlobal GG08Reentry1035
open SourceActualTwoCapEndFrame SourceActualTwoCapEndFrameSmooth



open Geometry.GG26CanonicalFibre
open P026MixedIncomingData P026MixedIncomingOperators P026MixedIncomingAxisRead
open P026MixedIncomingRegular P026MixedIncomingReference P026GG28MixedPhysical GG28Construction
variable {x d n S} {hn : 0 < n} {β : ℝ} {p : Completion.Surface d.disk}
  {bp : retained949Domain x d n S p} {center : incomingCapBall}
  (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (D5 : GG05Data x d n S hn g β)
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (hPositive : PositiveNormalConvention S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D20 : GG20Data x d S anchor)
  (A : FixedArrow x d n S hn β p bp center)

variable [NeZero n]
local instance : NormedAddCommGroup (V S hS hAb anchor →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (V S hS hAb anchor →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (AdjointModel →L[ℝ] V S hS hAb anchor) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (AdjointModel →L[ℝ] V S hS hAb anchor) :=
  ContinuousLinearMap.toNormedSpace


open P026MixedIncomingGlue

theorem transition_inverse_regular (u : E4) (hu : u ∈ A.base.source) (hr : u ∈ A.regularSet)
    (v : V S hS hAb anchor) :
    (transition g D5 hS hAb hPositive anchor hR D20 A u).symm v =
      regularOperator x d S hS hAb anchor hR p (A.gauge.symm u) (A.capPoint u hu hr) v := by
  rw [transition_regular g D5 hS hAb hPositive anchor hR D20 A u hu hr]
  exact regularEquiv_inverse_apply hS hAb anchor hR A u hu hr v

/-- The full arrow reads the same original incoming physical frame, with
only the proved equality of the actual base points used for transport. -/
theorem transition_inverse_physical (u : E4) (hu : u ∈ A.base.source) (hr : u ∈ A.regularSet)
    (r : A.RegularPair u) (v : V S hS hAb anchor) :
    (transition g D5 hS hAb hPositive anchor hR D20 A u).symm v =
      (S.atlas.charts p).fiberIsometry r.source
        (r.base_eq ▸ P026MixedIncomingPhysical.physicalFrame x d S hS hAb anchor hR
          (p012IncomingRegularParameter x d n r.seam r.regular) v) := by
  have hq : SourceActualIncomingRadialProjection001.incomingAttachmentComplementPoint x d
      (p012IncomingRegularParameter x d n r.seam r.regular) = A.capPoint u hu hr :=
    (p012IncomingRegularParameter_cap x d r.seam r.regular).trans (A.regularPair_cap u hu hr r)
  have h := regularOperator_physical_read x d S hS hAb anchor hR p
    (p012IncomingRegularParameter x d n r.seam r.regular) r.source r.base_eq v
  rw [hq] at h
  rw [transition_inverse_regular g D5 hS hAb hPositive anchor hR D20 A u hu hr]
  exact (congrArg (fun t => regularOperator x d S hS hAb anchor hR p t (A.capPoint u hu hr) v)
    r.source_value.symm).trans h

theorem transition_inverse_bracket_regular (u : E4) (hu : u ∈ A.base.source) (hr : u ∈ A.regularSet)
    (v w : V S hS hAb anchor) :
    (transition g D5 hS hAb hPositive anchor hR D20 A u).symm (originalFibreBracket v w) =
      nativeBracket ((transition g D5 hS hAb hPositive anchor hR D20 A u).symm v)
        ((transition g D5 hS hAb hPositive anchor hR D20 A u).symm w) := by
  simp only [transition_inverse_regular g D5 hS hAb hPositive anchor hR D20 A u hu hr]
  exact regularOperator_bracket x d S hS hAb anchor hR p (A.sourcePoint u hu hr)
    (A.sourcePoint_in_end u hu hr) (A.capPoint u hu hr) v w

theorem transition_inverse_bracket (u : E4) (hu : u ∈ A.base.source)
    (v w : V S hS hAb anchor) :
    (transition g D5 hS hAb hPositive anchor hR D20 A u).symm (originalFibreBracket v w) =
      nativeBracket ((transition g D5 hS hAb hPositive anchor hR D20 A u).symm v)
        ((transition g D5 hS hAb hPositive anchor hR D20 A u).symm w) := by
  let E := transition g D5 hS hAb hPositive anchor hR D20 A
  have hc (a : V S hS hAb anchor) : ContinuousOn (fun y => (E y).symm a) A.base.source :=
    (transition_inverse_smooth g D5 hS hAb hPositive anchor hR D20 A).continuousOn.clm_apply continuousOn_const
  have hb : ContinuousOn (fun y => nativeBracket ((E y).symm v) ((E y).symm w)) A.base.source :=
    (nativeBracket.continuous.comp_continuousOn (hc v)).clm_apply (hc w)
  have he : EqOn (fun y => (E y).symm (originalFibreBracket v w))
      (fun y => nativeBracket ((E y).symm v) ((E y).symm w)) (A.base.source ∩ A.regularSet) := by
    intro y hy
    exact transition_inverse_bracket_regular g D5 hS hAb hPositive anchor hR D20 A y hy.1 hy.2 v w
  have hd : A.base.source ⊆ closure (A.base.source ∩ A.regularSet) :=
    fun y hy => A.base.open_source.inter_closure ⟨hy,A.regularSet_dense y⟩
  exact he.of_subset_closure (hc (originalFibreBracket v w)) hb inter_subset_left hd hu

theorem transition_bracket (u : E4) (hu : u ∈ A.base.source) (v w : AdjointModel) :
    transition g D5 hS hAb hPositive anchor hR D20 A u (nativeBracket v w) =
      originalFibreBracket (transition g D5 hS hAb hPositive anchor hR D20 A u v)
        (transition g D5 hS hAb hPositive anchor hR D20 A u w) := by
  apply (transition g D5 hS hAb hPositive anchor hR D20 A u).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply,
    transition_inverse_bracket g D5 hS hAb hPositive anchor hR D20 A u hu,
    LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.symm_apply_apply]

theorem transition_orientation (u : E4) (hu : u ∈ A.base.source) (v : Fin 3 → AdjointModel) :
    capOrientation S hS hAb anchor (fun j => transition g D5 hS hAb hPositive anchor hR D20 A u (v j)) =
      nativeOrientation v := by
  rw [capOrientation_original,nativeOrientation_metric_bracket]
  change (1/2 : ℝ) * inner ℝ
    (originalFibreBracket (transition g D5 hS hAb hPositive anchor hR D20 A u (v 0))
      (transition g D5 hS hAb hPositive anchor hR D20 A u (v 1)))
    (transition g D5 hS hAb hPositive anchor hR D20 A u (v 2)) = _
  rw [← transition_bracket g D5 hS hAb hPositive anchor hR D20 A u hu,
    (transition g D5 hS hAb hPositive anchor hR D20 A u).inner_map_map]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedIncomingReadback
