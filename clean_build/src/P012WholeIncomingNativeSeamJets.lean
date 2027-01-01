import P012WholeIncomingPhysicalRegularity
import P012IncomingNativeSeamJets

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open Set Function Filter Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG25Canonical Geometry.GG01 Geometry.GG02 Geometry.GG13 Geometry.GG17
open Geometry.GG26CanonicalFibre Geometry.GG14 Geometry.GG16 Window812
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ASDNormalConventions

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (hPositive : PositiveNormalConvention S) (anchor : Circle)
  (D20 : GG20Data x d S anchor)
  (g : ∀ _z : CapFilledCarrier x d n,
    KnotHolonomy.Dots.SharedGeometry.E4 →L[ℝ] KnotHolonomy.Dots.SharedGeometry.E4 →L[ℝ] ℝ)
  (β : ℝ) (D5 : GG05Data x d n S (NeZero.pos n) g β)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (s : Completion.Surface d.disk) {a : axisPlane}
  (N : P012IncomingSelection x d S s a)
  (D : P012IncomingAxisFrame x d S hS anchor hR hAb s a N.radius N.L)

/-- The joint operator is the actual whole GG27 body in the original physical
coordinates. Its local regularity uses only the point's original beta bound. -/
def incomingWholeNativeFrameOperator (z : Model 4 × V S hS hAb anchor) : AdjointModel :=
  incomingWholePhysicalRepresentative x d S hS hAb hPositive anchor D20 g β D5 hR s D z.2 z.1

/-- The inverse operator directly calls the true inverse of the same whole
physical frame, with its original physical coordinate argument. -/
def incomingWholeNativeInverseOperator (z : Model 4 × AdjointModel) : V S hS hAb anchor :=
  incomingWholePhysicalInverseRepresentative x d S hS hAb hPositive anchor D20 g β D5 hR s D z.2 z.1

theorem incomingWholeNativeFrameOperator_smooth :
    ContDiffOn ℝ ∞
      (incomingWholeNativeFrameOperator x d S hS hAb hPositive anchor D20 g β D5 hR s N D)
      (D.originalClockDomain x d S hS anchor hR hAb s β ×ˢ univ) := by
  intro z hz
  obtain ⟨ht,hb⟩ := hz.1
  exact (GG27WholeOriginalFrame_incoming_physical_joint_smooth_and_jets
    x d S hS hAb hPositive anchor D20 g β D5 hR s D 0 z.1 ht hb z.2).1.contDiffWithinAt

theorem incomingWholeNativeInverseOperator_smooth :
    ContDiffOn ℝ ∞
      (incomingWholeNativeInverseOperator x d S hS hAb hPositive anchor D20 g β D5 hR s N D)
      (D.originalClockDomain x d S hS anchor hR hAb s β ×ˢ univ) := by
  intro z hz
  obtain ⟨ht,hb⟩ := hz.1
  exact (GG27WholeOriginalFrame_incoming_physical_inverse_joint_smooth_and_jets
    x d S hS hAb hPositive anchor D20 g β D5 hR s D 0 z.1 ht hb z.2).1.contDiffWithinAt

/-- The actual native source restricted to precisely the original open
beta-collar. No assertion that the entire supplied native window lies below
beta is made or needed. -/
def incomingWholeNativeSeamSource (t : Model 4)
    (ht : t∈Metric.ball (a : Model 4) D.radius) : Set (GC03.Coord 4) :=
  P012NativeChartSeam.sourceDomain original891SourceFrame
    (N.nativeDomain (D.selectedCoordinate N t ht))
    (D.originalClockDomain x d S hS anchor hR hAb s β)

def incomingWholeNativeSeamTarget (t : Model 4)
    (ht : t∈Metric.ball (a : Model 4) D.radius) : Set (GC03.Coord 4) :=
  P012NativeChartSeam.targetDomain original891SourceFrame
    (N.seamPair (D.selectedCoordinate N t ht))
    (N.nativeDomain (D.selectedCoordinate N t ht))
    (D.originalClockDomain x d S hS anchor hR hAb s β)

def incomingWholeRetainedNativeFrame : GC03.Coord 4 × V S hS hAb anchor → AdjointModel :=
  P012NativeChartSeam.retainedRepresentative original891SourceFrame
    (incomingWholeNativeFrameOperator x d S hS hAb hPositive anchor D20 g β D5 hR s N D)

def incomingWholeCapNativeFrame (t : Model 4)
    (ht : t∈Metric.ball (a : Model 4) D.radius) : GC03.Coord 4 × V S hS hAb anchor → AdjointModel :=
  P012NativeChartSeam.capRepresentative original891SourceFrame
    (N.seamPair (D.selectedCoordinate N t ht)) (N.seamChart (D.selectedCoordinate N t ht))
    (incomingWholeNativeFrameOperator x d S hS hAb hPositive anchor D20 g β D5 hR s N D)

def incomingWholeCapNativeFramePullback (t : Model 4)
    (ht : t∈Metric.ball (a : Model 4) D.radius) : GC03.Coord 4 × V S hS hAb anchor → AdjointModel :=
  P012NativeChartSeam.capPulledBack original891SourceFrame
    (N.seamPair (D.selectedCoordinate N t ht)) (N.seamChart (D.selectedCoordinate N t ht))
    (incomingWholeNativeFrameOperator x d S hS hAb hPositive anchor D20 g β D5 hR s N D)

def incomingWholeRetainedNativeInverse : GC03.Coord 4 × AdjointModel → V S hS hAb anchor :=
  P012NativeChartSeam.retainedRepresentative original891SourceFrame
    (incomingWholeNativeInverseOperator x d S hS hAb hPositive anchor D20 g β D5 hR s N D)

def incomingWholeCapNativeInverse (t : Model 4)
    (ht : t∈Metric.ball (a : Model 4) D.radius) : GC03.Coord 4 × AdjointModel → V S hS hAb anchor :=
  P012NativeChartSeam.capRepresentative original891SourceFrame
    (N.seamPair (D.selectedCoordinate N t ht)) (N.seamChart (D.selectedCoordinate N t ht))
    (incomingWholeNativeInverseOperator x d S hS hAb hPositive anchor D20 g β D5 hR s N D)

def incomingWholeCapNativeInversePullback (t : Model 4)
    (ht : t∈Metric.ball (a : Model 4) D.radius) : GC03.Coord 4 × AdjointModel → V S hS hAb anchor :=
  P012NativeChartSeam.capPulledBack original891SourceFrame
    (N.seamPair (D.selectedCoordinate N t ht)) (N.seamChart (D.selectedCoordinate N t ht))
    (incomingWholeNativeInverseOperator x d S hS hAb hPositive anchor D20 g β D5 hR s N D)

theorem incomingWholeNativeSeam_open (t : Model 4)
    (ht : t∈Metric.ball (a : Model 4) D.radius) :
    IsOpen (incomingWholeNativeSeamSource x d S hS hAb anchor β hR s N D t ht) ∧
    IsOpen (incomingWholeNativeSeamTarget x d S hS hAb anchor β hR s N D t ht) := by
  have four := N.nativeFourCoordinates (D.selectedCoordinate N t ht)
  have openβ := D.originalClockDomain_isOpen x d S hS anchor hR hAb s β
  exact ⟨P012NativeChartSeam.sourceDomain_isOpen original891SourceFrame _ _ four.1 openβ,
    P012NativeChartSeam.targetDomain_isOpen original891SourceFrame
      (N.seamPair (D.selectedCoordinate N t ht)) _ _ four.1 openβ four.2.2.1⟩

theorem incomingWholeNativeSeam_center (t : Model 4)
    (ht : t∈Metric.ball (a : Model 4) D.radius)
    (below : (D.nativePoint x d S hS anchor hR hAb s t ht).val.1.2.val<β) :
    original891SourceFrame.symm t∈
      incomingWholeNativeSeamSource x d S hS hAb anchor β hR s N D t ht := by
  constructor
  · exact (D.original_native_seam_center N t ht).1
  · change original891SourceFrame (original891SourceFrame.symm t)∈
      D.originalClockDomain x d S hS anchor hR hAb s β
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨ht,below⟩

/-- The entire actual target consists of points of the same original full L,
with its original clock below beta. The equality identifies the literal cap
map rather than replacing it by a coordinate model. -/
theorem incomingWholeNativeSeam_actual_target (t : Model 4)
    (ht : t∈Metric.ball (a : Model 4) D.radius) (v : GC03.Coord 4)
    (hv : v∈incomingWholeNativeSeamTarget x d S hS hAb anchor β hR s N D t ht) :
    ∃ (w : Model 4) (hw : w∈Metric.ball (a : Model 4) D.radius),
      (D.nativePoint x d S hS anchor hR hAb s w hw).val.1.2.val<β ∧
      N.seamChart (D.selectedCoordinate N t ht) v=
        incoming773LiftPoint x d n (D.nativePoint x d S hS anchor hR hAb s w hw) ∧
      D.nativePoint x d S hS anchor hR hAb s w hw=N.L (D.selectedCoordinate N w hw) := by
  obtain ⟨u,hu,rfl⟩ := hv
  obtain ⟨hw,hb⟩ := hu.2
  exact ⟨original891SourceFrame u,hw,hb,
    D.original_native_source_actual_cap N t ht u ⟨hu.1,hw⟩,
    (D.selectedCoordinate_native N (original891SourceFrame u) hw).symm⟩

/-- Both physical frame expressions directly use the same whole GG27 body
at every original beta-domain source point. -/
theorem incomingWholeNativeSeam_actual_frame_read (t : Model 4)
    (ht : t∈Metric.ball (a : Model 4) D.radius) (u : GC03.Coord 4)
    (hu : u∈incomingWholeNativeSeamSource x d S hS hAb anchor β hR s N D t ht)
    (w : V S hS hAb anchor) :
    incomingWholeCapNativeFrame x d S hS hAb hPositive anchor D20 g β D5 hR s N D t ht
        (N.seamPair (D.selectedCoordinate N t ht) u,w)=
      incomingWholeRetainedNativeFrame x d S hS hAb hPositive anchor D20 g β D5 hR s N D (u,w) :=
  by
  have same := P012NativeChartSeam.same_on_overlap original891SourceFrame
    (N.seamPair (D.selectedCoordinate N t ht)) (N.seamChart (D.selectedCoordinate N t ht))
    (N.nativeDomain (D.selectedCoordinate N t ht))
    (D.originalClockDomain x d S hS anchor hR hAb s β)
    (N.nativeLeftInv (D.selectedCoordinate N t ht))
    (incomingWholeNativeFrameOperator x d S hS hAb hPositive anchor D20 g β D5 hR s N D)
    (show (u,w)∈_ from ⟨hu,mem_univ _⟩)
  simpa only [incomingWholeCapNativeFrame,incomingWholeRetainedNativeFrame,
    P012NativeChartSeam.capPulledBack] using same

theorem incomingWholeNativeSeam_actual_inverse_read (t : Model 4)
    (ht : t∈Metric.ball (a : Model 4) D.radius) (u : GC03.Coord 4)
    (hu : u∈incomingWholeNativeSeamSource x d S hS hAb anchor β hR s N D t ht)
    (A : AdjointModel) :
    incomingWholeCapNativeInverse x d S hS hAb hPositive anchor D20 g β D5 hR s N D t ht
        (N.seamPair (D.selectedCoordinate N t ht) u,A)=
      incomingWholeRetainedNativeInverse x d S hS hAb hPositive anchor D20 g β D5 hR s N D (u,A) :=
  by
  have same := P012NativeChartSeam.same_on_overlap original891SourceFrame
    (N.seamPair (D.selectedCoordinate N t ht)) (N.seamChart (D.selectedCoordinate N t ht))
    (N.nativeDomain (D.selectedCoordinate N t ht))
    (D.originalClockDomain x d S hS anchor hR hAb s β)
    (N.nativeLeftInv (D.selectedCoordinate N t ht))
    (incomingWholeNativeInverseOperator x d S hS hAb hPositive anchor D20 g β D5 hR s N D)
    (show (u,A)∈_ from ⟨hu,mem_univ _⟩)
  simpa only [incomingWholeCapNativeInverse,incomingWholeRetainedNativeInverse,
    P012NativeChartSeam.capPulledBack] using same

/-- Genuine joint smoothness of the actual whole physical frame and true
inverse on the same original native source and target in the beta collar. -/
theorem GG27WholeOriginalFrame_incoming_native_joint_smooth (t : Model 4)
    (ht : t∈Metric.ball (a : Model 4) D.radius) :
    ContDiffOn ℝ ∞
      (incomingWholeRetainedNativeFrame x d S hS hAb hPositive anchor D20 g β D5 hR s N D)
      (incomingWholeNativeSeamSource x d S hS hAb anchor β hR s N D t ht ×ˢ univ) ∧
    ContDiffOn ℝ ∞
      (incomingWholeCapNativeFrame x d S hS hAb hPositive anchor D20 g β D5 hR s N D t ht)
      (incomingWholeNativeSeamTarget x d S hS hAb anchor β hR s N D t ht ×ˢ univ) ∧
    ContDiffOn ℝ ∞
      (incomingWholeRetainedNativeInverse x d S hS hAb hPositive anchor D20 g β D5 hR s N D)
      (incomingWholeNativeSeamSource x d S hS hAb anchor β hR s N D t ht ×ˢ univ) ∧
    ContDiffOn ℝ ∞
      (incomingWholeCapNativeInverse x d S hS hAb hPositive anchor D20 g β D5 hR s N D t ht)
      (incomingWholeNativeSeamTarget x d S hS hAb anchor β hR s N D t ht ×ˢ univ) := by
  have four := N.nativeFourCoordinates (D.selectedCoordinate N t ht)
  have inv := N.nativeLeftInv (D.selectedCoordinate N t ht)
  have sm := incomingWholeNativeFrameOperator_smooth x d S hS hAb hPositive anchor D20 g β D5 hR s N D
  have si := incomingWholeNativeInverseOperator_smooth x d S hS hAb hPositive anchor D20 g β D5 hR s N D
  exact ⟨P012NativeChartSeam.retained_joint_smooth original891SourceFrame _ _ _ sm,
    P012NativeChartSeam.cap_joint_smooth original891SourceFrame
      (N.seamPair (D.selectedCoordinate N t ht)) (N.seamChart (D.selectedCoordinate N t ht))
      _ _ four.2.2.1 four.2.2.2.2.1 inv _ sm,
    P012NativeChartSeam.retained_joint_smooth original891SourceFrame _ _ _ si,
    P012NativeChartSeam.cap_joint_smooth original891SourceFrame
      (N.seamPair (D.selectedCoordinate N t ht)) (N.seamChart (D.selectedCoordinate N t ht))
      _ _ four.2.2.1 four.2.2.2.2.1 inv _ si⟩

/-- Every finite mixed seam jet differentiates the actual whole physical
frame itself. Only the center's original beta inequality is an input. -/
theorem GG27WholeOriginalFrame_incoming_all_native_frame_jets
    (order : ℕ) (t : Model 4) (ht : t∈Metric.ball (a : Model 4) D.radius)
    (below : (D.nativePoint x d S hS anchor hR hAb s t ht).val.1.2.val<β)
    (v : V S hS hAb anchor) :
    ContDiffAt ℝ ∞
      (incomingWholeCapNativeFramePullback x d S hS hAb hPositive anchor D20 g β D5 hR s N D t ht)
      (original891SourceFrame.symm t,v) ∧
    ContDiffAt ℝ ∞
      (incomingWholeRetainedNativeFrame x d S hS hAb hPositive anchor D20 g β D5 hR s N D)
      (original891SourceFrame.symm t,v) ∧
    iteratedFDeriv ℝ order
      (incomingWholeCapNativeFramePullback x d S hS hAb hPositive anchor D20 g β D5 hR s N D t ht)
      (original891SourceFrame.symm t,v)=
    iteratedFDeriv ℝ order
      (incomingWholeRetainedNativeFrame x d S hS hAb hPositive anchor D20 g β D5 hR s N D)
      (original891SourceFrame.symm t,v) :=
  P012NativeChartSeam.all_mixed_jets original891SourceFrame
    (N.seamPair (D.selectedCoordinate N t ht)) (N.seamChart (D.selectedCoordinate N t ht)) _ _
    (N.nativeFourCoordinates (D.selectedCoordinate N t ht)).1
    (D.originalClockDomain_isOpen x d S hS anchor hR hAb s β)
    (N.nativeLeftInv (D.selectedCoordinate N t ht)) _
    (incomingWholeNativeFrameOperator_smooth x d S hS hAb hPositive anchor D20 g β D5 hR s N D)
    order _ (incomingWholeNativeSeam_center x d S hS hAb anchor β hR s N D t ht below) v

theorem GG27WholeOriginalFrame_incoming_all_native_inverse_jets
    (order : ℕ) (t : Model 4) (ht : t∈Metric.ball (a : Model 4) D.radius)
    (below : (D.nativePoint x d S hS anchor hR hAb s t ht).val.1.2.val<β)
    (A : AdjointModel) :
    ContDiffAt ℝ ∞
      (incomingWholeCapNativeInversePullback x d S hS hAb hPositive anchor D20 g β D5 hR s N D t ht)
      (original891SourceFrame.symm t,A) ∧
    ContDiffAt ℝ ∞
      (incomingWholeRetainedNativeInverse x d S hS hAb hPositive anchor D20 g β D5 hR s N D)
      (original891SourceFrame.symm t,A) ∧
    iteratedFDeriv ℝ order
      (incomingWholeCapNativeInversePullback x d S hS hAb hPositive anchor D20 g β D5 hR s N D t ht)
      (original891SourceFrame.symm t,A)=
    iteratedFDeriv ℝ order
      (incomingWholeRetainedNativeInverse x d S hS hAb hPositive anchor D20 g β D5 hR s N D)
      (original891SourceFrame.symm t,A) :=
  P012NativeChartSeam.all_mixed_jets original891SourceFrame
    (N.seamPair (D.selectedCoordinate N t ht)) (N.seamChart (D.selectedCoordinate N t ht)) _ _
    (N.nativeFourCoordinates (D.selectedCoordinate N t ht)).1
    (D.originalClockDomain_isOpen x d S hS anchor hR hAb s β)
    (N.nativeLeftInv (D.selectedCoordinate N t ht)) _
    (incomingWholeNativeInverseOperator_smooth x d S hS hAb hPositive anchor D20 g β D5 hR s N D)
    order _ (incomingWholeNativeSeam_center x d S hS hAb anchor β hR s N D t ht below) A

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.incomingWholeNativeSeam_actual_target
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.GG27WholeOriginalFrame_incoming_native_joint_smooth
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.GG27WholeOriginalFrame_incoming_all_native_frame_jets
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.GG27WholeOriginalFrame_incoming_all_native_inverse_jets
