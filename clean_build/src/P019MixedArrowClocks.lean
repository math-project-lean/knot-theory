import P019ClockCoverageData
import P019RetainedNative
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P019MixedArrowClocks
open GP041070 GP041071 GP041072 GP031055 GP031059
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Geometry.SurfaceLocalGeometry
local notation "V2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓡 2
local notation "I4" => 𝓡 4
open SourceActualTwoCapDivisor001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045ReadbackV2
universe u
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open SourceActualIncomingBallNative001 SourceNativeComplexCover
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031060
open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809 Geometry.GG02.FullFamily809
open Geometry.GG06.Rescue809
open KnotHolonomy.FullContracts20261013.ASDGeometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031062
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031063
open Geometry.GG02.Outgoing809
open SourceCapBranchedCarrier SourceActualCapCyclicCover SourceActualCapNormalCharts
open GP031057 GP031065 GP031061
variable (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
variable (D7 : GG07Data x d n S hn)
local instance : ChartedSpace V2 (OriginalSigma x d S.completion) := originalSigmaChartedSpace x d S.completion
local instance : ChartedSpace V4 (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion

open GP031067Consumer GP041075 GP041078
open P019NormalBundle P019NormalIncomingCalibration
open TE09NormalDensity
variable (P : GP03Data x d n S hn D7)

open P019OutgoingClock P019OutgoingClockQuotient P019NormalOutgoingCalibration
open KnotHolonomy.Dots.Development.ReferenceConnection
open SourceActualCapLocalNativeTube SourceCapNativeTubeDiffeomorph
open KnotHolonomy.Topology.CircleFundamentalGroup


open P019Clock P019RetainedNative

/-- The actual image of the incoming physical piece, before choosing any
finite D7 slot. -/
def incomingPhysicalImage : Set (ActualTwoCapAttachment x d S.completion) :=
  Set.range (Geometry.GP942.Rescue809.incomingInclusion x d S.completion)

/-- Original incoming normal coordinate read through its actual injective
physical inclusion. It is defined only on that physical image. -/
def incomingPhysicalReadout (y : incomingPhysicalImage x d n S) : ℂ :=
  incomingNormalCoordinate y.property.choose.val

theorem incomingPhysicalReadout_of_point (p : incomingCapBall) :
    incomingPhysicalReadout x d n S
      ⟨Geometry.GP942.Rescue809.incomingInclusion x d S.completion p, ⟨p, rfl⟩⟩ =
      incomingNormalCoordinate p.val := by
  let y : incomingPhysicalImage x d n S :=
    ⟨Geometry.GP942.Rescue809.incomingInclusion x d S.completion p, ⟨p, rfl⟩⟩
  have he : y.property.choose = p :=
    (incomingInclusion_open x d S.completion).injective y.property.choose_spec
  exact congrArg (fun q : incomingCapBall => incomingNormalCoordinate q.val) he

theorem incomingPhysicalReadout_original_projection (p : incomingCapBall) :
    incomingPhysicalReadout x d n S
      ⟨Geometry.GP942.Rescue809.incomingInclusion x d S.completion (incomingNativeBallMap n p),
        ⟨incomingNativeBallMap n p, rfl⟩⟩ =
      nativeComplexCover n (incomingNormalCoordinate p.val) := by
  rw [incomingPhysicalReadout_of_point]
  exact incomingNativeCover_normal n p.val

def outgoingPhysicalLocal (p : CapSurface x) :=
  {q : capSmoothLocalTubeImage x d p // q.val.val ∈ capAttachmentBall x d}

def outgoingLocalInX (p : CapSurface x) (q : outgoingPhysicalLocal x d p) :
    ActualTwoCapAttachment x d S.completion :=
  outgoingInclusion x d S.completion ⟨q.val.val.val, q.property⟩

theorem outgoingLocalInX_injective (p : CapSurface x) :
    Injective (outgoingLocalInX x d n S p) := by
  intro a b he
  have h : a.val.val.val = b.val.val.val :=
    congrArg (fun t : capAttachmentBall x d => t.val)
      ((outgoingInclusion_open x d S.completion).injective he)
  exact Subtype.ext (Subtype.ext (Subtype.ext h))

def outgoingPhysicalImage (p : CapSurface x) : Set (ActualTwoCapAttachment x d S.completion) :=
  Set.range (outgoingLocalInX x d n S p)

/-- Original outgoing tube inverse readout, defined on the actual physical
portion of its local tube image. -/
def outgoingPhysicalReadout (p : CapSurface x) (y : outgoingPhysicalImage x d n S p) : ℂ :=
  physicalClock x d p y.property.choose.val

theorem outgoingPhysicalReadout_of_point (p : CapSurface x) (q : outgoingPhysicalLocal x d p) :
    outgoingPhysicalReadout x d n S p ⟨outgoingLocalInX x d n S p q, ⟨q, rfl⟩⟩ =
      physicalClock x d p q.val := by
  let y : outgoingPhysicalImage x d n S p := ⟨outgoingLocalInX x d n S p q, ⟨q, rfl⟩⟩
  have he : y.property.choose = q := outgoingLocalInX_injective x d n S p y.property.choose_spec
  exact congrArg (fun q' : outgoingPhysicalLocal x d p => physicalClock x d p q'.val) he

def outgoingProjectionReadoutPoint (p : CapSurface x) (a : CapFullChartDomain x d p)
    (hphysical : (projectionInTube x d n p a).val.val ∈ capAttachmentBall x d) :
    outgoingPhysicalImage x d n S p :=
  ⟨outgoingLocalInX x d n S p ⟨projectionInTube x d n p a, hphysical⟩,
    ⟨⟨projectionInTube x d n p a, hphysical⟩, rfl⟩⟩

theorem outgoingPhysicalReadout_original_projection (p : CapSurface x)
    (a : CapFullChartDomain x d p)
    (hphysical : (projectionInTube x d n p a).val.val ∈ capAttachmentBall x d) :
    outgoingPhysicalReadout x d n S p (outgoingProjectionReadoutPoint x d n S p a hphysical) =
      nativeComplexCover n (normalComplexCLM a.2.val) := by
  unfold outgoingProjectionReadoutPoint
  rw [outgoingPhysicalReadout_of_point]
  exact original_cap_projection_clock x d n p a

theorem outgoingPhysicalReadout_original_radius (p : CapSurface x)
    (a : CapFullChartDomain x d p)
    (hphysical : (projectionInTube x d n p a).val.val ∈ capAttachmentBall x d) :
    ‖outgoingPhysicalReadout x d n S p (outgoingProjectionReadoutPoint x d n S p a hphysical)‖ =
      ‖normalComplexCLM a.2.val‖ := by
  rw [outgoingPhysicalReadout_original_projection, nativeComplexCover_norm]

theorem outgoingPhysicalReadout_positive_projection (p : CapSurface x)
    (z : outgoingParameterOpen x d) (hz : z.val ∈ capSmoothSurfaceOpen x d p)
    (w : ℂ) (hw : ‖w‖ < capLocalNativeRadius x d)
    (hphysical : (projectionInTube x d n p
      (outgoingPositiveNormalParameter x d n S hn D7 P p z hz w hw)).val.val ∈ capAttachmentBall x d) :
    nativeCorrection (outgoingConjugate x d n S hn D7 P z)
      (outgoingPhysicalReadout x d n S p (outgoingProjectionReadoutPoint x d n S p
        (outgoingPositiveNormalParameter x d n S hn D7 P p z hz w hw) hphysical)) =
      nativeComplexCover n w := by
  rw [outgoingPhysicalReadout_original_projection, outgoing_positive_parameter_normal,
    nativeCorrection_clock]

/-- Actual retained physical image of an original ordinary chart. -/
def retainedPhysicalImage (C : AdaptedNormalChart S.completion) :
    Set (ActualTwoCapAttachment x d S.completion) :=
  {y | ∃ q : capAttachmentOriginalPiece x d S.completion,
    rightInclusion (actualTwoCapOverlap x d S.completion) q = y ∧ q.val ∈ C.chart.target}

/-- Original standard retained normal coordinate, through the actual retained
inclusion and the unchanged ordinary chart inverse. -/
def retainedPhysicalReadout (C : AdaptedNormalChart S.completion)
    (y : retainedPhysicalImage x d n S C) : ℂ :=
  retainedStandardComplex (C.chart.symm y.property.choose.val)

theorem retainedPhysicalReadout_of_point (C : AdaptedNormalChart S.completion)
    (q : capAttachmentOriginalPiece x d S.completion) (hq : q.val ∈ C.chart.target) :
    retainedPhysicalReadout x d n S C
      ⟨rightInclusion (actualTwoCapOverlap x d S.completion) q, ⟨q, rfl, hq⟩⟩ =
      retainedStandardComplex (C.chart.symm q.val) := by
  let y : retainedPhysicalImage x d n S C :=
    ⟨rightInclusion (actualTwoCapOverlap x d S.completion) q, ⟨q, rfl, hq⟩⟩
  have he : y.property.choose = q :=
    (rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d S.completion)).injective
      y.property.choose_spec.1
  exact congrArg (fun q' : capAttachmentOriginalPiece x d S.completion =>
    retainedStandardComplex (C.chart.symm q'.val)) he

def retainedProjectionReadoutPoint (p : Completion.Surface d.disk) (v : V4)
    (hv : v ∈ retained949Domain x d n S p) :
    retainedPhysicalImage x d n S (S.atlas.charts p).chart :=
  ⟨rightInclusion (actualTwoCapOverlap x d S.completion)
      ⟨uniformizingMap S.completion n (S.atlas.charts p).chart v, hv.2⟩,
    ⟨⟨uniformizingMap S.completion n (S.atlas.charts p).chart v, hv.2⟩, rfl,
      (S.atlas.charts p).chart.chart.map_source hv.1⟩⟩

theorem retainedPhysicalReadout_original_projection (p : Completion.Surface d.disk)
    (v : V4) (hv : v ∈ retained949Domain x d n S p) :
    retainedPhysicalReadout x d n S (S.atlas.charts p).chart
      (retainedProjectionReadoutPoint x d n S p v hv) =
      nativeComplexCover n (retainedStandardComplex v) := by
  have hread := retainedPhysicalReadout_of_point x d n S (S.atlas.charts p).chart
    ⟨uniformizingMap S.completion n (S.atlas.charts p).chart v, hv.2⟩
    ((S.atlas.charts p).chart.chart.map_source hv.1)
  exact hread.trans (actual_retained_projection_clock x d n S p v hv)

theorem retainedPhysicalReadout_original_radius (p : Completion.Surface d.disk)
    (v : V4) (hv : v ∈ retained949Domain x d n S p) :
    ‖retainedPhysicalReadout x d n S (S.atlas.charts p).chart
      (retainedProjectionReadoutPoint x d n S p v hv)‖ = ‖normalProjection v‖ := by
  rw [retainedPhysicalReadout_original_projection, nativeComplexCover_norm]
  change ‖Complex.orthonormalBasisOneI.repr.symm _‖ = _
  exact LinearIsometryEquiv.norm_map _ _


/-- The exact original complex value, its original radius, and its normalized
phase. This carries no assertion that a different ordinary chart preserves norm. -/
structure ClockReadoutTransport (source target : ℂ) : Prop where
  value : target = source
  radius : ‖target‖ = ‖source‖
  phase : target / ‖target‖ = source / ‖source‖

theorem clockReadoutTransport_of_eq {source target : ℂ} (h : target = source) :
    ClockReadoutTransport source target :=
  ⟨h, congrArg norm h, congrArg (fun w : ℂ => w / ‖w‖) h⟩

def incomingArrowTarget (a : D7.native.Arrow) (v : V4)
    (hv : v ∈ D7.native.arrowDomain a)
    (hy : D7.native.projection (D7.native.sourceChart a) v ∈ incomingPhysicalImage x d n S) :
    incomingPhysicalImage x d n S :=
  ⟨D7.native.projection (D7.native.targetChart a) (D7.native.arrow a v), by
    rw [D7.native.arrow_projection a v hv]
    exact hy⟩

def outgoingArrowTarget (p : CapSurface x) (a : D7.native.Arrow) (v : V4)
    (hv : v ∈ D7.native.arrowDomain a)
    (hy : D7.native.projection (D7.native.sourceChart a) v ∈ outgoingPhysicalImage x d n S p) :
    outgoingPhysicalImage x d n S p :=
  ⟨D7.native.projection (D7.native.targetChart a) (D7.native.arrow a v), by
    rw [D7.native.arrow_projection a v hv]
    exact hy⟩

def retainedArrowTarget (C : AdaptedNormalChart S.completion) (a : D7.native.Arrow) (v : V4)
    (hv : v ∈ D7.native.arrowDomain a)
    (hy : D7.native.projection (D7.native.sourceChart a) v ∈ retainedPhysicalImage x d n S C) :
    retainedPhysicalImage x d n S C :=
  ⟨D7.native.projection (D7.native.targetChart a) (D7.native.arrow a v), by
    rw [D7.native.arrow_projection a v hv]
    exact hy⟩

/-- Every supplied actual D7 arrow transports the original incoming physical
readout, even if its selected source or target is a retained/cap-type chart. -/
theorem incoming_actual_arrow_transport (a : D7.native.Arrow) (v : V4)
    (hv : v ∈ D7.native.arrowDomain a)
    (hy : D7.native.projection (D7.native.sourceChart a) v ∈ incomingPhysicalImage x d n S) :
    v ∈ D7.native.domain (D7.native.sourceChart a) ∧
    D7.native.arrow a v ∈ D7.native.domain (D7.native.targetChart a) ∧
    ClockReadoutTransport
      (incomingPhysicalReadout x d n S ⟨D7.native.projection (D7.native.sourceChart a) v, hy⟩)
      (incomingPhysicalReadout x d n S (incomingArrowTarget x d n S hn D7 a v hv hy)) ∧
    0 < LinearMap.det (D7.native.derivative a v).toLinearEquiv.toLinearMap := by
  refine ⟨D7.native.arrowDomain_subset a hv, D7.native.arrow_mem a v hv, ?_, D7.laws.arrow_orientation a v hv⟩
  apply clockReadoutTransport_of_eq
  exact congrArg (incomingPhysicalReadout x d n S)
    (Subtype.ext (D7.native.arrow_projection a v hv))

/-- The actual outgoing tube inverse and radius are transported along the
supplied arrow itself, with no selected-piece-type restriction. -/
theorem outgoing_actual_arrow_transport (p : CapSurface x) (a : D7.native.Arrow) (v : V4)
    (hv : v ∈ D7.native.arrowDomain a)
    (hy : D7.native.projection (D7.native.sourceChart a) v ∈ outgoingPhysicalImage x d n S p) :
    v ∈ D7.native.domain (D7.native.sourceChart a) ∧
    D7.native.arrow a v ∈ D7.native.domain (D7.native.targetChart a) ∧
    ClockReadoutTransport
      (outgoingPhysicalReadout x d n S p ⟨D7.native.projection (D7.native.sourceChart a) v, hy⟩)
      (outgoingPhysicalReadout x d n S p (outgoingArrowTarget x d n S hn D7 p a v hv hy)) ∧
    0 < LinearMap.det (D7.native.derivative a v).toLinearEquiv.toLinearMap := by
  refine ⟨D7.native.arrowDomain_subset a hv, D7.native.arrow_mem a v hv, ?_, D7.laws.arrow_orientation a v hv⟩
  apply clockReadoutTransport_of_eq
  exact congrArg (outgoingPhysicalReadout x d n S p)
    (Subtype.ext (D7.native.arrow_projection a v hv))

/-- Original retained ordinary-chart clock/radius transport on every supplied
actual D7 arrow, including arrows whose other endpoint is a cap chart. -/
theorem retained_actual_arrow_transport (C : AdaptedNormalChart S.completion)
    (a : D7.native.Arrow) (v : V4) (hv : v ∈ D7.native.arrowDomain a)
    (hy : D7.native.projection (D7.native.sourceChart a) v ∈ retainedPhysicalImage x d n S C) :
    v ∈ D7.native.domain (D7.native.sourceChart a) ∧
    D7.native.arrow a v ∈ D7.native.domain (D7.native.targetChart a) ∧
    ClockReadoutTransport
      (retainedPhysicalReadout x d n S C ⟨D7.native.projection (D7.native.sourceChart a) v, hy⟩)
      (retainedPhysicalReadout x d n S C (retainedArrowTarget x d n S hn D7 C a v hv hy)) ∧
    0 < LinearMap.det (D7.native.derivative a v).toLinearEquiv.toLinearMap := by
  refine ⟨D7.native.arrowDomain_subset a hv, D7.native.arrow_mem a v hv, ?_, D7.laws.arrow_orientation a v hv⟩
  apply clockReadoutTransport_of_eq
  exact congrArg (retainedPhysicalReadout x d n S C)
    (Subtype.ext (D7.native.arrow_projection a v hv))

/-- The given mixed incoming/retained arrow gives the original nonlinear
ordinary overlap map itself, hence its exact retained complex readout. -/
theorem incoming_retained_actual_arrow_overlap
    (C : AdaptedNormalChart S.completion) (a : D7.native.Arrow) (v : V4)
    (hv : v ∈ D7.native.arrowDomain a)
    (q : incomingCapBall) (b : capAttachmentOriginalPiece x d S.completion)
    (hb : b.val ∈ C.chart.target)
    (hs : D7.native.projection (D7.native.sourceChart a) v =
      Geometry.GP942.Rescue809.incomingInclusion x d S.completion q)
    (ht : D7.native.projection (D7.native.targetChart a) (D7.native.arrow a v) =
      rightInclusion (actualTwoCapOverlap x d S.completion) b) :
    Sum.inr q ∈ (actualTwoCapOverlap x d S.completion).source ∧
    (actualTwoCapOverlap x d S.completion) (Sum.inr q) = b ∧
    retainedStandardComplex (C.chart.symm
      ((actualTwoCapOverlap x d S.completion) (Sum.inr q)).val) =
      retainedPhysicalReadout x d n S C
        ⟨rightInclusion (actualTwoCapOverlap x d S.completion) b, ⟨b, rfl, hb⟩⟩ ∧
    0 < LinearMap.det (D7.native.derivative a v).toLinearEquiv.toLinearMap := by
  have he : Geometry.GP942.Rescue809.incomingInclusion x d S.completion q =
      rightInclusion (actualTwoCapOverlap x d S.completion) b :=
    hs.symm.trans ((D7.native.arrow_projection a v hv).symm.trans ht)
  have ho := (left_right_eq_iff (actualTwoCapOverlap x d S.completion) (Sum.inr q) b).mp he
  refine ⟨ho.1, ho.2, ?_, D7.laws.arrow_orientation a v hv⟩
  rw [ho.2, retainedPhysicalReadout_of_point x d n S C b hb]

/-- The cap-to-retained actual arrow reads the unchanged ordinary gluing map
on the original physical tube point; no linear rotation is substituted. -/
theorem outgoing_retained_actual_arrow_overlap
    (C : AdaptedNormalChart S.completion) (a : D7.native.Arrow) (v : V4)
    (hv : v ∈ D7.native.arrowDomain a)
    (p : CapSurface x) (q : outgoingPhysicalLocal x d p)
    (b : capAttachmentOriginalPiece x d S.completion) (hb : b.val ∈ C.chart.target)
    (hs : D7.native.projection (D7.native.sourceChart a) v = outgoingLocalInX x d n S p q)
    (ht : D7.native.projection (D7.native.targetChart a) (D7.native.arrow a v) =
      rightInclusion (actualTwoCapOverlap x d S.completion) b) :
    Sum.inl (⟨q.val.val.val, q.property⟩ : capAttachmentBall x d) ∈
      (actualTwoCapOverlap x d S.completion).source ∧
    (actualTwoCapOverlap x d S.completion)
      (Sum.inl (⟨q.val.val.val, q.property⟩ : capAttachmentBall x d)) = b ∧
    retainedStandardComplex (C.chart.symm
      ((actualTwoCapOverlap x d S.completion)
        (Sum.inl (⟨q.val.val.val, q.property⟩ : capAttachmentBall x d))).val) =
      retainedPhysicalReadout x d n S C
        ⟨rightInclusion (actualTwoCapOverlap x d S.completion) b, ⟨b, rfl, hb⟩⟩ ∧
    0 < LinearMap.det (D7.native.derivative a v).toLinearEquiv.toLinearMap := by
  have he : outgoingLocalInX x d n S p q =
      rightInclusion (actualTwoCapOverlap x d S.completion) b :=
    hs.symm.trans ((D7.native.arrow_projection a v hv).symm.trans ht)
  have ho := (left_right_eq_iff (actualTwoCapOverlap x d S.completion)
    (Sum.inl (⟨q.val.val.val, q.property⟩ : capAttachmentBall x d)) b).mp he
  refine ⟨ho.1, ho.2, ?_, D7.laws.arrow_orientation a v hv⟩
  rw [ho.2, retainedPhysicalReadout_of_point x d n S C b hb]


/-- Reverse mixed arrows recover the original incoming physical coordinate
through the inverse of the actual gluing map. -/
theorem retained_incoming_actual_arrow_overlap
    (a : D7.native.Arrow) (v : V4) (hv : v ∈ D7.native.arrowDomain a)
    (q : incomingCapBall) (b : capAttachmentOriginalPiece x d S.completion)
    (hs : D7.native.projection (D7.native.sourceChart a) v =
      rightInclusion (actualTwoCapOverlap x d S.completion) b)
    (ht : D7.native.projection (D7.native.targetChart a) (D7.native.arrow a v) =
      Geometry.GP942.Rescue809.incomingInclusion x d S.completion q) :
    b ∈ (actualTwoCapOverlap x d S.completion).target ∧
    (actualTwoCapOverlap x d S.completion).symm b = Sum.inr q ∧
    incomingPhysicalReadout x d n S
      ⟨Geometry.GP942.Rescue809.incomingInclusion x d S.completion q, ⟨q, rfl⟩⟩ =
      incomingNormalCoordinate q.val ∧
    0 < LinearMap.det (D7.native.derivative a v).toLinearEquiv.toLinearMap := by
  have he : Geometry.GP942.Rescue809.incomingInclusion x d S.completion q =
      rightInclusion (actualTwoCapOverlap x d S.completion) b :=
    ht.symm.trans ((D7.native.arrow_projection a v hv).trans hs)
  have ho := (left_right_eq_iff (actualTwoCapOverlap x d S.completion) (Sum.inr q) b).mp he
  refine ⟨?_, ?_, incomingPhysicalReadout_of_point x d n S q, D7.laws.arrow_orientation a v hv⟩
  · rw [← ho.2]
    exact (actualTwoCapOverlap x d S.completion).map_source ho.1
  · rw [← ho.2]
    exact (actualTwoCapOverlap x d S.completion).left_inv ho.1

/-- Reverse retained/cap arrows recover the original physical tube inverse
readout through the actual inverse overlap, without replacing its radius. -/
theorem retained_outgoing_actual_arrow_overlap
    (a : D7.native.Arrow) (v : V4) (hv : v ∈ D7.native.arrowDomain a)
    (p : CapSurface x) (q : outgoingPhysicalLocal x d p)
    (b : capAttachmentOriginalPiece x d S.completion)
    (hs : D7.native.projection (D7.native.sourceChart a) v =
      rightInclusion (actualTwoCapOverlap x d S.completion) b)
    (ht : D7.native.projection (D7.native.targetChart a) (D7.native.arrow a v) =
      outgoingLocalInX x d n S p q) :
    b ∈ (actualTwoCapOverlap x d S.completion).target ∧
    (actualTwoCapOverlap x d S.completion).symm b =
      Sum.inl (⟨q.val.val.val, q.property⟩ : capAttachmentBall x d) ∧
    outgoingPhysicalReadout x d n S p ⟨outgoingLocalInX x d n S p q, ⟨q, rfl⟩⟩ =
      physicalClock x d p q.val ∧
    0 < LinearMap.det (D7.native.derivative a v).toLinearEquiv.toLinearMap := by
  have he : outgoingLocalInX x d n S p q =
      rightInclusion (actualTwoCapOverlap x d S.completion) b :=
    ht.symm.trans ((D7.native.arrow_projection a v hv).trans hs)
  have ho := (left_right_eq_iff (actualTwoCapOverlap x d S.completion)
    (Sum.inl (⟨q.val.val.val, q.property⟩ : capAttachmentBall x d)) b).mp he
  refine ⟨?_, ?_, outgoingPhysicalReadout_of_point x d n S p q, D7.laws.arrow_orientation a v hv⟩
  · rw [← ho.2]
    exact (actualTwoCapOverlap x d S.completion).map_source ho.1
  · rw [← ho.2]
    exact (actualTwoCapOverlap x d S.completion).left_inv ho.1

/-- Actual incoming, outgoing, and retained physical readouts, their original
projection/radius formulas, and transport along every original arrow,
including both directions of the original nonlinear mixed overlaps. -/
structure MixedArrowClockData : Prop where
  incomingPhysicalReadout_original_projection (p : incomingCapBall) :
      incomingPhysicalReadout x d n S
        ⟨Geometry.GP942.Rescue809.incomingInclusion x d S.completion (incomingNativeBallMap n p),
          ⟨incomingNativeBallMap n p, rfl⟩⟩ =
        nativeComplexCover n (incomingNormalCoordinate p.val)
  outgoingPhysicalReadout_original_projection (p : CapSurface x)
      (a : CapFullChartDomain x d p)
      (hphysical : (projectionInTube x d n p a).val.val ∈ capAttachmentBall x d) :
      outgoingPhysicalReadout x d n S p (outgoingProjectionReadoutPoint x d n S p a hphysical) =
        nativeComplexCover n (normalComplexCLM a.2.val)
  outgoingPhysicalReadout_original_radius (p : CapSurface x)
      (a : CapFullChartDomain x d p)
      (hphysical : (projectionInTube x d n p a).val.val ∈ capAttachmentBall x d) :
      ‖outgoingPhysicalReadout x d n S p (outgoingProjectionReadoutPoint x d n S p a hphysical)‖ =
        ‖normalComplexCLM a.2.val‖
  outgoingPhysicalReadout_positive_projection (p : CapSurface x)
      (z : outgoingParameterOpen x d) (hz : z.val ∈ capSmoothSurfaceOpen x d p)
      (w : ℂ) (hw : ‖w‖ < capLocalNativeRadius x d)
      (hphysical : (projectionInTube x d n p
        (outgoingPositiveNormalParameter x d n S hn D7 P p z hz w hw)).val.val ∈ capAttachmentBall x d) :
      nativeCorrection (outgoingConjugate x d n S hn D7 P z)
        (outgoingPhysicalReadout x d n S p (outgoingProjectionReadoutPoint x d n S p
          (outgoingPositiveNormalParameter x d n S hn D7 P p z hz w hw) hphysical)) =
        nativeComplexCover n w
  retainedPhysicalReadout_original_projection (p : Completion.Surface d.disk)
      (v : V4) (hv : v ∈ retained949Domain x d n S p) :
      retainedPhysicalReadout x d n S (S.atlas.charts p).chart
        (retainedProjectionReadoutPoint x d n S p v hv) =
        nativeComplexCover n (retainedStandardComplex v)
  retainedPhysicalReadout_original_radius (p : Completion.Surface d.disk)
      (v : V4) (hv : v ∈ retained949Domain x d n S p) :
      ‖retainedPhysicalReadout x d n S (S.atlas.charts p).chart
        (retainedProjectionReadoutPoint x d n S p v hv)‖ = ‖normalProjection v‖
  incoming_actual_arrow_transport (a : D7.native.Arrow) (v : V4)
      (hv : v ∈ D7.native.arrowDomain a)
      (hy : D7.native.projection (D7.native.sourceChart a) v ∈ incomingPhysicalImage x d n S) :
      v ∈ D7.native.domain (D7.native.sourceChart a) ∧
      D7.native.arrow a v ∈ D7.native.domain (D7.native.targetChart a) ∧
      ClockReadoutTransport
        (incomingPhysicalReadout x d n S ⟨D7.native.projection (D7.native.sourceChart a) v, hy⟩)
        (incomingPhysicalReadout x d n S (incomingArrowTarget x d n S hn D7 a v hv hy)) ∧
      0 < LinearMap.det (D7.native.derivative a v).toLinearEquiv.toLinearMap
  outgoing_actual_arrow_transport (p : CapSurface x) (a : D7.native.Arrow) (v : V4)
      (hv : v ∈ D7.native.arrowDomain a)
      (hy : D7.native.projection (D7.native.sourceChart a) v ∈ outgoingPhysicalImage x d n S p) :
      v ∈ D7.native.domain (D7.native.sourceChart a) ∧
      D7.native.arrow a v ∈ D7.native.domain (D7.native.targetChart a) ∧
      ClockReadoutTransport
        (outgoingPhysicalReadout x d n S p ⟨D7.native.projection (D7.native.sourceChart a) v, hy⟩)
        (outgoingPhysicalReadout x d n S p (outgoingArrowTarget x d n S hn D7 p a v hv hy)) ∧
      0 < LinearMap.det (D7.native.derivative a v).toLinearEquiv.toLinearMap
  retained_actual_arrow_transport (C : AdaptedNormalChart S.completion)
      (a : D7.native.Arrow) (v : V4) (hv : v ∈ D7.native.arrowDomain a)
      (hy : D7.native.projection (D7.native.sourceChart a) v ∈ retainedPhysicalImage x d n S C) :
      v ∈ D7.native.domain (D7.native.sourceChart a) ∧
      D7.native.arrow a v ∈ D7.native.domain (D7.native.targetChart a) ∧
      ClockReadoutTransport
        (retainedPhysicalReadout x d n S C ⟨D7.native.projection (D7.native.sourceChart a) v, hy⟩)
        (retainedPhysicalReadout x d n S C (retainedArrowTarget x d n S hn D7 C a v hv hy)) ∧
      0 < LinearMap.det (D7.native.derivative a v).toLinearEquiv.toLinearMap
  incoming_retained_actual_arrow_overlap
      (C : AdaptedNormalChart S.completion) (a : D7.native.Arrow) (v : V4)
      (hv : v ∈ D7.native.arrowDomain a)
      (q : incomingCapBall) (b : capAttachmentOriginalPiece x d S.completion)
      (hb : b.val ∈ C.chart.target)
      (hs : D7.native.projection (D7.native.sourceChart a) v =
        Geometry.GP942.Rescue809.incomingInclusion x d S.completion q)
      (ht : D7.native.projection (D7.native.targetChart a) (D7.native.arrow a v) =
        rightInclusion (actualTwoCapOverlap x d S.completion) b) :
      Sum.inr q ∈ (actualTwoCapOverlap x d S.completion).source ∧
      (actualTwoCapOverlap x d S.completion) (Sum.inr q) = b ∧
      retainedStandardComplex (C.chart.symm
        ((actualTwoCapOverlap x d S.completion) (Sum.inr q)).val) =
        retainedPhysicalReadout x d n S C
          ⟨rightInclusion (actualTwoCapOverlap x d S.completion) b, ⟨b, rfl, hb⟩⟩ ∧
      0 < LinearMap.det (D7.native.derivative a v).toLinearEquiv.toLinearMap
  outgoing_retained_actual_arrow_overlap
      (C : AdaptedNormalChart S.completion) (a : D7.native.Arrow) (v : V4)
      (hv : v ∈ D7.native.arrowDomain a)
      (p : CapSurface x) (q : outgoingPhysicalLocal x d p)
      (b : capAttachmentOriginalPiece x d S.completion) (hb : b.val ∈ C.chart.target)
      (hs : D7.native.projection (D7.native.sourceChart a) v = outgoingLocalInX x d n S p q)
      (ht : D7.native.projection (D7.native.targetChart a) (D7.native.arrow a v) =
        rightInclusion (actualTwoCapOverlap x d S.completion) b) :
      Sum.inl (⟨q.val.val.val, q.property⟩ : capAttachmentBall x d) ∈
        (actualTwoCapOverlap x d S.completion).source ∧
      (actualTwoCapOverlap x d S.completion)
        (Sum.inl (⟨q.val.val.val, q.property⟩ : capAttachmentBall x d)) = b ∧
      retainedStandardComplex (C.chart.symm
        ((actualTwoCapOverlap x d S.completion)
          (Sum.inl (⟨q.val.val.val, q.property⟩ : capAttachmentBall x d))).val) =
        retainedPhysicalReadout x d n S C
          ⟨rightInclusion (actualTwoCapOverlap x d S.completion) b, ⟨b, rfl, hb⟩⟩ ∧
      0 < LinearMap.det (D7.native.derivative a v).toLinearEquiv.toLinearMap
  retained_incoming_actual_arrow_overlap
      (a : D7.native.Arrow) (v : V4) (hv : v ∈ D7.native.arrowDomain a)
      (q : incomingCapBall) (b : capAttachmentOriginalPiece x d S.completion)
      (hs : D7.native.projection (D7.native.sourceChart a) v =
        rightInclusion (actualTwoCapOverlap x d S.completion) b)
      (ht : D7.native.projection (D7.native.targetChart a) (D7.native.arrow a v) =
        Geometry.GP942.Rescue809.incomingInclusion x d S.completion q) :
      b ∈ (actualTwoCapOverlap x d S.completion).target ∧
      (actualTwoCapOverlap x d S.completion).symm b = Sum.inr q ∧
      incomingPhysicalReadout x d n S
        ⟨Geometry.GP942.Rescue809.incomingInclusion x d S.completion q, ⟨q, rfl⟩⟩ =
        incomingNormalCoordinate q.val ∧
      0 < LinearMap.det (D7.native.derivative a v).toLinearEquiv.toLinearMap
  retained_outgoing_actual_arrow_overlap
      (a : D7.native.Arrow) (v : V4) (hv : v ∈ D7.native.arrowDomain a)
      (p : CapSurface x) (q : outgoingPhysicalLocal x d p)
      (b : capAttachmentOriginalPiece x d S.completion)
      (hs : D7.native.projection (D7.native.sourceChart a) v =
        rightInclusion (actualTwoCapOverlap x d S.completion) b)
      (ht : D7.native.projection (D7.native.targetChart a) (D7.native.arrow a v) =
        outgoingLocalInX x d n S p q) :
      b ∈ (actualTwoCapOverlap x d S.completion).target ∧
      (actualTwoCapOverlap x d S.completion).symm b =
        Sum.inl (⟨q.val.val.val, q.property⟩ : capAttachmentBall x d) ∧
      outgoingPhysicalReadout x d n S p ⟨outgoingLocalInX x d n S p q, ⟨q, rfl⟩⟩ =
        physicalClock x d p q.val ∧
      0 < LinearMap.det (D7.native.derivative a v).toLinearEquiv.toLinearMap

theorem actualMixedArrowClockData : MixedArrowClockData x d n S hn D7 P where
  incomingPhysicalReadout_original_projection := incomingPhysicalReadout_original_projection x d n S
  outgoingPhysicalReadout_original_projection := outgoingPhysicalReadout_original_projection x d n S
  outgoingPhysicalReadout_original_radius := outgoingPhysicalReadout_original_radius x d n S
  outgoingPhysicalReadout_positive_projection := outgoingPhysicalReadout_positive_projection x d n S hn D7 P
  retainedPhysicalReadout_original_projection := retainedPhysicalReadout_original_projection x d n S
  retainedPhysicalReadout_original_radius := retainedPhysicalReadout_original_radius x d n S
  incoming_actual_arrow_transport := incoming_actual_arrow_transport x d n S hn D7
  outgoing_actual_arrow_transport := outgoing_actual_arrow_transport x d n S hn D7
  retained_actual_arrow_transport := retained_actual_arrow_transport x d n S hn D7
  incoming_retained_actual_arrow_overlap := incoming_retained_actual_arrow_overlap x d n S hn D7
  outgoing_retained_actual_arrow_overlap := outgoing_retained_actual_arrow_overlap x d n S hn D7
  retained_incoming_actual_arrow_overlap := retained_incoming_actual_arrow_overlap x d n S hn D7
  retained_outgoing_actual_arrow_overlap := retained_outgoing_actual_arrow_overlap x d n S hn D7

#print axioms actualMixedArrowClockData
#print axioms incomingPhysicalReadout_original_projection
#print axioms outgoingPhysicalReadout_original_projection
#print axioms outgoingPhysicalReadout_original_radius
#print axioms outgoingPhysicalReadout_positive_projection
#print axioms retainedPhysicalReadout_original_projection
#print axioms retainedPhysicalReadout_original_radius
#print axioms incoming_actual_arrow_transport
#print axioms outgoing_actual_arrow_transport
#print axioms retained_actual_arrow_transport
#print axioms incoming_retained_actual_arrow_overlap
#print axioms outgoing_retained_actual_arrow_overlap
#print axioms retained_incoming_actual_arrow_overlap
#print axioms retained_outgoing_actual_arrow_overlap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P019MixedArrowClocks
