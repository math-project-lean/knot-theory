import P019OutgoingClockD7
import P019OutgoingClockSourceReadback
import P019NormalOutgoingWindow
import P019ClockOutgoingPhysicalCircle
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P019OutgoingClock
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

open GP031067Consumer

open SourceCapNativeTubeDiffeomorph SourceActualCapLocalNativeTube
open P019Clock
open KnotHolonomy.Dots.Development.ReferenceConnection

open P019OutgoingClockQuotient P019NormalOutgoingCalibration
open P019NormalBundle P019OutgoingClockSourceReadback P019OutgoingClockD7
open SourceCapNativeReferenceOrientation SourceActualCapNormalComplement
open SourceCapSourceNormalSign SourceCapNormalClockHomotopy SourceCapNormalClockWinding
open TE09NormalDensity P019NormalOutgoingWindow
open KnotHolonomy.Topology.CircleFundamentalGroup
variable (P : GP03Data x d n S hn D7)

/-- The actual outgoing endpoint certificate: every field is derived for the
original physical quotient, original cap projection and the unchanged D7. -/
structure OutgoingClockData : Prop where
  tangent_range : ∀ z : outgoingParameterOpen x d,
    actualTangentPlane x d n S (pushedOutgoingToFull x d S.completion z) =
      ((outgoingOrdinaryTangent x d n S z).toLinearMap.comp (LinearMap.inl ℝ V2 V2)).range
  quotient_square : ∀ (z : outgoingParameterOpen x d) (v : V4),
    outgoingNormalQuotientEquiv x d n S z
      (physicalNormalProjection x d n S (pushedOutgoingToFull x d S.completion z) v) =
      outgoingPhysicalNormalReadout x d n S z v
  ordinary_tube : ∀ (p : CapSurface x) (a : CapFullChartDomain x d p),
    (capLocalNativeTube x d p a).val = capNativeAmbientFunction x d (a.1.val, a.2.val)
  ordinary_lift : ∀ (z : outgoingParameterOpen x d) (w : ℂ),
    outgoingNormalFrameLift x d n S z w =
      outgoingPieceTangent x d n S z
        (mfderiv SourceCapHalfspaceModel.NativeCapProductModel I4
          (capNativeAmbientFunction x d) (z.val, 0) (0, Complex.orthonormalBasisOneI.repr w))
  positive_native_basis : ∀ z : outgoingParameterOpen x d,
    0 < actualNormalForm x d n S hn D7 P (pushedOutgoingToFull x d S.completion z)
      (outgoingPositiveClockBasis x d n S hn D7 P z)
  positive_quotient_square : ∀ (z : outgoingParameterOpen x d) (v : V4),
    outgoingPositiveQuotientEquiv x d n S hn D7 P z
      (physicalNormalProjection x d n S (pushedOutgoingToFull x d S.completion z) v) =
      nativeCorrection (outgoingConjugate x d n S hn D7 P z)
        (outgoingPhysicalNormalReadout x d n S z v)
  positive_lift : ∀ (z : outgoingParameterOpen x d) (w : ℂ),
    outgoingPositiveQuotientEquiv x d n S hn D7 P z
      (physicalNormalProjection x d n S (pushedOutgoingToFull x d S.completion z)
        (outgoingPositiveFrameLift x d n S hn D7 P z w)) = w
  positive_frame_determinant : ∀ (i : (positiveFrameCover x d n S hn D7 P).Index)
    (z : outgoingParameterOpen x d),
    pushedOutgoingToFull x d S.completion z ∈ (positiveFrameCover x d n S hn D7 P).source i →
    0 < (outgoingPositiveClockBasis x d n S hn D7 P z).det
      (TE09.LocalFrame.basis ((positiveFrameCover x d n S hn D7 P).frame i
        (pushedOutgoingToFull x d S.completion z)))
  original_source_square : ∀ (z : outgoingParameterOpen x d) (v : V4),
    originalSourceCoordinates x d n S z
      (physicalNormalProjection x d n S (pushedOutgoingToFull x d S.completion z) v) =
      capNormalCoordinates x d z.val ((outgoingPieceTangent x d n S z).symm v)
  original_clock_readback : ∀ (z : outgoingParameterOpen x d) (c : Circle),
    (normalClockMap x d z.val 0 c : ℂ) =
      normalPairComplex (originalSourceCoordinates x d n S z
        (physicalNormalProjection x d n S (pushedOutgoingToFull x d S.completion z)
          (outgoingNormalFrameLift x d n S z (c : ℂ)))) /
      ‖normalPairComplex (originalSourceCoordinates x d n S z
        (physicalNormalProjection x d n S (pushedOutgoingToFull x d S.completion z)
          (outgoingNormalFrameLift x d n S z (c : ℂ))))‖
  original_source_winding : ∀ z : outgoingParameterOpen x d,
    circlePi1EquivInt (nativeSourceClockPi1 x d z.val positiveClass) =
      Multiplicative.ofAdd (sourceNormalInteger x d)
  two_sided_clock : ∀ (negative : Bool) (w : ℂ),
    nativeCorrection negative (nativeComplexCover n (nativeCorrection negative w)) = nativeComplexCover n w
  actual_positive_clock : ∀ (p : CapSurface x) (z : outgoingParameterOpen x d)
    (hz : z.val ∈ capSmoothSurfaceOpen x d p) (w : ℂ) (hw : ‖w‖ < capLocalNativeRadius x d),
    outgoingPositivePhysicalClock x d n S hn D7 P z p
      (projectionInTube x d n p (outgoingPositiveNormalParameter x d n S hn D7 P p z hz w hw)) =
      nativeComplexCover n w
  actual_positive_circle : ∀ (p : CapSurface x) (z : outgoingParameterOpen x d)
    (hz : z.val ∈ capSmoothSurfaceOpen x d p) (r : ℝ) (hr : 0 < r)
    (hR : r < capLocalNativeRadius x d) (c : Circle),
    outgoingPositivePhysicalClock x d n S hn D7 P z p
      (projectionInTube x d n p (outgoingPositiveCircleParameter x d n S hn D7 P p z hz r hr hR c)) =
      r • (nativeCircleMap n c : ℂ)
  actual_positive_radius : ∀ (p : CapSurface x) (z : outgoingParameterOpen x d)
    (hz : z.val ∈ capSmoothSurfaceOpen x d p) (r : ℝ) (hr : 0 < r)
    (hR : r < capLocalNativeRadius x d) (c : Circle),
    ‖outgoingPositivePhysicalClock x d n S hn D7 P z p
      (projectionInTube x d n p (outgoingPositiveCircleParameter x d n S hn D7 P p z hz r hr hR c))‖ = r
  degree_n : ∀ (p : CapSurface x) (z : outgoingParameterOpen x d)
    (hz : z.val ∈ capSmoothSurfaceOpen x d p) (r : ℝ) (hr : 0 < r)
    (hR : r < capLocalNativeRadius x d),
    circlePi1EquivInt
      (FundamentalGroup.mapOfEq
        (actualOutgoingPositiveCircleMap x d n S hn D7 P p z hz r hr hR)
        (actualOutgoingPositiveCircleMap_one x d n S hn D7 P p z hz r hr hR) positiveClass) =
      Multiplicative.ofAdd (n : ℤ)
  degree_circle_exists : ∀ (p : CapSurface x) (z : outgoingParameterOpen x d)
    (hz : z.val ∈ capSmoothSurfaceOpen x d p),
    ∃ (r : ℝ) (hr : 0 < r) (hR : r < capLocalNativeRadius x d),
      circlePi1EquivInt
        (FundamentalGroup.mapOfEq
          (actualOutgoingPositiveCircleMap x d n S hn D7 P p z hz r hr hR)
          (actualOutgoingPositiveCircleMap_one x d n S hn D7 P p z hz r hr hR) positiveClass) =
        Multiplicative.ofAdd (n : ℤ)
  frame_projection_square : ∀ (i : (positiveFrameCover x d n S hn D7 P).Index)
    (z : outgoingParameterOpen x d) (v : V4),
    outgoingFrameChange x d n S hn D7 P i z
      (outgoingPositiveQuotientEquiv x d n S hn D7 P z
        (physicalNormalProjection x d n S (pushedOutgoingToFull x d S.completion z) v)) =
      (positiveFrameCover x d n S hn D7 P).frame i (pushedOutgoingToFull x d S.completion z)
        (physicalNormalProjection x d n S (pushedOutgoingToFull x d S.completion z) v)
  frame_actual_clock : ∀ (i : (positiveFrameCover x d n S hn D7 P).Index)
    (p : CapSurface x) (z : outgoingParameterOpen x d)
    (hz : z.val ∈ capSmoothSurfaceOpen x d p) (v : V2)
    (hw : ‖(outgoingFrameChange x d n S hn D7 P i z).symm v‖ < capLocalNativeRadius x d),
    outgoingFrameChange x d n S hn D7 P i z
      (outgoingPositivePhysicalClock x d n S hn D7 P z p
        (projectionInTube x d n p (outgoingPositiveNormalParameter x d n S hn D7 P p z hz
          ((outgoingFrameChange x d n S hn D7 P i z).symm v) hw))) =
      outgoingPositiveFrameClock x d n S hn D7 P i z v
  frame_clock_transition : ∀ (i j : (positiveFrameCover x d n S hn D7 P).Index)
    (z : outgoingParameterOpen x d) (v : V2),
    outgoingPositiveFrameClock x d n S hn D7 P j z
      (transition x d n S hn D7 P i j (pushedOutgoingToFull x d S.completion z) v) =
    transition x d n S hn D7 P i j (pushedOutgoingToFull x d S.completion z)
      (outgoingPositiveFrameClock x d n S hn D7 P i z v)
  frame_radius_transition : ∀ (i j : (positiveFrameCover x d n S hn D7 P).Index)
    (z : outgoingParameterOpen x d) (v : V2),
    outgoingPositiveFrameRadius x d n S hn D7 P j z
      (transition x d n S hn D7 P i j (pushedOutgoingToFull x d S.completion z) v) =
      outgoingPositiveFrameRadius x d n S hn D7 P i z v
  d7_concrete_projection : ∀ (i : Fin D7.charts.finite.size) (p : CapSurface x)
    (hm : Sum.inr p ∈ actual962FullPiece x d n)
    (hi : D7.charts.finite.index i = Sum.inl ⟨Sum.inr p, hm⟩) (a : CapFullChartDomain x d p)
    (ha : registeredCoordinate x d n S hn p hm a ∈ D7.native.domain i),
    D7.native.projection i (registeredCoordinate x d n S hn p hm a) =
      outgoingInclusion x d S.completion
        (registeredBall x d n S hn D7 i p hm hi (registeredCoordinate x d n S hn p hm a) ha) ∧
    (registeredBall x d n S hn D7 i p hm hi (registeredCoordinate x d n S hn p hm a) ha).val =
      (projectionInTube x d n p a).val.val
  d7_positive_circle : ∀ (i : Fin D7.charts.finite.size) (p : CapSurface x)
    (hm : Sum.inr p ∈ actual962FullPiece x d n)
    (hi : D7.charts.finite.index i = Sum.inl ⟨Sum.inr p, hm⟩)
    (z : outgoingParameterOpen x d) (hz : z.val ∈ capSmoothSurfaceOpen x d p)
    (r : ℝ) (hr : 0 < r) (hR : r < capLocalNativeRadius x d) (c : Circle)
    (hdom : registeredCoordinate x d n S hn p hm
      (outgoingPositiveCircleParameter x d n S hn D7 P p z hz r hr hR c) ∈ D7.native.domain i),
    let a := outgoingPositiveCircleParameter x d n S hn D7 P p z hz r hr hR c
    let v := registeredCoordinate x d n S hn p hm a
    D7.native.projection i v = outgoingInclusion x d S.completion
      (registeredBall x d n S hn D7 i p hm hi v hdom) ∧
    (registeredBall x d n S hn D7 i p hm hi v hdom).val = (projectionInTube x d n p a).val.val ∧
    outgoingPositiveQuotientEquiv x d n S hn D7 P z
      (physicalNormalProjection x d n S (pushedOutgoingToFull x d S.completion z)
        (outgoingPositiveFrameLift x d n S hn D7 P z (r • (c : ℂ)))) = r • (c : ℂ) ∧
    outgoingPositivePhysicalClock x d n S hn D7 P z p (projectionInTube x d n p a) =
      r • (nativeCircleMap n c : ℂ) ∧
    ‖outgoingPositivePhysicalClock x d n S hn D7 P z p (projectionInTube x d n p a)‖ = r
  d7_arrow_clock : ∀ (i j : Fin D7.charts.finite.size) (p q : CapSurface x)
    (hm : Sum.inr p ∈ actual962FullPiece x d n) (hm' : Sum.inr q ∈ actual962FullPiece x d n)
    (hi : D7.charts.finite.index i = Sum.inl ⟨Sum.inr p, hm⟩)
    (hj : D7.charts.finite.index j = Sum.inl ⟨Sum.inr q, hm'⟩)
    (v w : V4) (hv : v ∈ D7.native.domain i) (hw : w ∈ D7.native.domain j),
    D7.native.projection i v = D7.native.projection j w →
    nativeComplexCover n (normalComplexCLM (registeredParameter x d n S hn D7 i p hm hi v hv).2.val) =
      nativeComplexCover n (normalComplexCLM (registeredParameter x d n S hn D7 j q hm' hj w hw).2.val) ∧
    ‖normalComplexCLM (registeredParameter x d n S hn D7 i p hm hi v hv).2.val‖ =
      ‖normalComplexCLM (registeredParameter x d n S hn D7 j q hm' hj w hw).2.val‖ ∧
    ∃ a : D7.native.Arrow,
      D7.native.sourceChart a = i ∧ D7.native.targetChart a = j ∧
      v ∈ D7.native.arrowDomain a ∧ D7.native.arrow a v = w ∧
      0 < LinearMap.det (D7.native.derivative a v).toLinearEquiv.toLinearMap
  d7_punctured_rotation : ∀ (i j : Fin D7.charts.finite.size) (p q : CapSurface x)
    (hm : Sum.inr p ∈ actual962FullPiece x d n) (hm' : Sum.inr q ∈ actual962FullPiece x d n)
    (hi : D7.charts.finite.index i = Sum.inl ⟨Sum.inr p, hm⟩)
    (hj : D7.charts.finite.index j = Sum.inl ⟨Sum.inr q, hm'⟩)
    (v w : V4) (hv : v ∈ D7.native.domain i) (hw : w ∈ D7.native.domain j),
    D7.native.projection i v = D7.native.projection j w →
    normalComplexCLM (registeredParameter x d n S hn D7 i p hm hi v hv).2.val ≠ 0 →
    ∃ u : Circle,
      normalComplexCLM (registeredParameter x d n S hn D7 j q hm' hj w hw).2.val =
        (u : ℂ) * normalComplexCLM (registeredParameter x d n S hn D7 i p hm hi v hv).2.val ∧ u ^ n = 1

  actual_arrow_clock : ∀ (a : D7.native.Arrow) (p q : CapSurface x)
    (hm : Sum.inr p ∈ actual962FullPiece x d n) (hm' : Sum.inr q ∈ actual962FullPiece x d n)
    (hi : D7.charts.finite.index (D7.native.sourceChart a) = Sum.inl ⟨Sum.inr p, hm⟩)
    (hj : D7.charts.finite.index (D7.native.targetChart a) = Sum.inl ⟨Sum.inr q, hm'⟩)
    (v : V4) (hv : v ∈ D7.native.arrowDomain a),
    let b := registeredParameter x d n S hn D7 (D7.native.sourceChart a) p hm hi v
      (D7.native.arrowDomain_subset a hv)
    let b' := registeredParameter x d n S hn D7 (D7.native.targetChart a) q hm' hj
      (D7.native.arrow a v) (D7.native.arrow_mem a v hv)
    nativeComplexCover n (normalComplexCLM b.2.val) = nativeComplexCover n (normalComplexCLM b'.2.val) ∧
    ‖normalComplexCLM b.2.val‖ = ‖normalComplexCLM b'.2.val‖ ∧
    0 < LinearMap.det (D7.native.derivative a v).toLinearEquiv.toLinearMap
  actual_arrow_rotation : ∀ (a : D7.native.Arrow) (p q : CapSurface x)
    (hm : Sum.inr p ∈ actual962FullPiece x d n) (hm' : Sum.inr q ∈ actual962FullPiece x d n)
    (hi : D7.charts.finite.index (D7.native.sourceChart a) = Sum.inl ⟨Sum.inr p, hm⟩)
    (hj : D7.charts.finite.index (D7.native.targetChart a) = Sum.inl ⟨Sum.inr q, hm'⟩)
    (v : V4) (hv : v ∈ D7.native.arrowDomain a),
    normalComplexCLM
      (registeredParameter x d n S hn D7 (D7.native.sourceChart a) p hm hi v
        (D7.native.arrowDomain_subset a hv)).2.val ≠ 0 →
    ∃ u : Circle,
      normalComplexCLM
        (registeredParameter x d n S hn D7 (D7.native.targetChart a) q hm' hj
          (D7.native.arrow a v) (D7.native.arrow_mem a v hv)).2.val =
        (u : ℂ) * normalComplexCLM
          (registeredParameter x d n S hn D7 (D7.native.sourceChart a) p hm hi v
            (D7.native.arrowDomain_subset a hv)).2.val ∧ u ^ n = 1
  physical_window : ∀ z : outgoingParameterOpen x d,
    0 < outgoingPhysicalRadius x d z ∧ outgoingPhysicalRadius x d z < capLocalNativeRadius x d
  physical_whole_circle : ∀ (p : CapSurface x) (z : outgoingParameterOpen x d)
    (hz : z.val ∈ capSmoothSurfaceOpen x d p)
    (r : ℝ) (hr : 0 < r) (hR : r < outgoingPhysicalRadius x d z) (c : Circle),
    (projectionInTube x d n p
      (outgoingPositiveCircleParameter x d n S hn D7 P p z hz r hr
        (hR.trans (outgoingPhysicalRadius_lt_native x d z)) c)).val.val ∈ capAttachmentBall x d

  original_projection_not_divisor : ∀ (p : CapSurface x) (z : outgoingParameterOpen x d)
    (hz : z.val ∈ capSmoothSurfaceOpen x d p) (r : ℝ) (hr : 0 < r)
    (hR : r < capLocalNativeRadius x d) (c : Circle),
    (projectionInTube x d n p
      (outgoingPositiveCircleParameter x d n S hn D7 P p z hz r hr hR c)).val.val ∉ sourceCapDivisor x d
  physical_degree_covered : ∀ (p : CapSurface x) (z : outgoingParameterOpen x d)
    (hz : z.val ∈ capSmoothSurfaceOpen x d p),
    ∃ (r : ℝ) (hr : 0 < r) (hR : r < outgoingPhysicalRadius x d z),
      circlePi1EquivInt
        (FundamentalGroup.mapOfEq
          (actualOutgoingPositiveCircleMap x d n S hn D7 P p z hz r hr
            (hR.trans (outgoingPhysicalRadius_lt_native x d z)))
          (actualOutgoingPositiveCircleMap_one x d n S hn D7 P p z hz r hr
            (hR.trans (outgoingPhysicalRadius_lt_native x d z))) positiveClass) =
        Multiplicative.ofAdd (n : ℤ) ∧
      ∀ c : Circle,
        D7PhysicalPointCovered x d n S hn D7
          (outgoingPhysicalCirclePoint x d n S hn D7 P p z hz r hr hR c) ∧
        normalComplexCLM (outgoingPositiveCircleParameter x d n S hn D7 P p z hz r hr
          (hR.trans (outgoingPhysicalRadius_lt_native x d z)) c).2.val ≠ 0 ∧
        ‖outgoingPositivePhysicalClock x d n S hn D7 P z p
          (projectionInTube x d n p
            (outgoingPositiveCircleParameter x d n S hn D7 P p z hz r hr
              (hR.trans (outgoingPhysicalRadius_lt_native x d z)) c))‖ = r

/-- Every field is proved from the pinned original parents and the actual GP03
record; no clock, positive normal frame, or degree conclusion is assumed. -/
theorem actualOutgoingClockData : OutgoingClockData x d n S hn D7 P where
  tangent_range := actual_outgoing_tangent_plane x d n S
  quotient_square := outgoingNormalQuotientEquiv_projection x d n S
  ordinary_tube := original_ordinary_tube_value x d
  ordinary_lift := outgoingNormalFrameLift_ordinary_derivative x d n S
  positive_native_basis := outgoing_positive_native_basis x d n S hn D7 P
  positive_quotient_square := outgoingPositiveQuotientEquiv_projection x d n S hn D7 P
  positive_lift := outgoingPositiveFrameLift_coordinate x d n S hn D7 P
  positive_frame_determinant := outgoing_to_bundle_basis_det_positive x d n S hn D7 P
  original_source_square := originalSourceCoordinates_projection x d n S
  original_clock_readback := original_normalClockMap_on_actual_quotient x d n S
  original_source_winding := original_source_clock_winding x d
  two_sided_clock := fun b w => nativeCorrection_clock b n w
  actual_positive_clock := outgoing_actual_positive_clock x d n S hn D7 P
  actual_positive_circle := outgoing_actual_positive_circle x d n S hn D7 P
  actual_positive_radius := outgoing_actual_positive_radius x d n S hn D7 P
  degree_n := actual_outgoing_positive_circle_degree x d n S hn D7 P
  degree_circle_exists := actual_outgoing_positive_degree_exists x d n S hn D7 P
  frame_projection_square := outgoing_frame_projection_square x d n S hn D7 P
  frame_actual_clock := outgoing_actual_projection_positive_frame x d n S hn D7 P
  frame_clock_transition := outgoing_positive_frame_transition_clock x d n S hn D7 P
  frame_radius_transition := outgoing_positive_frame_transition_radius x d n S hn D7 P
  d7_concrete_projection := same_D7_concrete_cap_projection x d n S hn D7
  d7_positive_circle := same_D7_outgoing_positive_circle x d n S hn D7 P
  d7_arrow_clock := same_D7_outgoing_arrow_clock x d n S hn D7
  d7_punctured_rotation := same_D7_outgoing_punctured_rotation x d n S hn D7
  actual_arrow_clock := actual_outgoing_arrow_clock x d n S hn D7
  actual_arrow_rotation := actual_outgoing_arrow_punctured_rotation x d n S hn D7
  physical_window := fun z => ⟨outgoingPhysicalRadius_pos x d z, outgoingPhysicalRadius_lt_native x d z⟩
  physical_whole_circle := outgoing_positive_whole_circle_in_physical_cap x d n S hn D7 P
  original_projection_not_divisor := outgoing_positive_projection_not_divisor x d n S hn D7 P
  physical_degree_covered := outgoing_physical_degree_covered x d n S hn D7 P

#print axioms actualOutgoingClockData
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P019OutgoingClock
