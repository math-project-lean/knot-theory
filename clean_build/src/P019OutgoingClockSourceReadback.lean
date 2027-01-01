import P019OutgoingClock
import P019OutgoingClockQuotient
import KnotHolonomy.ContractRevision20261109.SourceCapSourceNormalSign
import KnotHolonomy.ContractRevision20261109.SourceCapNormalClockWinding
import P019ClockOutgoingDegree
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P019OutgoingClockSourceReadback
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

open SourceCapNativeReferenceOrientation SourceActualCapNormalComplement
open SourceActualCapRelativeNormalMap

open P019OutgoingClock P019OutgoingClockQuotient
open SourceCapSourceNormalSign

/-- The old original SOURCE quotient coordinate, now descended from the literal
physical normal quotient through its actual ordinary native differential. -/
def originalSourceCoordinates (z : outgoingParameterOpen x d)
    (q : physicalNormalFiber x d n S (pushedOutgoingToFull x d S.completion z)) : ℝ × ℝ :=
  actualNativeSourceQuotient x d z.val
    (Complex.orthonormalBasisOneI.repr (outgoingNormalQuotientEquiv x d n S z q))

/-- Exact original SOURCE readback of every physical ambient representative.
This identifies the old cap clock with the same actual quotient, not a replacement line. -/
theorem originalSourceCoordinates_projection (z : outgoingParameterOpen x d) (v : V4) :
    originalSourceCoordinates x d n S z
      (physicalNormalProjection x d n S (pushedOutgoingToFull x d S.completion z) v) =
      capNormalCoordinates x d z.val ((outgoingPieceTangent x d n S z).symm v) := by
  obtain ⟨a, rfl⟩ := (outgoingOrdinaryTangent x d n S z).surjective v
  unfold originalSourceCoordinates
  rw [outgoingNormalQuotientEquiv_projection]
  change actualNativeSourceQuotient x d z.val
    (Complex.orthonormalBasisOneI.repr
      (normalComplexCLM (((outgoingOrdinaryTangent x d n S z).symm
        (outgoingOrdinaryTangent x d n S z a)).2))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  change actualNativeSourceQuotient x d z.val
    (Complex.orthonormalBasisOneI.repr (Complex.orthonormalBasisOneI.repr.symm a.2)) =
      capNormalCoordinates x d z.val
        ((outgoingPieceTangent x d n S z).symm
          (outgoingPieceTangent x d n S z (capNativeReferenceEquiv x d z.val
            (outgoingSurfaceParameterTangent x d z a.1, a.2))))
  rw [LinearIsometryEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply,
    actualNativeSourceQuotient_readback, capNativeReferenceEquiv_apply, map_add,
    capNormalCoordinates_tangent, capRelativeNormalDerivative_quotient, zero_add]

/-- In particular the original native normal lift has exactly its old SOURCE quotient coordinate. -/
theorem originalSourceCoordinates_native_lift (z : outgoingParameterOpen x d) (w : ℂ) :
    capNormalCoordinates x d z.val
      ((outgoingPieceTangent x d n S z).symm (outgoingNormalFrameLift x d n S z w)) =
      actualNativeSourceQuotient x d z.val (Complex.orthonormalBasisOneI.repr w) := by
  rw [← originalSourceCoordinates_projection]
  unfold originalSourceCoordinates
  rw [outgoingNormalFrameLift_coordinate]

open SourceCapNormalClockHomotopy SourceCapNormalClockWinding

/-- The old circle parameter is exactly the same native complex coordinate. -/
theorem original_circle_parameter (c : Circle) :
    nativeNormalPair.symm (normalCirclePair c) = Complex.orthonormalBasisOneI.repr (c : ℂ) := by
  apply nativeNormalPair.injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change normalCirclePair c =
    Complex.equivRealProdCLM (Complex.orthonormalBasisOneI.repr.symm
      (Complex.orthonormalBasisOneI.repr (c : ℂ)))
  rw [LinearIsometryEquiv.symm_apply_apply]
  rfl

/-- The contracted old `normalClockMap_original` is now read on the literal
physical quotient and the actual original ordinary cap normal lift. -/
theorem original_normalClockMap_on_actual_quotient (z : outgoingParameterOpen x d) (c : Circle) :
    (normalClockMap x d z.val 0 c : ℂ) =
      normalPairComplex (originalSourceCoordinates x d n S z
        (physicalNormalProjection x d n S (pushedOutgoingToFull x d S.completion z)
          (outgoingNormalFrameLift x d n S z (c : ℂ)))) /
      ‖normalPairComplex (originalSourceCoordinates x d n S z
        (physicalNormalProjection x d n S (pushedOutgoingToFull x d S.completion z)
          (outgoingNormalFrameLift x d n S z (c : ℂ))))‖ := by
  unfold originalSourceCoordinates
  rw [outgoingNormalFrameLift_coordinate, normalClockMap_original, original_circle_parameter]

/-- Equivalent representative formula shows the actual original SOURCE quotient
is obtained after the original outgoing ordinary inclusion is inverted. -/
theorem original_normalClockMap_on_actual_lift (z : outgoingParameterOpen x d) (c : Circle) :
    (normalClockMap x d z.val 0 c : ℂ) =
      normalPairComplex (capNormalCoordinates x d z.val
        ((outgoingPieceTangent x d n S z).symm (outgoingNormalFrameLift x d n S z (c : ℂ)))) /
      ‖normalPairComplex (capNormalCoordinates x d z.val
        ((outgoingPieceTangent x d n S z).symm (outgoingNormalFrameLift x d n S z (c : ℂ))))‖ := by
  rw [← originalSourceCoordinates_projection]
  exact original_normalClockMap_on_actual_quotient x d n S z c

/-- Existing SOURCE winding is kept as its original ±1 fact. -/
theorem original_source_clock_winding (z : outgoingParameterOpen x d) :
    KnotHolonomy.Topology.CircleFundamentalGroup.circlePi1EquivInt
      (nativeSourceClockPi1 x d z.val KnotHolonomy.Topology.CircleFundamentalGroup.positiveClass) =
        Multiplicative.ofAdd (sourceNormalInteger x d) :=
  nativeSourceClock_positive_winding x d z.val

/-- Existing source sign and the new actual degree-n projection are separate
maps on the same physical normal data, each with its own proved value. -/
theorem source_sign_and_actual_cap_degree (P : GP03Data x d n S hn D7)
    (p : CapSurface x) (z : outgoingParameterOpen x d)
    (hz : z.val ∈ capSmoothSurfaceOpen x d p)
    (r : ℝ) (hr : 0 < r) (hR : r < capLocalNativeRadius x d) :
    KnotHolonomy.Topology.CircleFundamentalGroup.circlePi1EquivInt
      (nativeSourceClockPi1 x d z.val KnotHolonomy.Topology.CircleFundamentalGroup.positiveClass) =
        Multiplicative.ofAdd (sourceNormalInteger x d) ∧
    KnotHolonomy.Topology.CircleFundamentalGroup.circlePi1EquivInt
      (FundamentalGroup.mapOfEq
        (P019Clock.actualOutgoingPositiveCircleMap x d n S hn D7 P p z hz r hr hR)
        (P019Clock.actualOutgoingPositiveCircleMap_one x d n S hn D7 P p z hz r hr hR)
        KnotHolonomy.Topology.CircleFundamentalGroup.positiveClass) = Multiplicative.ofAdd (n : ℤ) :=
  ⟨original_source_clock_winding x d z,
    P019Clock.actual_outgoing_positive_circle_degree x d n S hn D7 P p z hz r hr hR⟩

#print axioms originalSourceCoordinates_projection
#print axioms originalSourceCoordinates_native_lift
#print axioms original_normalClockMap_on_actual_quotient
#print axioms original_normalClockMap_on_actual_lift
#print axioms original_source_clock_winding
#print axioms source_sign_and_actual_cap_degree
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P019OutgoingClockSourceReadback
