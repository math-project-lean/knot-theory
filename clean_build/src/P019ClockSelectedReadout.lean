import P019MixedArrowClocks
import P019OutgoingClockSelected
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P019Clock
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


open P019MixedArrowClocks P019NormalOutgoingWindow SourceActualCapContractibleCharts

/-- Normalization of a physical readout by its original strictly positive
radius. The underlying function is the supplied physical readout itself. -/
def normalizedPhysicalReadoutMap (n : ℕ) (r : ℝ) (hr : 0 < r)
    (readout : Circle → ℂ)
    (hreadout : ∀ c, readout c = r • (nativeCircleMap n c : ℂ)) : C(Circle, Circle) where
  toFun c := ⟨r⁻¹ • readout c, by
    rw [hreadout, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    exact (nativeCircleMap n c).property⟩
  continuous_toFun := by
    convert (nativeCircleMap n).continuous using 1
    funext c
    apply Subtype.ext
    simp only [hreadout, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

theorem normalizedPhysicalReadoutMap_eq (n : ℕ) (r : ℝ) (hr : 0 < r)
    (readout : Circle → ℂ)
    (hreadout : ∀ c, readout c = r • (nativeCircleMap n c : ℂ)) :
    normalizedPhysicalReadoutMap n r hr readout hreadout = nativeCircleMap n := by
  ext c
  simp only [normalizedPhysicalReadoutMap, ContinuousMap.coe_mk, hreadout,
    smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

theorem normalizedPhysicalReadoutMap_one (n : ℕ) (r : ℝ) (hr : 0 < r)
    (readout : Circle → ℂ)
    (hreadout : ∀ c, readout c = r • (nativeCircleMap n c : ℂ)) :
    normalizedPhysicalReadoutMap n r hr readout hreadout 1 = 1 := by
  rw [normalizedPhysicalReadoutMap_eq]
  exact nativeCircleMap_one n

theorem normalizedPhysicalReadoutMap_degree (n : ℕ) (r : ℝ) (hr : 0 < r)
    (readout : Circle → ℂ)
    (hreadout : ∀ c, readout c = r • (nativeCircleMap n c : ℂ)) :
    circlePi1EquivInt (FundamentalGroup.mapOfEq
      (normalizedPhysicalReadoutMap n r hr readout hreadout)
      (normalizedPhysicalReadoutMap_one n r hr readout hreadout) positiveClass) =
      Multiplicative.ofAdd (n : ℤ) := by
  simpa only [normalizedPhysicalReadoutMap_eq, nativeCirclePi1] using nativeCircle_degree n

/-- The actual selected D7 projection, viewed in the original physical
incoming image using its proved projection equation. -/
def selectedIncomingReadoutPoint (z : physicalIncomingDisk) (r : ℝ)
    (hwin : ∀ c : Circle, r • (c : ℂ) ∈ incomingNormalWindow z)
    (i : Fin D7.charts.finite.size) (γ : C(Circle, V4))
    (hp : ∀ c : Circle, D7.native.projection i (γ c) =
      Geometry.GP942.Rescue809.incomingInclusion x d S.completion
        (incomingNativeBallMap n (incomingNormalPoint z (r • (c : ℂ)) (hwin c))))
    (c : Circle) : incomingPhysicalImage x d n S :=
  ⟨D7.native.projection i (γ c),
    ⟨incomingNativeBallMap n (incomingNormalPoint z (r • (c : ℂ)) (hwin c)), (hp c).symm⟩⟩

theorem selectedIncomingReadoutPoint_clock (z : physicalIncomingDisk) (r : ℝ) (hr : 0 < r)
    (hwin : ∀ c : Circle, r • (c : ℂ) ∈ incomingNormalWindow z)
    (i : Fin D7.charts.finite.size) (γ : C(Circle, V4))
    (hp : ∀ c : Circle, D7.native.projection i (γ c) =
      Geometry.GP942.Rescue809.incomingInclusion x d S.completion
        (incomingNativeBallMap n (incomingNormalPoint z (r • (c : ℂ)) (hwin c))))
    (c : Circle) :
    incomingPhysicalReadout x d n S (selectedIncomingReadoutPoint x d n S hn D7 z r hwin i γ hp c) =
      r • (nativeCircleMap n c : ℂ) := by
  have he : selectedIncomingReadoutPoint x d n S hn D7 z r hwin i γ hp c =
      ⟨Geometry.GP942.Rescue809.incomingInclusion x d S.completion
        (incomingNativeBallMap n (incomingNormalPoint z (r • (c : ℂ)) (hwin c))),
        ⟨_, rfl⟩⟩ := Subtype.ext (hp c)
  rw [he, incomingPhysicalReadout_of_point]
  exact incoming_actual_circle_clock n z r hr c (hwin c)

/-- Degree is measured on the literal selected D7 projection followed by the
original incoming physical inverse readout, normalized by its original radius. -/
def selectedIncomingCircleMap (z : physicalIncomingDisk) (r : ℝ) (hr : 0 < r)
    (hwin : ∀ c : Circle, r • (c : ℂ) ∈ incomingNormalWindow z)
    (i : Fin D7.charts.finite.size) (γ : C(Circle, V4))
    (hp : ∀ c : Circle, D7.native.projection i (γ c) =
      Geometry.GP942.Rescue809.incomingInclusion x d S.completion
        (incomingNativeBallMap n (incomingNormalPoint z (r • (c : ℂ)) (hwin c)))) : C(Circle, Circle) :=
  normalizedPhysicalReadoutMap n r hr
    (fun c => incomingPhysicalReadout x d n S
      (selectedIncomingReadoutPoint x d n S hn D7 z r hwin i γ hp c))
    (selectedIncomingReadoutPoint_clock x d n S hn D7 z r hr hwin i γ hp)

theorem selectedIncomingCircleMap_one (z : physicalIncomingDisk) (r : ℝ) (hr : 0 < r)
    (hwin : ∀ c : Circle, r • (c : ℂ) ∈ incomingNormalWindow z)
    (i : Fin D7.charts.finite.size) (γ : C(Circle, V4))
    (hp : ∀ c : Circle, D7.native.projection i (γ c) =
      Geometry.GP942.Rescue809.incomingInclusion x d S.completion
        (incomingNativeBallMap n (incomingNormalPoint z (r • (c : ℂ)) (hwin c)))) :
    selectedIncomingCircleMap x d n S hn D7 z r hr hwin i γ hp 1 = 1 :=
  normalizedPhysicalReadoutMap_one n r hr _ _

theorem selectedIncomingCircleMap_degree (z : physicalIncomingDisk) (r : ℝ) (hr : 0 < r)
    (hwin : ∀ c : Circle, r • (c : ℂ) ∈ incomingNormalWindow z)
    (i : Fin D7.charts.finite.size) (γ : C(Circle, V4))
    (hp : ∀ c : Circle, D7.native.projection i (γ c) =
      Geometry.GP942.Rescue809.incomingInclusion x d S.completion
        (incomingNativeBallMap n (incomingNormalPoint z (r • (c : ℂ)) (hwin c)))) :
    circlePi1EquivInt (FundamentalGroup.mapOfEq
      (selectedIncomingCircleMap x d n S hn D7 z r hr hwin i γ hp)
      (selectedIncomingCircleMap_one x d n S hn D7 z r hr hwin i γ hp) positiveClass) =
      Multiplicative.ofAdd (n : ℤ) :=
  normalizedPhysicalReadoutMap_degree n r hr _ _

/-- The literal D7 outgoing projection in the original physical cap image. -/
def selectedOutgoingReadoutPoint (z : outgoingParameterOpen x d) (r : ℝ) (hr : 0 < r)
    (hR : r < outgoingPhysicalRadius x d z)
    (i : Fin D7.charts.finite.size) (γ : C(Circle, V4))
    (hp : ∀ c : Circle, D7.native.projection i (γ c) =
      outgoingPhysicalCirclePoint x d n S hn D7 P z.val z
        (capContractibleChart_self x d z.val) r hr hR c)
    (c : Circle) : outgoingPhysicalImage x d n S z.val :=
  ⟨D7.native.projection i (γ c),
    ⟨⟨projectionInTube x d n z.val
      (outgoingPositiveCircleParameter x d n S hn D7 P z.val z
        (capContractibleChart_self x d z.val) r hr
        (hR.trans (outgoingPhysicalRadius_lt_native x d z)) c),
      outgoing_positive_whole_circle_in_physical_cap x d n S hn D7 P z.val z
        (capContractibleChart_self x d z.val) r hr hR c⟩, (hp c).symm⟩⟩

theorem selectedOutgoingReadoutPoint_clock (z : outgoingParameterOpen x d) (r : ℝ) (hr : 0 < r)
    (hR : r < outgoingPhysicalRadius x d z)
    (i : Fin D7.charts.finite.size) (γ : C(Circle, V4))
    (hp : ∀ c : Circle, D7.native.projection i (γ c) =
      outgoingPhysicalCirclePoint x d n S hn D7 P z.val z
        (capContractibleChart_self x d z.val) r hr hR c)
    (c : Circle) :
    nativeCorrection (outgoingConjugate x d n S hn D7 P z)
      (outgoingPhysicalReadout x d n S z.val
        (selectedOutgoingReadoutPoint x d n S hn D7 P z r hr hR i γ hp c)) =
      r • (nativeCircleMap n c : ℂ) := by
  let a := outgoingPositiveCircleParameter x d n S hn D7 P z.val z
    (capContractibleChart_self x d z.val) r hr
    (hR.trans (outgoingPhysicalRadius_lt_native x d z)) c
  let hphysical := outgoing_positive_whole_circle_in_physical_cap x d n S hn D7 P z.val z
    (capContractibleChart_self x d z.val) r hr hR c
  have he : selectedOutgoingReadoutPoint x d n S hn D7 P z r hr hR i γ hp c =
      outgoingProjectionReadoutPoint x d n S z.val a hphysical := Subtype.ext (hp c)
  rw [he]
  unfold outgoingProjectionReadoutPoint
  rw [outgoingPhysicalReadout_of_point]
  exact outgoing_actual_positive_circle x d n S hn D7 P z.val z
    (capContractibleChart_self x d z.val) r hr
    (hR.trans (outgoingPhysicalRadius_lt_native x d z)) c

/-- The actual selected outgoing projection read with the same positive
normal correction and normalized only by the original physical radius. -/
def selectedOutgoingCircleMap (z : outgoingParameterOpen x d) (r : ℝ) (hr : 0 < r)
    (hR : r < outgoingPhysicalRadius x d z)
    (i : Fin D7.charts.finite.size) (γ : C(Circle, V4))
    (hp : ∀ c : Circle, D7.native.projection i (γ c) =
      outgoingPhysicalCirclePoint x d n S hn D7 P z.val z
        (capContractibleChart_self x d z.val) r hr hR c) : C(Circle, Circle) :=
  normalizedPhysicalReadoutMap n r hr
    (fun c => nativeCorrection (outgoingConjugate x d n S hn D7 P z)
      (outgoingPhysicalReadout x d n S z.val
        (selectedOutgoingReadoutPoint x d n S hn D7 P z r hr hR i γ hp c)))
    (selectedOutgoingReadoutPoint_clock x d n S hn D7 P z r hr hR i γ hp)

theorem selectedOutgoingCircleMap_one (z : outgoingParameterOpen x d) (r : ℝ) (hr : 0 < r)
    (hR : r < outgoingPhysicalRadius x d z)
    (i : Fin D7.charts.finite.size) (γ : C(Circle, V4))
    (hp : ∀ c : Circle, D7.native.projection i (γ c) =
      outgoingPhysicalCirclePoint x d n S hn D7 P z.val z
        (capContractibleChart_self x d z.val) r hr hR c) :
    selectedOutgoingCircleMap x d n S hn D7 P z r hr hR i γ hp 1 = 1 :=
  normalizedPhysicalReadoutMap_one n r hr _ _

theorem selectedOutgoingCircleMap_degree (z : outgoingParameterOpen x d) (r : ℝ) (hr : 0 < r)
    (hR : r < outgoingPhysicalRadius x d z)
    (i : Fin D7.charts.finite.size) (γ : C(Circle, V4))
    (hp : ∀ c : Circle, D7.native.projection i (γ c) =
      outgoingPhysicalCirclePoint x d n S hn D7 P z.val z
        (capContractibleChart_self x d z.val) r hr hR c) :
    circlePi1EquivInt (FundamentalGroup.mapOfEq
      (selectedOutgoingCircleMap x d n S hn D7 P z r hr hR i γ hp)
      (selectedOutgoingCircleMap_one x d n S hn D7 P z r hr hR i γ hp) positiveClass) =
      Multiplicative.ofAdd (n : ℤ) :=
  normalizedPhysicalReadoutMap_degree n r hr _ _

#print axioms selectedIncomingCircleMap_degree
#print axioms selectedOutgoingCircleMap_degree
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P019Clock
