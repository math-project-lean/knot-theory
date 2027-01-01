import P019ClockCore
noncomputable section
set_option autoImplicit false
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
open KnotHolonomy.Topology.CircleFundamentalGroup

/-- A full punctured circle is available in the original normal window at every point. -/
theorem incoming_circle_radius_exists (z : physicalIncomingDisk) :
    ∃ r : ℝ, 0 < r ∧ ∀ c : Circle, r • (c : ℂ) ∈ incomingNormalWindow z := by
  obtain ⟨eps, heps, hball⟩ := Metric.isOpen_iff.mp (incomingNormalWindow_open z)
    0 (incomingNormalWindow_zero z)
  refine ⟨eps / 2, half_pos heps, ?_⟩
  intro c
  apply hball
  change dist ((eps / 2 : ℝ) • (c : ℂ)) 0 < eps
  rw [dist_zero_right, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
    abs_of_pos (half_pos heps)]
  linarith

/-- The actual punctured normal point uses the exact quotient-clock coordinate. -/
theorem incoming_quotient_circle_readback (z : physicalIncomingDisk) (r : ℝ) (c : Circle) :
    incomingNormalQuotientEquiv x d n S z
      (physicalNormalProjection x d n S (incomingDiskInDivisor x d S.completion z)
        (incomingNormalFrameLift x d n S z (r • (c : ℂ)))) = r • (c : ℂ) :=
  incomingNormalFrameLift_coordinate x d n S z _

theorem incoming_actual_circle_clock (z : physicalIncomingDisk)
    (r : ℝ) (hr : 0 < r) (c : Circle)
    (hwin : r • (c : ℂ) ∈ incomingNormalWindow z) :
    incomingNormalCoordinate
      (incomingNativeBallMap n (incomingNormalPoint z (r • (c : ℂ)) hwin)).val =
      r • (nativeCircleMap n c : ℂ) := by
  rw [actual_same_normal_frame_positive_radius_clock n z r hr c (Circle.norm_coe c) hwin]
  rw [nativeCircleMap_coe, GP041074.original_unit_circle_clock n c (Circle.norm_coe c)]

theorem incoming_actual_circle_radius (z : physicalIncomingDisk)
    (r : ℝ) (hr : 0 < r) (c : Circle)
    (hwin : r • (c : ℂ) ∈ incomingNormalWindow z) :
    ‖incomingNormalCoordinate
      (incomingNativeBallMap n (incomingNormalPoint z (r • (c : ℂ)) hwin)).val‖ = r := by
  rw [incoming_actual_circle_clock n z r hr c hwin, norm_smul,
    Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos hr]

theorem incoming_actual_normalized_clock (z : physicalIncomingDisk)
    (r : ℝ) (hr : 0 < r) (c : Circle)
    (hwin : r • (c : ℂ) ∈ incomingNormalWindow z) :
    (r⁻¹ : ℝ) • incomingNormalCoordinate
      (incomingNativeBallMap n (incomingNormalPoint z (r • (c : ℂ)) hwin)).val =
      (nativeCircleMap n c : ℂ) := by
  rw [incoming_actual_circle_clock n z r hr c hwin]
  simp only [smul_smul, inv_mul_cancel₀ (ne_of_gt hr), one_smul]

/-- This map is the normalized readout of the actual incoming ball projection,
not a power map substituted as input. -/
def actualIncomingCircleMap (z : physicalIncomingDisk) (r : ℝ) (hr : 0 < r)
    (hwin : ∀ c : Circle, r • (c : ℂ) ∈ incomingNormalWindow z) : C(Circle, Circle) where
  toFun c := ⟨(r⁻¹ : ℝ) • incomingNormalCoordinate
    (incomingNativeBallMap n (incomingNormalPoint z (r • (c : ℂ)) (hwin c))).val, by
      change dist _ 0 = 1
      rw [dist_zero_right, incoming_actual_normalized_clock n z r hr c (hwin c)]
      exact Circle.norm_coe _⟩
  continuous_toFun := by
    convert (nativeCircleMap n).continuous using 1
    funext c
    apply Circle.ext
    exact incoming_actual_normalized_clock n z r hr c (hwin c)

theorem actualIncomingCircleMap_eq (z : physicalIncomingDisk) (r : ℝ) (hr : 0 < r)
    (hwin : ∀ c : Circle, r • (c : ℂ) ∈ incomingNormalWindow z) :
    actualIncomingCircleMap n z r hr hwin = nativeCircleMap n := by
  ext c
  exact incoming_actual_normalized_clock n z r hr c (hwin c)

theorem actualIncomingCircleMap_one (z : physicalIncomingDisk) (r : ℝ) (hr : 0 < r)
    (hwin : ∀ c : Circle, r • (c : ℂ) ∈ incomingNormalWindow z) :
    actualIncomingCircleMap n z r hr hwin 1 = 1 := by
  rw [actualIncomingCircleMap_eq]
  exact nativeCircleMap_one n

/-- Literal actual incoming projection has degree n in the original positive normal clock. -/
theorem actual_incoming_circle_degree (z : physicalIncomingDisk) (r : ℝ) (hr : 0 < r)
    (hwin : ∀ c : Circle, r • (c : ℂ) ∈ incomingNormalWindow z) :
    circlePi1EquivInt
      (FundamentalGroup.mapOfEq (actualIncomingCircleMap n z r hr hwin)
        (actualIncomingCircleMap_one n z r hr hwin) positiveClass) =
      Multiplicative.ofAdd (n : ℤ) := by
  simpa only [actualIncomingCircleMap_eq, nativeCirclePi1] using nativeCircle_degree n

/-- Every original incoming point admits an actual positive-radius degree-n circle. -/
theorem actual_incoming_degree_exists (z : physicalIncomingDisk) :
    ∃ (r : ℝ) (hr : 0 < r)
      (hwin : ∀ c : Circle, r • (c : ℂ) ∈ incomingNormalWindow z),
      circlePi1EquivInt
        (FundamentalGroup.mapOfEq (actualIncomingCircleMap n z r hr hwin)
          (actualIncomingCircleMap_one n z r hr hwin) positiveClass) =
        Multiplicative.ofAdd (n : ℤ) := by
  obtain ⟨r, hr, hwin⟩ := incoming_circle_radius_exists z
  exact ⟨r, hr, hwin, actual_incoming_circle_degree n z r hr hwin⟩

#print axioms incoming_circle_radius_exists
#print axioms incoming_actual_circle_clock
#print axioms actual_incoming_circle_degree
#print axioms actual_incoming_degree_exists
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P019Clock
