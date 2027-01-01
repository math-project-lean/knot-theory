import P019OutgoingClockQuotient

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P019NormalOutgoingCalibration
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

open GP031067Consumer GP041070 GP041071 GP041073 GP031059
open TE09PhysicalNormal TE09NormalDensity
open GP041075 GP041076 GP041077 GP041078
open P019NormalBundle
variable (P : GP03Data x d n S hn D7)


open P019OutgoingClockQuotient

/-- The only correction used at the outgoing native end is ordinary complex
conjugation, applied to both the source and target native coordinate. -/
def nativeCorrection (negative : Bool) : ℂ ≃L[ℝ] ℂ :=
  if negative then Complex.conjCLE else ContinuousLinearEquiv.refl ℝ ℂ

@[simp] theorem nativeCorrection_symm (negative : Bool) :
    (nativeCorrection negative).symm = nativeCorrection negative := by
  cases negative <;> rfl

@[simp] theorem nativeCorrection_involutive (negative : Bool) (w : ℂ) :
    nativeCorrection negative (nativeCorrection negative w) = w := by
  simpa only [nativeCorrection_symm] using (nativeCorrection negative).apply_symm_apply w

@[simp] theorem nativeCorrection_norm (negative : Bool) (w : ℂ) :
    ‖nativeCorrection negative w‖ = ‖w‖ := by
  cases negative
  · rfl
  · exact Complex.norm_conj w

/-- Simultaneous conjugation commutes with the exact original native map for
all n, including n = 2. -/
theorem nativeComplexCover_conj (m : ℕ) (w : ℂ) :
    nativeComplexCover m (starRingEnd ℂ w) = starRingEnd ℂ (nativeComplexCover m w) := by
  rw [GP041074.original_radial_clock_formula, GP041074.original_radial_clock_formula]
  simp

theorem nativeCorrection_clock (negative : Bool) (m : ℕ) (w : ℂ) :
    nativeCorrection negative (nativeComplexCover m (nativeCorrection negative w)) =
      nativeComplexCover m w := by
  cases negative
  · rfl
  · change starRingEnd ℂ (nativeComplexCover m (starRingEnd ℂ w)) = _
    rw [nativeComplexCover_conj, Complex.conj_conj]

section ComplexFrame
variable {Q : Type*} [AddCommGroup Q] [Module ℝ Q]

def complexFrameBasis (F : Q ≃ₗ[ℝ] ℂ) : Module.Basis (Fin 2) ℝ Q :=
  Complex.orthonormalBasisOneI.toBasis.map F.symm

theorem complexFrameBasis_conj (F : Q ≃ₗ[ℝ] ℂ) :
    (complexFrameBasis (F.trans Complex.conjCLE.toLinearEquiv) : Fin 2 → Q) =
      Function.update (complexFrameBasis F) 1 (-complexFrameBasis F 1) := by
  funext i
  fin_cases i <;>
    simp [complexFrameBasis, Complex.toBasis_orthonormalBasisOneI, Complex.coe_basisOneI]
  change F.symm (starRingEnd ℂ Complex.I) = -F.symm Complex.I
  rw [Complex.conj_I, map_neg]

theorem complexFrameBasis_correction (F : Q ≃ₗ[ℝ] ℂ)
    (A : Q [⋀^Fin 2]→ₗ[ℝ] ℝ) (negative : Bool) :
    A (complexFrameBasis (F.trans (nativeCorrection negative).toLinearEquiv)) =
      (if negative then -1 else 1) * A (complexFrameBasis F) := by
  cases negative
  · change A (complexFrameBasis F) = 1 * A (complexFrameBasis F)
    rw [one_mul]
  · rw [show nativeCorrection true = Complex.conjCLE from rfl,
      complexFrameBasis_conj, A.map_update_neg, Function.update_eq_self]
    simp

end ComplexFrame

/-- Orientation measurement on the actual ordinary native quotient basis,
using exactly the global area already used for the normal bundle. -/
def outgoingNativeArea (z : outgoingParameterOpen x d) : ℝ :=
  actualNormalForm x d n S hn D7 P (pushedOutgoingToFull x d S.completion z)
    (outgoingClockQuotientBasis x d n S z)

theorem outgoingNativeArea_ne_zero (z : outgoingParameterOpen x d) :
    outgoingNativeArea x d n S hn D7 P z ≠ 0 := by
  intro hz
  exact actualNormalForm_ne_zero x d n S hn D7 P _
    (((actualNormalForm x d n S hn D7 P _).map_basis_eq_zero_iff
      (outgoingClockQuotientBasis x d n S z)).mp hz)

/-- This sign is determined by the actual tangent-first normal orientation;
it is not an additional orientation parameter or a positivity hypothesis. -/
def outgoingConjugate (z : outgoingParameterOpen x d) : Bool :=
  decide (outgoingNativeArea x d n S hn D7 P z < 0)

def outgoingPositiveQuotientEquiv (z : outgoingParameterOpen x d) :
    physicalNormalFiber x d n S (pushedOutgoingToFull x d S.completion z) ≃ₗ[ℝ] ℂ :=
  (outgoingNormalQuotientEquiv x d n S z).trans
    (nativeCorrection (outgoingConjugate x d n S hn D7 P z)).toLinearEquiv

def outgoingPositiveClockBasis (z : outgoingParameterOpen x d) :
    Module.Basis (Fin 2) ℝ
      (physicalNormalFiber x d n S (pushedOutgoingToFull x d S.completion z)) :=
  complexFrameBasis (outgoingPositiveQuotientEquiv x d n S hn D7 P z)

theorem outgoing_positive_native_basis (z : outgoingParameterOpen x d) :
    0 < actualNormalForm x d n S hn D7 P (pushedOutgoingToFull x d S.completion z)
      (outgoingPositiveClockBasis x d n S hn D7 P z) := by
  unfold outgoingPositiveClockBasis outgoingPositiveQuotientEquiv
  rw [complexFrameBasis_correction]
  change 0 < (if outgoingConjugate x d n S hn D7 P z then -1 else 1) *
    outgoingNativeArea x d n S hn D7 P z
  rcases lt_or_gt_of_ne (outgoingNativeArea_ne_zero x d n S hn D7 P z) with hneg | hpos
  · simpa [outgoingConjugate, hneg] using neg_pos.mpr hneg
  · simpa [outgoingConjugate, not_lt.mpr (le_of_lt hpos)] using hpos

theorem outgoingPositiveQuotientEquiv_projection (z : outgoingParameterOpen x d) (v : V4) :
    outgoingPositiveQuotientEquiv x d n S hn D7 P z
      (physicalNormalProjection x d n S (pushedOutgoingToFull x d S.completion z) v) =
      nativeCorrection (outgoingConjugate x d n S hn D7 P z)
        (outgoingPhysicalNormalReadout x d n S z v) := rfl

def outgoingPositiveFrameLift (z : outgoingParameterOpen x d) (w : ℂ) : V4 :=
  outgoingNormalFrameLift x d n S z
    (nativeCorrection (outgoingConjugate x d n S hn D7 P z) w)

theorem outgoingPositiveFrameLift_coordinate (z : outgoingParameterOpen x d) (w : ℂ) :
    outgoingPositiveQuotientEquiv x d n S hn D7 P z
      (physicalNormalProjection x d n S (pushedOutgoingToFull x d S.completion z)
        (outgoingPositiveFrameLift x d n S hn D7 P z w)) = w := by
  change nativeCorrection _ (outgoingNormalQuotientEquiv x d n S z
    (physicalNormalProjection x d n S _
      (outgoingNormalFrameLift x d n S z (nativeCorrection _ w)))) = w
  rw [outgoingNormalFrameLift_coordinate, nativeCorrection_involutive]

theorem outgoingPositiveClockBasis_lifts (z : outgoingParameterOpen x d) (i : Fin 2) :
    physicalNormalProjection x d n S (pushedOutgoingToFull x d S.completion z)
      (outgoingPositiveFrameLift x d n S hn D7 P z (Complex.orthonormalBasisOneI i)) =
      outgoingPositiveClockBasis x d n S hn D7 P z i := by
  apply (outgoingPositiveQuotientEquiv x d n S hn D7 P z).injective
  rw [outgoingPositiveFrameLift_coordinate]
  simp [outgoingPositiveClockBasis, complexFrameBasis]

/-- Every produced positive bundle chart has a positive determinant relative
to this same actual, sign-calibrated native quotient frame. -/
theorem outgoing_to_bundle_basis_det_positive
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (z : outgoingParameterOpen x d)
    (hz : pushedOutgoingToFull x d S.completion z ∈
      (positiveFrameCover x d n S hn D7 P).source i) :
    0 < (outgoingPositiveClockBasis x d n S hn D7 P z).det
      (TE09.LocalFrame.basis ((positiveFrameCover x d n S hn D7 P).frame i
        (pushedOutgoingToFull x d S.completion z))) :=
  positive_normal_basis_transition x d n S (pushedOutgoingToFull x d S.completion z)
    (actualNormalForm x d n S hn D7 P (pushedOutgoingToFull x d S.completion z))
    (outgoingPositiveClockBasis x d n S hn D7 P z)
    (TE09.LocalFrame.basis ((positiveFrameCover x d n S hn D7 P).frame i
      (pushedOutgoingToFull x d S.completion z)))
    (outgoing_positive_native_basis x d n S hn D7 P z)
    (positive_normal_basis x d n S hn D7 P i _ hz)

#print axioms nativeCorrection_clock
#print axioms outgoing_positive_native_basis
#print axioms outgoingPositiveFrameLift_coordinate
#print axioms outgoing_to_bundle_basis_det_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P019NormalOutgoingCalibration
