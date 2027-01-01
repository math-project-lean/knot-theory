import CT01ActualOutgoingSquarePair
import CT01NativeSquarePositiveWinding
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualOutgoingPointIso
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open KnotHolonomy.Unknotting.KnotType
open GP031045V2 GP031047 GP031049 GP031050 GP031055 GP031058
open CT01CurrentOutgoingPhysicalProductCollar CT01CurrentOutgoingClosedMembership
open CT01CurrentLiteralSourceCircleHomeomorph CT01CurrentSurfaceCompactCoverPullback
open CT01OutgoingCutSignedClosure
attribute [local instance] quotientTopology
open CT01ActualRetainedClockAngleSquare CT01CurrentOutgoingPhysicalProductCollar
open CategoryTheory
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)

open CT01ActualOutgoingOpenSquare CT01OriginalOutgoingPointedProduct
open DifferentialGeometry.Topology
open CategoryTheory
local notation "T" => capAttachmentTimeOpen x d
local notation "Y" => OriginalSigma x d G
local notation "J" => (Ioo (0:ℝ) 1)

open CT01ActualOutgoingPointExcision CT01NativeSquareRadial
local notation "Q" => unitInterval × unitInterval

open CT01ActualOutgoingSquarePair
local notation "p0" => CT01NativeSquareRadial.center

theorem center_in_exact_real_square_interior : p0 ∈ nativeSquareInterior := by
  change (1/2:ℝ) ∈ Ioo 0 1 ∧ (1/2:ℝ) ∈ Ioo 0 1
  constructor <;> constructor <;> norm_num

theorem actual_square_chart_same_source
    (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) :
    (sameNativeSquareOpenPartialHomeomorph x d G t η hη hlt).source = nativeSquareInterior := rfl

theorem actual_square_chart_same_posting
    (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) (w : Q) :
    sameNativeSquareOpenPartialHomeomorph x d G t η hη hlt w =
      exactNativeSquarePosting x d G t η hη hlt w := rfl

theorem actual_chart_inverse_puncture
    (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) :
    ((sameNativeSquareOpenPartialHomeomorph x d G t η hη hlt).symm ''
      ({sameOutgoingPoint x d G t η hη hlt} : Set Y))ᶜ = puncture := by
  let e := sameNativeSquareOpenPartialHomeomorph x d G t η hη hlt
  let q := sameOutgoingPoint x d G t η hη hlt
  have hp : p0 ∈ e.source := center_in_exact_real_square_interior
  have he : e p0 = q := exact_native_square_posts_center x d G t η hη hlt
  change (e.symm '' ({q}:Set Y))ᶜ = puncture
  rw [Set.image_singleton,←he,e.left_inv hp]
  rfl

/-- The local H₂ groups joined by the actual no-swap square chart at the
same genuine outgoing point. The chart is the exact posted square, not a
synthetic model chart on a different copy of the completed surface. -/
def originalOutgoingSquarePairIso
    (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) :
    integralRelativeHomology 2 puncture ≅
      integralRelativeHomology 2 (({sameOutgoingPoint x d G t η hη hlt}:Set Y)ᶜ) := by
  letI : T2Space Y := GP031054.originalSigmaHausdorff x d G
  let e := sameNativeSquareOpenPartialHomeomorph x d G t η hη hlt
  let q := sameOutgoingPoint x d G t η hη hlt
  have hp : p0 ∈ e.source := center_in_exact_real_square_interior
  have he : e p0 = q := exact_native_square_posts_center x d G t η hη hlt
  have hq : ({q}:Set Y) ⊆ e.target := singleton_subset_iff.mpr (he ▸ e.map_source hp)
  have Aeq : integralRelativeHomology 2 ((e.symm '' ({q}:Set Y))ᶜ) =
      integralRelativeHomology 2 puncture :=
    congrArg (integralRelativeHomology 2) (actual_chart_inverse_puncture x d G t η hη hlt)
  exact (eqToIso Aeq.symm).trans (integralRelativeHomologyOpenPartialHomeomorphIso 2 e _ isCompact_singleton hq)

open CT01NativeSquareBoundaryLift CT01NativeSquarePerimeter CT01NativeSquarePositiveWinding
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczCircle

/-- The +1 integer coordinate of the actual chart's local generator on the
literal original filled surface at the same physical outgoing point. -/
theorem actual_same_outgoing_chart_integral_unit
    (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) :
    let E := (originalOutgoingSquarePairIso x d G t η hη hlt).toLinearEquiv
    let mu := E (squareRelative2ClassZ p0 center_interior)
    circleH1CoordinatesZ (integralSingularHomologyMap 1 normalizedPuncturedSquareClock
      (integralRelativeConnecting 1 puncture (E.symm mu))) = 1 := by
  let E := (originalOutgoingSquarePairIso x d G t η hη hlt).toLinearEquiv
  let mu : integralRelativeHomology 2 puncture := squareRelative2ClassZ p0 center_interior
  let test : integralRelativeHomology 2 puncture → ℤ := fun z =>
    circleH1CoordinatesZ (integralSingularHomologyMap 1 normalizedPuncturedSquareClock
      (integralRelativeConnecting 1 puncture z))
  show test (E.symm (E mu)) = 1
  exact (congrArg test (E.symm_apply_apply mu)).trans native_square_connecting_degree_one

#print axioms actual_same_outgoing_chart_integral_unit
#print axioms actual_chart_inverse_puncture
#print axioms originalOutgoingSquarePairIso
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualOutgoingPointIso
