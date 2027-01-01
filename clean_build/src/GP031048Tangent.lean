import GP031048InDivisor
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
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
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)
local notation "I4" => 𝓘(ℝ,V4)
local notation "I2" => 𝓡 2

local notation "V2" => EuclideanSpace ℝ (Fin 2)
def incomingDiskToBall (z : physicalIncomingDisk) : incomingCapBall := (incomingPlaneDiskHomeomorph z).val
def incomingDiskPointInX (z : physicalIncomingDisk) : ActualTwoCapAttachment x d G := (incomingDiskInDivisor x d G z).val
theorem incomingDiskToBall_smooth : ContMDiff I2 I4 ∞ incomingDiskToBall := by
  apply (ContMDiff.subtypeVal_comp_iff _ _).mp
  exact physicalPlaneIn.contMDiff.comp contMDiff_subtype_val
theorem incomingDiskToBall_derivative (z : physicalIncomingDisk) :
    (mfderiv I2 I4 incomingDiskToBall z : V2 →L[ℝ] V4) = physicalPlaneIn := by
  let a : physicalIncomingDisk → V2 := Subtype.val
  let b : incomingCapBall → V4 := Subtype.val
  have e : b ∘ incomingDiskToBall = physicalPlaneIn ∘ a := rfl
  have eq : (mfderiv I2 I4 (b ∘ incomingDiskToBall) z : V2 →L[ℝ] V4) = mfderiv I2 I4 (physicalPlaneIn ∘ a) z := rfl
  rw [mfderiv_comp z ((contMDiff_subtype_val (n:=∞) (incomingDiskToBall z)).mdifferentiableAt (by simp))
    ((incomingDiskToBall_smooth z).mdifferentiableAt (by simp)), openModelInclusion_mfderiv_eq_id,
    mfderiv_comp z ((physicalPlaneIn.contMDiff (n:=∞) z.val).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n:=∞) z).mdifferentiableAt (by simp)),openModelInclusion_mfderiv_eq_id] at eq
  have ll : (mfderiv I2 I4 physicalPlaneIn z.val : V2 →L[ℝ] V4) = physicalPlaneIn :=
    (show (mfderiv I2 I4 physicalPlaneIn z.val : V2 →L[ℝ] V4) = fderiv ℝ physicalPlaneIn z.val from mfderiv_eq_fderiv).trans
      physicalPlaneIn.fderiv
  exact (show _ = mfderiv I2 I4 physicalPlaneIn z.val from eq).trans ll
theorem incomingDiskPointInX_derivative (P : GP01Data x d G) (z : physicalIncomingDisk) :
    letI := actualPieceChartedSpace x d G
    mfderiv I2 I4 (incomingDiskPointInX x d G) z =
      (mfderiv I4 I4 (incomingInclusion x d G) (incomingDiskToBall z)).comp physicalPlaneIn := by
  let := actualPieceChartedSpace x d G
  let := actualOrdinaryIsManifold x d G P
  have hg : ContMDiff I4 I4 ∞ (incomingInclusion x d G) :=
    contMDiff_subtype_val.comp (incomingPieceDiffeomorph x d G P).contMDiff
  change mfderiv I2 I4 ((incomingInclusion x d G) ∘ incomingDiskToBall) z = _
  rw [mfderiv_comp z ((hg _).mdifferentiableAt (by simp)) ((incomingDiskToBall_smooth z).mdifferentiableAt (by simp)),
    incomingDiskToBall_derivative]
theorem incomingDiskPointInX_derivative_injective (P : GP01Data x d G) (z : physicalIncomingDisk) :
    letI := actualPieceChartedSpace x d G
    Injective (mfderiv I2 I4 (incomingDiskPointInX x d G) z) := by
  let := actualPieceChartedSpace x d G
  let := actualOrdinaryIsManifold x d G P
  change Injective (mfderiv I2 I4 (incomingDiskPointInX x d G) z)
  rw [incomingDiskPointInX_derivative x d G P z]
  exact (openPiece_mfderiv_bijective (incomingInclusion_open x d G) (incomingPieceDiffeomorph x d G P)
    (fun _ => rfl) (incomingDiskToBall z)).1.comp (show Injective physicalPlaneIn from
      (show Function.LeftInverse physicalPlaneOut physicalPlaneIn from physicalPlaneOut_in).injective)
#print axioms incomingDiskToBall_derivative
#print axioms incomingDiskPointInX_derivative_injective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
