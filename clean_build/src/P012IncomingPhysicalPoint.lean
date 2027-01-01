import P012IncomingFrame
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG05

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Function Manifold
open scoped ContDiff Manifold Matrix.Norms.Elementwise
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint EndpointIndexContracts ASDCharacteristicNumbers
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply NativeCoverCoefficientCurvature
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCollarIdentification
open SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualIncomingAttachment001 SourceActualIncomingNativeCapGauge001
open SourceActualIncomingAttachmentSmooth001 SourceActualTwoCapAdjointParallelGauge
open SourceActualIncomingRadialProjection001 SourceActualIncomingBoundaryNative001 SourceActualIncomingBallNative001 SourceActualTwoCapComplement
open SourceActualIncomingNativeBoundaryLift001 SourceActualIncomingCapAdjoint001 SourceActualIncomingBoundaryGauge001
open SourceActualIncomingPhysicalSeam001 SourceActualTwoCapEndFrame
open SourceActualTwoCapEndFrameDeck SourceActualTwoCapEndFrameSmooth SourceActualTwoCapFrameConnection
open SourceActualIncomingNativeDeckIsotropy001 SourceActualIncomingNativeDeck001
open ASDNormalConventions
open KnotHolonomy.Analysis.SU2AngularConnection

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG02 Geometry.GG01 Geometry.GG13 Geometry.GG25Canonical
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) (theta : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction) (hAb : AbelianBoundary S)

theorem p012IncomingRegularLift_radius (n : ℕ) (z : IncomingNativeFilledSeam x d n)
    (hz : z.val.2 ≠ 0) :
    ‖(incoming773RegularLift x d n z hz).val.val‖ =
      1 - z.val.1.2.val / (2 * capAttachmentWidth x d) := by
  let q := incoming773RegularLift x d n z hz
  let b := capAttachmentWidth x d
  let r : ℝ := 1 - z.val.1.2.val / (2 * b)
  have hr : 0 < r :=
    lt_trans (by norm_num) (incomingRadiusClock b (capAttachmentWidth_pos x d) z.val.1.2).property.1
  have hcover : incomingNativeCover n q.val.val = (incomingAttachmentCapPoint x d z.val.1).val := by
    rw [← actualIncomingNativeCapProjection_value n q]
    exact congrArg Subtype.val (incoming773RegularLift_projection x d n z hz)
  change ‖q.val.val‖ = r
  rw [← incomingNativeCover_norm n q.val.val,hcover]
  change ‖(incomingCapPoint b (capAttachmentWidth_pos x d) z.val.1).val‖ = r
  rw [incomingCapPoint_value,norm_smul,Real.norm_of_nonneg hr.le,
    mem_sphere_zero_iff_norm.mp z.val.1.1.property,mul_one]


theorem p012IncomingRegularLift_sameQ (n : ℕ) (z : IncomingNativeFilledSeam x d n)
    (hz : z.val.2 ≠ 0) :
    incomingAttachmentComplementPoint x d (incomingRadialProjection (incoming773RegularLift x d n z hz), z.val.1.2) =
      incoming773RegularLift x d n z hz := by
  let q := incoming773RegularLift x d n z hz
  let b := capAttachmentWidth x d
  let r : ℝ := 1 - z.val.1.2.val / (2 * b)
  have hqnorm : ‖q.val.val‖ = r := p012IncomingRegularLift_radius x d n z hz
  apply Subtype.ext
  apply Subtype.ext
  change (incomingComplementCollarPoint b (capAttachmentWidth_pos x d)
    (incomingRadialProjection q,z.val.1.2)).val.val = q.val.val
  rw [incomingComplementCollarPoint_value]
  change r • ((incomingRadialProjection q).val : KnotHolonomy.Dots.SharedGeometry.E4) = q.val.val
  rw [incomingRadialProjection_value,smul_smul,← hqnorm,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr (incomingComplement_value_ne_zero q)),one_smul]



/-- Native-cover regular parameter with its literal original physical clock. -/
def p012IncomingRegularParameter (n : ℕ) (z : IncomingNativeFilledSeam x d n)
    (hz : z.val.2 ≠ 0) : Geometry.P012IncomingFrame.IncomingPuncturedCollarParameters x d :=
  (incomingRadialProjection (incoming773RegularLift x d n z hz),z.val.1.2)

theorem p012IncomingRegularParameter_cap (z : IncomingNativeFilledSeam x d n)
    (hz : z.val.2 ≠ 0) :
    incomingAttachmentComplementPoint x d (p012IncomingRegularParameter x d n z hz) =
      incoming773RegularLift x d n z hz := p012IncomingRegularLift_sameQ x d n z hz

/-- A target fibre determined solely by the original full seam point. -/
def p012IncomingPhysicalPoint (z : IncomingNativeFilledSeam x d n) (hz : z.val.2 ≠ 0) :
    ASDGeometry.Complement S.completion :=
  Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting x d n S.completion
    (p012IncomingRegularParameter x d n z hz)

def p012IncomingPhysicalFrame (z : IncomingNativeFilledSeam x d n) (hz : z.val.2 ≠ 0) :
    AdjointModel ≃ₗᵢ[ℝ] Fiber S.bundle (p012IncomingPhysicalPoint x d S z hz) :=
  Geometry.P012IncomingFrame.frame x d S hS theta hR hAb (p012IncomingRegularParameter x d n z hz)

theorem p012IncomingPhysicalPoint_post (z : IncomingNativeFilledSeam x d n) (hz : z.val.2 ≠ 0) :
    (p012IncomingPhysicalPoint x d S z hz).val =
      originalCollarAmbient x d S.completion false z.val.1 := by
  change (actualIncomingOverlap x d S.completion
    (actualIncomingNativeCapProjection n (incomingAttachmentComplementPoint x d
      (p012IncomingRegularParameter x d n z hz))).val).val = _
  rw [p012IncomingRegularParameter_cap, incoming773RegularLift_projection, actualIncomingOverlap_on]
  rfl


end KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812
