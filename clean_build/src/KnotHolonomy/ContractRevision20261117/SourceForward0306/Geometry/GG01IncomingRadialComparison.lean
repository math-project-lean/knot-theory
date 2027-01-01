import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01IncomingNativeSeam
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261109.SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261109.SourceActualCapNativeCoverTransition
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def incomingRootCoordinate (n : ℕ) (v : E2) : ℂ :=
  ((‖v‖ ^ (n:ℝ)⁻¹ : ℝ) : ℂ) * normalComplexCLM (radialUnit v)

theorem incomingRootCoordinate_pow (n : ℕ) (hn : 0<n) (v : E2) :
    (incomingRootCoordinate n v)^n = normalComplexCLM (coverMap n v) := by
  rw [incomingRootCoordinate,mul_pow,actualAngleCover_complex]
  congr 1
  rw [←Complex.ofReal_pow]
  congr 1
  rw [←Real.rpow_natCast, ←Real.rpow_mul (norm_nonneg v)]
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [inv_mul_cancel₀ h,Real.rpow_one]

theorem incomingRootCoordinate_rotation (n : ℕ) (a : ℂ) (ha : ‖a‖=1) (v : E2) :
    incomingRootCoordinate n (nativeNormalRotation a v)=a*incomingRootCoordinate n v := by
  simp only [incomingRootCoordinate,nativeNormalRotation_norm a ha,radialUnit_nativeNormalRotation a ha,
    nativeNormalRotation_complex]
  ring

def IncomingFrameRootSeam (n : ℕ) :=
  {z : (UnitS3 × capAttachmentTimeOpen x d) × ℂ // z.2^n =
      normalComplexCLM (unknotNormalReadout (incomingAttachmentCapPoint x d z.1).val)}

def incomingNativeToFrameRoot (n : ℕ) (hn : 0<n) (z : IncomingNativeFilledSeam x d n) :
    IncomingFrameRootSeam x d n :=
  ⟨(z.val.1,incomingRootCoordinate n z.val.2),
    (incomingRootCoordinate_pow n hn z.val.2).trans (congrArg normalComplexCLM z.property)⟩

theorem incomingNativeToFrameRoot_original (G : Completion.Geometry d.disk) (n : ℕ)
    (hn : 0<n) (z : IncomingNativeFilledSeam x d n) :
    incomingAttachmentOriginalPoint x d G (incomingNativeToFrameRoot x d n hn z).val.1 =
    incomingAttachmentOriginalPoint x d G z.val.1 := rfl
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.incomingRootCoordinate_pow
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.incomingRootCoordinate_rotation
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.incomingNativeToFrameRoot_original
