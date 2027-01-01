import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24CanonicalPhysicalFrame
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26EndFrameLie
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint EndpointIndexContracts
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open GG16 GG21Diagonal GG21DiagonalAdjoint GG21AdjointConjugation GG21PhysicalCoefficient
open GG26CanonicalFibre

theorem actualCartan_bracket (c : Circle) (a b : AdjointModel) :
    cartanAdjoint c (actualModelBracket a b)=actualModelBracket (cartanAdjoint c a) (cartanAdjoint c b) := by
  apply Subtype.ext
  change conjugatedOperator (cartanDiagonalIsometry c) (actualModelBracket a b) =
    AdjointFiber.toEnd SU2Model (actualModelBracket (cartanAdjoint c a) (cartanAdjoint c b))
  rw [actualModelBracket_toEnd]
  apply ContinuousLinearMap.ext
  intro z
  change conjugatedOperator (cartanDiagonalIsometry c) (actualModelBracket a b) z =
    conjugatedOperator (cartanDiagonalIsometry c) a (conjugatedOperator (cartanDiagonalIsometry c) b z) -
    conjugatedOperator (cartanDiagonalIsometry c) b (conjugatedOperator (cartanDiagonalIsometry c) a z)
  simp [conjugatedOperator,actualModelBracket_toEnd]

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)

theorem actualChosenCoverModelFrame_bracket (e : GG22.ActualBoundaryCover x d n)
    (a b : AdjointModel) :
    actualChosenCoverModelFrame x d S hAb e (actualModelBracket a b)=
    actualModelBracket (actualChosenCoverModelFrame x d S hAb e a)
      (actualChosenCoverModelFrame x d S hAb e b) := actualCartan_bracket _ a b

theorem actualCanonicalPhysicalFrame_bracket (e : ActualPulledEndCover x d S)
    (a b : GG26CanonicalFibre.V S hS hAb anchor) :
    actualCanonicalPhysicalFrame x d S hS hAb anchor e (originalFibreBracket a b)=
    originalFibreBracket (actualCanonicalPhysicalFrame x d S hS hAb anchor e a)
      (actualCanonicalPhysicalFrame x d S hS hAb anchor e b) := by
  apply (originalAdjointEndFrame S.bundle true e.val.2.val e.val.2.property).injective
  rw [originalEndFrame_bracket]
  simp only [actualCanonicalPhysicalFrame,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply]
  rw [show actualInitialEndFrame x d S hS hAb anchor (originalFibreBracket a b)=
      actualModelBracket (actualInitialEndFrame x d S hS hAb anchor a)
        (actualInitialEndFrame x d S hS hAb anchor b) from originalEndFrame_bracket S.bundle true _ _ a b]
  rw [show actualBoundaryPathAction x d S hAb (actualInitialBoundaryPath x d S hS hAb anchor)
      (actualModelBracket (actualInitialEndFrame x d S hS hAb anchor a)
        (actualInitialEndFrame x d S hS hAb anchor b)) =
    actualModelBracket
      (actualBoundaryPathAction x d S hAb (actualInitialBoundaryPath x d S hS hAb anchor)
        (actualInitialEndFrame x d S hS hAb anchor a))
      (actualBoundaryPathAction x d S hAb (actualInitialBoundaryPath x d S hS hAb anchor)
        (actualInitialEndFrame x d S hS hAb anchor b)) from actualCartan_bracket _ _ _]
  exact actualChosenCoverModelFrame_bracket x d S hAb _ _ _
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualCanonicalPhysicalFrame_bracket
