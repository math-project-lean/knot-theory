import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24CanonicalPhysicalFrame
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26EndFrameLie
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24CanonicalFrameLie
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint EndpointIndexContracts
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open GG16 GG21Diagonal GG21DiagonalAdjoint GG21AdjointConjugation GG21PhysicalCoefficient
open GG26CanonicalFibre

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)

theorem actualCanonicalPhysicalFrame_inverse_left (e : ActualPulledEndCover x d S)
    (v : GG26CanonicalFibre.V S hS hAb anchor) :
    (actualCanonicalPhysicalFrame x d S hS hAb anchor e).symm
      (actualCanonicalPhysicalFrame x d S hS hAb anchor e v)=v :=
  (actualCanonicalPhysicalFrame x d S hS hAb anchor e).symm_apply_apply v

theorem actualCanonicalPhysicalFrame_inverse_right (e : ActualPulledEndCover x d S)
    (v : Fiber S.bundle e.val.2.val) :
    actualCanonicalPhysicalFrame x d S hS hAb anchor e
      ((actualCanonicalPhysicalFrame x d S hS hAb anchor e).symm v)=v :=
  (actualCanonicalPhysicalFrame x d S hS hAb anchor e).apply_symm_apply v

theorem actualCanonicalPhysicalFrame_inverse_bracket (e : ActualPulledEndCover x d S)
    (a b : Fiber S.bundle e.val.2.val) :
    (actualCanonicalPhysicalFrame x d S hS hAb anchor e).symm (originalFibreBracket a b)=
      originalFibreBracket ((actualCanonicalPhysicalFrame x d S hS hAb anchor e).symm a)
        ((actualCanonicalPhysicalFrame x d S hS hAb anchor e).symm b) := by
  apply (actualCanonicalPhysicalFrame x d S hS hAb anchor e).injective
  rw [LinearIsometryEquiv.apply_symm_apply,actualCanonicalPhysicalFrame_bracket,
    LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]

theorem actualCanonicalPhysicalFrame_volume (e : ActualPulledEndCover x d S)
    (a b c : GG26CanonicalFibre.V S hS hAb anchor) :
    (1/2:ℝ)*inner ℝ
      (originalFibreBracket (actualCanonicalPhysicalFrame x d S hS hAb anchor e a)
        (actualCanonicalPhysicalFrame x d S hS hAb anchor e b))
      (actualCanonicalPhysicalFrame x d S hS hAb anchor e c)=fibreVolume S hS hAb anchor a b c := by
  rw [←actualCanonicalPhysicalFrame_bracket,actualCanonicalPhysicalFrame_metric]
  rfl
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualCanonicalPhysicalFrame_volume
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualCanonicalPhysicalFrame_inverse_bracket
