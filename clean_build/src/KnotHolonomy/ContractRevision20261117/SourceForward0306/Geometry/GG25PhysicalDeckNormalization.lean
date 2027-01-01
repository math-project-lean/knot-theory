import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25PhysicalDeckLift
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26CanonicalPhysical
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01PhysicalPositiveDeck
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint EndpointIndexContracts
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.Family KnotComplement
open GG20 GG22 GG24 GG21WithinGlobalReturn GG21ConjugationFunctor GG26CanonicalFibre
open GG21DiagonalAdjoint GG21AdjointConjugation GG01
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
  (anchor : Circle) (D20 : GG20Data x d S anchor)

include hPositive D20 in
theorem actualDeckCoefficient_initialEnd (v : V S hS hAb anchor) :
    actualPositiveDeckModelCoefficient x d S hAb (actualInitialEndFrame x d S hS hAb anchor v)=
      actualInitialEndFrame x d S hS hAb anchor ((rho S hS hAb anchor 1).symm v) := by
  rw [actualDeckCoefficient_physicalPositiveLoop x d S hS hAb hPositive anchor D20,
    ←originalPositiveOperator_inverse S hS hAb anchor]
  change _ = (actualInitialEndFrame x d S hS hAb anchor)
    ((actualInitialEndFrame x d S hS hAb anchor).symm _)
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

include hPositive D20 in
theorem actualCanonicalPhysicalFrame_positiveDeck (e : ActualPulledEndCover x d S)
    (v : V S hS hAb anchor) :
    actualCanonicalPhysicalFrame x d S hS hAb anchor
      (actualOutgoingPositiveDeck x d S.completion n e) (rho S hS hAb anchor 1 v)=
    actualCanonicalPhysicalFrame x d S hS hAb anchor e v := by
  let E := actualInitialEndFrame x d S hS hAb anchor
  let B := actualBoundaryPathAction x d S hAb (actualInitialBoundaryPath x d S hS hAb anchor)
  let F := actualChosenCoverModelFrame x d S hAb e.val.1
  let C := actualPositiveDeckModelCoefficient x d S hAb
  let R := rho S hS hAb anchor 1
  have hr : C (E (R v))=E v := by
    have h := actualDeckCoefficient_initialEnd x d S hS hAb hPositive anchor D20 (R v)
    simpa only [R,LinearIsometryEquiv.symm_apply_apply] using h
  have hCF (z : AdjointModel) : C (F z)=F (C z) := actualCartan_commute _ _ _
  have hCB (z : AdjointModel) : C (B z)=B (C z) := actualCartan_commute _ _ _
  change _=_
  unfold actualCanonicalPhysicalFrame
  simp only [LinearIsometryEquiv.trans_apply]
  change (GG21PhysicalCoefficient.originalAdjointEndFrame S.bundle true e.val.2.val e.val.2.property).symm
    (actualChosenCoverModelFrame x d S hAb (actualBoundaryPositiveDeck x d n e.val.1)
      (B (E (R v))))=_
  rw [actualChosenCoverModelFrame_positiveDeck x d S hS hAb hPositive anchor D20]
  congr 1
  change C (F (B (E (R v))))=F (B (E v))
  rw [hCF,hCB,hr]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.actualDeckCoefficient_initialEnd
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.actualCanonicalPhysicalFrame_positiveDeck
