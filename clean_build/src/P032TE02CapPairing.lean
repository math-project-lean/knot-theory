import P032TE02OriginalRanks
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD09RationalUCTEvaluation

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE02
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GP01 Geometry.GP02 Geometry.GP03 PD06
open DG01 DG01.RationalCap TE01
attribute [local instance] quotientTopology
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "Sigma" => OriginalSigma x d S.completion
local notation "H1" => TopCat.singularCohomology coeff ℚ coeff (TopCat.of Sigma) 1

/-- The actual cap/Kronecker pairing: the first factor caps the retained
positive surface class, and the second is the original cochain evaluation. -/
def actualSurfaceCapPairing : H1 →ₗ[ℚ] H1 →ₗ[ℚ] ℚ :=
  (PD09.rationalUCT (awQChains (TopCat.of Sigma)) 1).toLinearMap.flip.comp
    (actualSurfaceD1 x d n S).toLinearMap

theorem actualSurfaceCapPairing_apply (a b : H1) :
    actualSurfaceCapPairing x d n S a b =
      PD09.rationalUCT (awQChains (TopCat.of Sigma)) 1 b (actualSurfaceD1 x d n S a) := rfl

/-- Nondegeneracy uses the proved actual cap bijection and the rational
UCT on the unchanged singular complex; it assumes neither conclusion. -/
theorem actualSurfaceCapPairing_nondegenerate :
    (∀ a : H1, (∀ b : H1, actualSurfaceCapPairing x d n S a b = 0) → a = 0) ∧
    (∀ b : H1, (∀ a : H1, actualSurfaceCapPairing x d n S a b = 0) → b = 0) := by
  let D := actualSurfaceD1 x d n S
  let U := PD09.rationalUCT (awQChains (TopCat.of Sigma)) 1
  constructor
  · intro a ha
    apply D.injective
    rw [map_zero]
    apply (Module.forall_dual_apply_eq_zero_iff ℚ (D a)).mp
    intro f
    obtain ⟨b,rfl⟩ := U.surjective f
    exact ha b
  · intro b hb
    apply U.injective
    ext y
    obtain ⟨a,rfl⟩ := D.surjective y
    simpa only [U,D,map_zero,LinearMap.zero_apply,actualSurfaceCapPairing_apply] using hb a

/-- The pairing uses literal cochain evaluation on every representative
of the actual capped degree-one class. -/
theorem actualSurfaceCapPairing_representative
    (a : H1)
    (b : ((awQChains (TopCat.of Sigma)).linearYonedaObj ℚ coeff).cycles 1)
    (z : (awQChains (TopCat.of Sigma)).cycles 1)
    (hz : ((awQChains (TopCat.of Sigma)).homologyπ 1).hom z = actualSurfaceD1 x d n S a) :
    actualSurfaceCapPairing x d n S a
        ((((awQChains (TopCat.of Sigma)).linearYonedaObj ℚ coeff).homologyπ 1).hom b) =
      (((((awQChains (TopCat.of Sigma)).linearYonedaObj ℚ coeff).iCycles 1).hom b).hom
        (((awQChains (TopCat.of Sigma)).iCycles 1).hom z)).down := by
  rw [actualSurfaceCapPairing_apply,←hz]
  exact PD09.rationalUCT_evaluation _ 1 b z

#print axioms actualSurfaceCapPairing_nondegenerate
#print axioms actualSurfaceCapPairing_representative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE02
