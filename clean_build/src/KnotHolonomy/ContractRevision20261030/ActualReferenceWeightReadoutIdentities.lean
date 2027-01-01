import KnotHolonomy.ContractRevision20261030.ActualReferencePairClosure
import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
SOURCE_ONLY: not elaborated or kernel checked.

Small exact zero-readout equalities for changing only the original Raw's
delta/weight fields. The genuine target zero-jet closure is transported
by an explicit linear isometry. No comparison of a complete pair-space
operator with a definitionally equal operator is used here.

These are proof-engineering identities, with no new analytic hypothesis,
norm, carrier, physical measure, Regular range, or final Input field.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261030.ActualReferenceWeightReadoutIdentities
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261029.ActualPhysicalJetRestriction
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualBackgroundBracketInterior
open ActualOriginalLowerClosure ActualReferencePairClosure

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/-- The literal genuine target's two L2 zero jets, independently of any
subsequent closure or pair-space construction. -/
theorem actualTargetZeroJetReadout_apply_literal (y : actualGraphTarget S) :
    actualTargetZeroJetReadout S y = WithLp.toLp 2 (y.val.ofLp.1 0,y.val.ofLp.2 0) := rfl

theorem actualTargetZeroJetReadout_withWeight_apply
    (delta : Bool → ℝ) (phi : ASDGeometry.Complement S.completion → ℝ)
    (y : actualGraphTarget S) :
    actualTargetZeroJetReadout (withWeight S delta phi) y = actualTargetZeroJetReadout S y :=
  (actualTargetZeroJetReadout_apply_literal (withWeight S delta phi) y).trans
    (actualTargetZeroJetReadout_apply_literal S y).symm

theorem actualTargetZeroJetReadout_withWeight
    (delta : Bool → ℝ) (phi : ASDGeometry.Complement S.completion → ℝ) :
    actualTargetZeroJetReadout (withWeight S delta phi) = actualTargetZeroJetReadout S := by
  apply ContinuousLinearMap.ext
  exact actualTargetZeroJetReadout_withWeight_apply S delta phi

/-- Only the singleton original source jet is compared. The higher
source and original order are left intact. -/
theorem actualReferenceSourceZeroReadout_withWeight
    (delta : Bool → ℝ) (phi : ASDGeometry.Complement S.completion → ℝ) :
    actualReferenceSourceZeroReadout (withWeight S delta phi) =
      actualReferenceSourceZeroReadout S := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  apply PiLp.ext
  intro j
  have hj : j = 0 := by omega
  subst j
  exact (actualReferenceSourceZeroReadout_value (withWeight S delta phi) x).trans
    (actualReferenceSourceZeroReadout_value S x).symm

/-- The small readout equality is used propositionally when taking its
closed range; no full definition of either closed target is normalized. -/
theorem actualAuxiliaryTarget_withWeight_submodule
    (delta : Bool → ℝ) (phi : ASDGeometry.Complement S.completion → ℝ) :
    actualAuxiliaryTarget (withWeight S delta phi) = actualAuxiliaryTarget S :=
  congrArg (fun L : actualGraphTarget S →L[ℝ] actualTargetZeroJetAmbient S =>
    L.range.topologicalClosure) (actualTargetZeroJetReadout_withWeight S delta phi)

/-- The explicit isometry retains exactly the same ambient two zero
jets; its purpose is to avoid a large definitional conversion later. -/
def actualAuxiliaryTargetWeightEquiv
    (delta : Bool → ℝ) (phi : ASDGeometry.Complement S.completion → ℝ) :
    actualAuxiliaryTarget (withWeight S delta phi) ≃ₗᵢ[ℝ] actualAuxiliaryTarget S :=
  LinearIsometryEquiv.ofEq _ _ (actualAuxiliaryTarget_withWeight_submodule S delta phi)

theorem actualAuxiliaryTargetWeightEquiv_value
    (delta : Bool → ℝ) (phi : ASDGeometry.Complement S.completion → ℝ)
    (y : actualAuxiliaryTarget (withWeight S delta phi)) :
    (actualAuxiliaryTargetWeightEquiv S delta phi y).val = y.val :=
  LinearIsometryEquiv.coe_ofEq_apply (actualAuxiliaryTarget_withWeight_submodule S delta phi) y

theorem actualHighToBaseTarget_withWeight_intertwines
    (delta : Bool → ℝ) (phi : ASDGeometry.Complement S.completion → ℝ)
    (y : actualGraphTarget S) :
    actualAuxiliaryTargetWeightEquiv S delta phi
      (actualHighToBaseTarget (withWeight S delta phi) y) = actualHighToBaseTarget S y := by
  apply Subtype.ext
  rw [actualAuxiliaryTargetWeightEquiv_value]
  change actualTargetZeroJetReadout (withWeight S delta phi) y = actualTargetZeroJetReadout S y
  exact actualTargetZeroJetReadout_withWeight_apply S delta phi y

theorem actualBracketInterior_withWeight
    (delta : Bool → ℝ) (phi : ASDGeometry.Complement S.completion → ℝ) (N : ℕ) :
    actualBracketInterior (withWeight S delta phi) N = actualBracketInterior S N := rfl

/-- The restricted original L2 class is compared using its own AE
representative theorem, not by normalizing the entire bounded map. -/
theorem actualPhysicalJetRestrict_withWeight_apply
    (delta : Bool → ℝ) (phi : ASDGeometry.Complement S.completion → ℝ)
    (p k : ℕ) (j : Fin (k+1)) (V : Set (ASDGeometry.Complement S.completion))
    (x : OriginalTensorSobolevModule S p k) :
    actualPhysicalJetRestrict (withWeight S delta phi) p k j V x =
      actualPhysicalJetRestrict S p k j V x := by
  apply Lp.ext
  exact (actualPhysicalJetRestrict_ae (withWeight S delta phi) p k j V x).trans
    (actualPhysicalJetRestrict_ae S p k j V x).symm

#print axioms actualTargetZeroJetReadout_withWeight
#print axioms actualReferenceSourceZeroReadout_withWeight
#print axioms actualAuxiliaryTarget_withWeight_submodule
#print axioms actualAuxiliaryTargetWeightEquiv_value
#print axioms actualHighToBaseTarget_withWeight_intertwines
#print axioms actualBracketInterior_withWeight
#print axioms actualPhysicalJetRestrict_withWeight_apply
end KnotHolonomy.ContractRevision20261030.ActualReferenceWeightReadoutIdentities
end
