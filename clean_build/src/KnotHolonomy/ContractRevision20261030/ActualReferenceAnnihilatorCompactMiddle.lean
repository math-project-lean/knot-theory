import KnotHolonomy.ContractRevision20261030.ActualReferenceNormalTargetLocalCompact
import KnotHolonomy.ContractRevision20261030.ActualReferenceOrdinaryTargetLocalCompact
import KnotHolonomy.ContractRevision20261030.ActualH0CompactPhysicalRestriction

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The one compact-middle direction needed for the actual cokernel. The
ordinary and full normal annihilator callers provide local compactness
of the same genuine scalar/SD H0 readouts. Existing finite gluing then
returns the original physical restricted L2 operators. This introduces
no auxiliary target norm and no maximal-adjoint domain identity.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261030.ActualReferenceAnnihilatorCompactMiddle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure ActualAuxiliaryTargetH0Linear
open ActualReferenceCorePhysicalPairing ActualReferenceNormalTargetLocalCompact
open ActualReferenceOrdinaryTargetLocalCompact ActualH0CompactPhysicalRestriction

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

include hS hphi in
theorem actualReferenceAnnihilator_ambientCompact_readouts
    (q0 : ASDGeometry.Complement S.completion)
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0)
    (V : X →L[ℝ] actualAuxiliaryTarget S)
    (hV : ∀ x, actualReferenceCoreOutputAnnihilator S D0 (V x))
    (C : Set (Completion.Ambient disk)) (hC : IsCompact C) :
    IsCompactOperator (actualH0PhysicalReadout S 0
      ((actualLowerTargetScalarH0Map S).comp V) (Subtype.val ⁻¹' C)) ∧
    IsCompactOperator (actualH0PhysicalReadout S 2
      ((actualLowerTargetTwoH0Map S).comp V) (Subtype.val ⁻¹' C)) := by
  obtain ⟨hOrd0,hOrd2⟩ :=
    actualReferenceAnnihilatorOrdinary_local_compact_maps S hS hphi D0 hD0 V hV
  obtain ⟨hNor0,hNor2⟩ :=
    actualReferenceAnnihilatorNormal_local_compact_maps S hS hphi q0 D0 hD0 V hV
  exact ⟨actualH0_ambientCompact_isCompact S hS 0 ((actualLowerTargetScalarH0Map S).comp V)
    hOrd0 hNor0 C hC,
    actualH0_ambientCompact_isCompact S hS 2 ((actualLowerTargetTwoH0Map S).comp V)
      hOrd2 hNor2 C hC⟩

#print axioms actualReferenceAnnihilator_ambientCompact_readouts
end KnotHolonomy.ContractRevision20261030.ActualReferenceAnnihilatorCompactMiddle
end
