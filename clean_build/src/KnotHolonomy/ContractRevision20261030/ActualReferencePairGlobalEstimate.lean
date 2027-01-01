import KnotHolonomy.ContractRevision20261030.ActualReferencePairClosure
import KnotHolonomy.ContractRevision20261030.ActualReferenceGlobalZeroTargetL2

set_option maxHeartbeats 8000000

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The original global zero-jet estimate extends continuously to the exact
closed original-core pair space. Its Hilbert pair norm is therefore
bounded by the SAME genuine output L2 norm and the value restriction to
the entire original C4 compact middle. All constants still precede every
admitted Regular profile and every actual reference realization.

The middle restriction is bounded here. Its COMPACTNESS on this pair
space is not asserted: it requires the actual weak local flux/H1/Rellich
supplier. No first Fredholm, closability, or high range-lift conclusion
is hidden in this continuous extension.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualReferencePairGlobalEstimate
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261029.ActualPhysicalJetRestriction
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualBackgroundBracketInterior ActualOriginalLowerClosure
open ActualReferenceGlobalZeroJetL2 ActualReferenceZeroTargetL2 ActualReferenceGlobalZeroTargetL2
open ActualReferencePairClosure

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

/-- Restriction to the whole compact middle, not a moving unit slab.
This definition alone does not make the operator compact. -/
def actualReferencePairMiddleReadout
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) :
    actualReferencePairSpace S D0 →L[ℝ]
      Lp (KnotHolonomy.ContractRevision20261021.CovariantSobolev.JetValue
        (n := 4) (r := KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
        1 0) 2 (S.measure.restrict (actualBracketInterior S 4)) :=
  (actualPhysicalJetRestrict S 1 0 0 (actualBracketInterior S 4)).comp
    (actualReferencePairValue S D0)

theorem actualReferencePairMiddleReadout_high
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) (x : actualGraphSource S) :
    actualReferencePairMiddleReadout S D0 (actualReferenceHighToPair S D0 x) =
      actualPhysicalJetRestrict S 1 S.order 0 (actualBracketInterior S 4) x := rfl

/-- Only an intermediate receiver. The next theorem supplies its core
estimate from the already original physical zero-target result. -/
theorem actualReference_pair_value_estimate_of_core
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) (C : ℝ)
    (hcore : ∀ b : actualReferenceCore S,
      ‖(actualBracketCoreElement S 1 S.order b).val 0‖ ≤
        C*(actualReferenceTargetZeroJetNorm S (D0 (actualBracketCoreElement S 1 S.order b))+
          ‖actualPhysicalJetRestrict S 1 S.order 0 (actualBracketInterior S 4)
            (actualBracketCoreElement S 1 S.order b)‖)) :
    ∀ x : actualReferencePairSpace S D0,
      ‖actualReferencePairValue S D0 x‖ ≤
        C*(‖actualReferencePairOutput S D0 x‖+‖actualReferencePairMiddleReadout S D0 x‖) := by
  intro x
  refine (actualReferencePairCore_dense S D0).induction_on
    (p := fun z => ‖actualReferencePairValue S D0 z‖ ≤
      C*(‖actualReferencePairOutput S D0 z‖+‖actualReferencePairMiddleReadout S D0 z‖)) x ?_ ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · intro b
    let y := actualBracketCoreElement S 1 S.order b
    have hv : ‖actualReferencePairValue S D0 (actualReferenceHighToPair S D0 y)‖ =
        ‖y.val 0‖ :=
      (congrArg norm (actualReferencePairValue_high S D0 y)).trans
        (actualReferenceSourceZeroReadout_norm S y)
    have ho : ‖actualReferencePairOutput S D0 (actualReferenceHighToPair S D0 y)‖ =
        actualReferenceTargetZeroJetNorm S (D0 y) := rfl
    have hm : ‖actualReferencePairMiddleReadout S D0 (actualReferenceHighToPair S D0 y)‖ =
        ‖actualPhysicalJetRestrict S 1 S.order 0 (actualBracketInterior S 4) y‖ :=
      congrArg norm (actualReferencePairMiddleReadout_high S D0 y)
    calc
      _ = ‖y.val 0‖ := hv
      _ ≤ C*(actualReferenceTargetZeroJetNorm S (D0 y)+
          ‖actualPhysicalJetRestrict S 1 S.order 0 (actualBracketInterior S 4) y‖) := hcore b
      _ = _ := congrArg (fun t : ℝ => C*t)
        (congrArg₂ (fun a b : ℝ => a+b) ho.symm hm.symm)

include hS in
/-- A full PAIR-norm estimate, with no global H1 theorem as a premise.
The still-needed local compactness and closability are stated separately
in the file header and are not claimed as outputs of this theorem. -/
theorem exists_actualRegularUniformReferencePairEstimate (z0 : Circle) :
    ∃ epsilon : ℝ, 0 < epsilon ∧
      ∀ delta : Bool → ℝ, (∀ side, 0 < delta side ∧ delta side < epsilon) →
        ∃ C : ℝ, 0 < C ∧
          ∀ (phi : ASDGeometry.Complement S.completion → ℝ)
            (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
              S.bundle S.atlas (fun _ => True) delta phi)
            (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S),
            actualGraphRealizes (withWeight S delta phi) (fun _ => 0) D0 →
              ∀ x : actualReferencePairSpace S D0,
                ‖x‖ ≤ C*(‖actualReferencePairOutput S D0 x‖+
                  ‖actualReferencePairMiddleReadout S D0 x‖) := by
  obtain ⟨epsilon,hepsilon,hglobal⟩ :=
    exists_actualRegularUniformReferenceGlobalZeroTargetL2 S hS z0
  refine ⟨epsilon,hepsilon,?_⟩
  intro delta hdelta
  obtain ⟨C,hC,hprofiles⟩ := hglobal delta hdelta
  refine ⟨C+1,by linarith,?_⟩
  intro phi hphi D0 hD0 x
  have hcore (b : actualReferenceCore S) :
      ‖(actualBracketCoreElement S 1 S.order b).val 0‖ ≤
        C*(actualReferenceTargetZeroJetNorm S (D0 (actualBracketCoreElement S 1 S.order b))+
          ‖actualPhysicalJetRestrict S 1 S.order 0 (actualBracketInterior S 4)
            (actualBracketCoreElement S 1 S.order b)‖) := by
    rw [actualReferenceCore_global_zeroJet_norm S b]
    exact hprofiles phi hphi D0 hD0 b
  have hv := actualReference_pair_value_estimate_of_core S D0 C hcore x
  calc
    ‖x‖ ≤ ‖actualReferencePairValue S D0 x‖+‖actualReferencePairOutput S D0 x‖ :=
      actualReferencePair_norm_le_value_add_output S D0 x
    _ ≤ C*(‖actualReferencePairOutput S D0 x‖+‖actualReferencePairMiddleReadout S D0 x‖)+
        ‖actualReferencePairOutput S D0 x‖ := add_le_add hv le_rfl
    _ ≤ (C+1)*(‖actualReferencePairOutput S D0 x‖+‖actualReferencePairMiddleReadout S D0 x‖) := by
      nlinarith [norm_nonneg (actualReferencePairMiddleReadout S D0 x)]

#print axioms actualReferencePairMiddleReadout_high
#print axioms actualReference_pair_value_estimate_of_core
#print axioms exists_actualRegularUniformReferencePairEstimate
end KnotHolonomy.ContractRevision20261030.ActualReferencePairGlobalEstimate
end
