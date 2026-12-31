import KnotHolonomy.ProofExecution20261021.SourceActualGeometryBindings
import KnotHolonomy.ProofExecution20261021.SourceCanonicalHolonomyReadback
import KnotHolonomy.FullContracts20261013.FloerConstruction

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport FlatCorrespondence GaugeGeometry ManifoldConnections
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open scoped _root_.Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 8192
open KnotHolonomy.Family
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.Family.KnotExteriorPeripheralLoops
open KnotHolonomy.Family.DoubleTwistPresentationComparison
open KnotHolonomy.ProofExecution20261021
open KnotHolonomy.ProofExecution20261021.SourceCanonicalHolonomyReadback
open KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison
open KnotHolonomy.ProofExecution20261021.SourceActualGeometryBindings
open KnotHolonomy.FullContracts20261013
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 16600000

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalSourceModelsCarryTheirActualDistinctReadbackFrames

theorem the_same_fixed_physical_source_reference_and_full_forms_are_flat_and_have_their_own_based_holonomy_conjugators :
  ∀ (m : ℕ) (hm : 2 ≤ m) (lam : birthTargetResidueInterval m),
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    let b := sourceBasepoint m
    ∃ R F : FlatConnection K,
      R.val.val = (actualReference m hm lam).form ∧
      F.val.val = (actualFull m hm lam).form ∧
      (∃ q : SU2, ∀ g : FundamentalGroup (Complement K) b,
        holonomy R b g = q * sourceReferenceModel m hm lam g * q⁻¹) ∧
      (∃ q : SU2, ∀ g : FundamentalGroup (Complement K) b,
        holonomy F b g = q * fullSourceRepresentation m hm lam g * q⁻¹) := by
  intro m hm lam K b
  let A := actualReference m hm lam
  let B := actualFull m hm lam
  let R : FlatConnection K :=
    ⟨⟨A.form, A.mem_su2, A.smooth⟩, actualReference_flat m hm lam⟩
  let F : FlatConnection K :=
    ⟨⟨B.form, B.mem_su2, B.smooth⟩, actualFull_flat m hm lam⟩
  refine ⟨R, F, rfl, rfl, ?_, ?_⟩
  · let qR := canonicalReadbackFrame m hm (HonestLift.retainedReference m hm lam)
      (retainedReference_flat m hm lam)
    refine ⟨qR, ?_⟩
    intro g
    have h := congrArg (fun ρ : FundamentalGroup (Complement K) b →* SU2 => ρ g)
      (nativeReference_original m hm lam)
    exact h
  · let qF := canonicalReadbackFrame m hm (HonestLift.retainedFull m hm lam)
      (retainedFull_flat m hm lam) * residueComparisonFrame m hm lam
    refine ⟨qF, ?_⟩
    intro g
    have h := congrArg (fun ρ : FundamentalGroup (Complement K) b →* SU2 => ρ g)
      (full_canonical_original_model m hm lam)
    exact h

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalSourceModelsCarryTheirActualDistinctReadbackFrames
