import KnotHolonomy.ProofExecution20261113.OriginalPhysicalSourceModelsCarryTheirActualDistinctReadbackFrames
import KnotHolonomy.ProofExecution20261113.OriginalSourceGroupHasOnlyTheTwoPhysicalMeridionalModels
import KnotHolonomy.ProofExecution20261113.OriginalUnbasedMeridionalQuotientAndTheActualFlatGaugeEquation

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
open KnotHolonomy.ProofExecution20261113
open OriginalEntireBirthIntervalHasExactlyTheTwoPresentedMeridionalModels
open OriginalFullSU2MeridianClassIsDeterminedByItsComplexTrace
open KnotHolonomy.Handoff20261011.BirthMeridionalFullInterval
open OriginalPhysicalSourceModelsCarryTheirActualDistinctReadbackFrames
open OriginalSourceGroupHasOnlyTheTwoPhysicalMeridionalModels
open OriginalUnbasedMeridionalQuotientAndTheActualFlatGaugeEquation
set_option maxHeartbeats 21600000

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalSourceFlatClassificationIncludesTheTrueGaugeEquation

theorem every_original_source_meridional_flat_is_a_smooth_gauge_of_the_actual_reference_or_full_form_with_its_exact_differential :
  ∀ (m : ℕ) (hm : 2 ≤ m) (lam : birthTargetResidueInterval m),
    birthTargetLowerResidue m < lam.val →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    let b := sourceBasepoint m
    let μ := collarBasedPositiveMeridian K b (canonicalCollarReferencePaths K)
    let H := deckHolonomy lam.val 0 (Multiplicative.ofAdd (1, 0))
    ∀ A : FlatConnection K,
      (∃ u : SU2, holonomy A b μ = u * H * u⁻¹) →
      ∃ (J : FlatConnection K) (u : SU2),
        (J.val.val = (actualReference m hm lam).form ∨ J.val.val = (actualFull m hm lam).form) ∧
        (∀ g, holonomy A b g = u * holonomy J b g * u⁻¹) ∧
        ∃! g : Gauge K, g.val b = u ∧ act g J.val = A.val ∧
          ∀ (p : Complement K) (v : TangentSpace (𝓡 3) p),
            mvfderiv (𝓡 3) (fun q => (g.val q : Matrix2)) p v =
              (g.val p : Matrix2) * J.val.val p v - A.val.val p v * (g.val p : Matrix2) := by
  intro m hm lam hlo K b μ H A hA
  obtain ⟨R, F, hR, hF, ⟨qR, hr⟩, ⟨qF, hf⟩⟩ :=
    the_same_fixed_physical_source_reference_and_full_forms_are_flat_and_have_their_own_based_holonomy_conjugators
      m hm lam
  have cancelFrame (a q x : SU2) :
      a * x * a⁻¹ = (a * q⁻¹) * (q * x * q⁻¹) * (a * q⁻¹)⁻¹ := by
    simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  rcases any_meridional_holonomy_of_the_original_source_group_belongs_to_one_of_the_two_true_models
      m hm lam hlo (holonomy A b) hA with ⟨a, ha⟩ | ⟨a, ha⟩
  · let u := a * qR⁻¹
    have hu : ∀ g, holonomy A b g = u * holonomy R b g * u⁻¹ := by
      intro g
      rw [ha g, hr g]
      exact cancelFrame a qR _
    exact ⟨R, u, Or.inl hR, hu,
      (actual_holonomy_classifies_the_unbased_quotient_and_fixes_the_full_gauge_differential.2.2
        K R A b).2 u hu⟩
  · let u := a * qF⁻¹
    have hu : ∀ g, holonomy A b g = u * holonomy F b g * u⁻¹ := by
      intro g
      rw [ha g, hf g]
      exact cancelFrame a qF _
    exact ⟨F, u, Or.inr hF, hu,
      (actual_holonomy_classifies_the_unbased_quotient_and_fixes_the_full_gauge_differential.2.2
        K F A b).2 u hu⟩

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalSourceFlatClassificationIncludesTheTrueGaugeEquation
