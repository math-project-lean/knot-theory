import KnotHolonomy.ProofExecution20261113.OriginalEntireBirthIntervalHasExactlyTheTwoPresentedMeridionalModels
import KnotHolonomy.ProofExecution20261113.OriginalFullSU2MeridianClassIsDeterminedByItsComplexTrace
import KnotHolonomy.ProofExecution20261021.SourceCanonicalHolonomyReadback
import KnotHolonomy.FullContracts20261013.FloerConstruction
import KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
import KnotHolonomy.ProofExecution20261020.Task0505MeridionalRadialLongitude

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
open KnotHolonomy.FullContracts20261013
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 16600000
open KnotHolonomy.ProofExecution20261113
open OriginalEntireBirthIntervalHasExactlyTheTwoPresentedMeridionalModels
open OriginalFullSU2MeridianClassIsDeterminedByItsComplexTrace
open KnotHolonomy.Handoff20261011.BirthMeridionalFullInterval

namespace KnotHolonomy.ProofExecution20261113.OriginalSourceGroupHasOnlyTheTwoPhysicalMeridionalModels

private theorem deckMeridianTrace (w : ℝ) :
    (deckHolonomy w 0 (Multiplicative.ofAdd (1, 0)) : SU2Characters.CMatrix).trace =
      (2 * Real.cos (w * (2 * Real.pi)) : ℝ) := by
  refine Eq.trans ?_ (SU2Characters.meridianMatrix_trace (w * (2 * Real.pi)))
  rw [Matrix.trace_fin_two, deckHolonomy_upper_entry, deckHolonomy_lower_entry,
    SU2Characters.meridianMatrix_exponential, Matrix.trace_fin_two]
  simp [mul_comm, mul_left_comm]

private theorem actualMeridianImage (m : ℕ) :
    positiveComplementPi1EquivCPresentation m
      (collarBasedPositiveMeridian (OrientedDoubleTwistEmbedding.actualRepresentative m)
        (sourceBasepoint m)
        (canonicalCollarReferencePaths (OrientedDoubleTwistEmbedding.actualRepresentative m))) =
      CPresentation.meridian m := by
  let K := OrientedDoubleTwistEmbedding.actualRepresentative m
  have h : collarBasedPositiveMeridian K (sourceBasepoint m)
      (canonicalCollarReferencePaths K) = complementMeridian K :=
    (collarBasedPositiveMeridian_eq_basedRadialMeridian K (sourceBasepoint m)
      (canonicalCollarReferencePaths K)).trans (canonicalCollarMeridian_eq_complementMeridian K)
  exact (congrArg (positiveComplementPi1EquivCPresentation m) h).trans
    (positiveComplementPi1EquivCPresentation_meridian m)

theorem any_meridional_holonomy_of_the_original_source_group_belongs_to_one_of_the_two_true_models :
  ∀ (m : ℕ) (hm : 2 ≤ m) (lam : birthTargetResidueInterval m),
    birthTargetLowerResidue m < lam.val →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    let b := sourceBasepoint m
    let μ := collarBasedPositiveMeridian K b (canonicalCollarReferencePaths K)
    let H := deckHolonomy lam.val 0 (Multiplicative.ofAdd (1, 0))
    ∀ ρ : FundamentalGroup (Complement K) b →* SU2,
      (∃ u : SU2, ρ μ = u * H * u⁻¹) →
      (∃ u : SU2, ∀ g, ρ g = u * sourceReferenceModel m hm lam g * u⁻¹) ∨
      (∃ u : SU2, ∀ g, ρ g = u * fullSourceRepresentation m hm lam g * u⁻¹) := by
  intro m hm lam hlo K b μ H ρ hρ
  let e := positiveComplementPi1EquivCPresentation m
  let σ := ρ.comp e.symm.toMonoidHom
  have hμ : e μ = CPresentation.meridian m := actualMeridianImage m
  have hread : ∀ g, σ (e g) = ρ g := by
    intro g
    change ρ (e.symm (e g)) = ρ g
    rw [e.symm_apply_apply]
  have htrace : (σ (CPresentation.meridian m) : SU2Characters.CMatrix).trace =
      (2 * Real.cos (lam.val * (2 * Real.pi)) : ℝ) := by
    rw [← hμ, hread]
    exact ((two_actual_su2_matrices_have_the_same_trace_exactly_when_conjugate
      (ρ μ) H).mpr hρ).trans (deckMeridianTrace lam.val)
  rcases every_actual_presented_character_above_birth_is_the_reference_or_full_model_with_its_true_generator_test
      m hm lam hlo σ htrace with ⟨_, u, hu⟩ | ⟨_, u, hu⟩
  · exact Or.inl ⟨u, fun g => (hread g).symm.trans (hu (e g))⟩
  · exact Or.inr ⟨u, fun g => (hread g).symm.trans (hu (e g))⟩

end KnotHolonomy.ProofExecution20261113.OriginalSourceGroupHasOnlyTheTwoPhysicalMeridionalModels
