import KnotHolonomy.ProofExecution20261113.OriginalFiniteFlatDifferencesAreMeridionalAndTheIncomingLimitIsPureGauge
import KnotHolonomy.ProofExecution20261113.OriginalGenericBoundaryReferenceExistsOnEveryKnot
import KnotHolonomy.ProofExecution20261113.OriginalSourceFlatClassificationUsesTheTwoLiteralNormalForms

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
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalSourceModelsCarryTheirActualDistinctReadbackFrames
open KnotHolonomy.FullContracts20261013.BoundaryModelRetained
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open SourceOriginalCollarGaugeNormalization
set_option maxHeartbeats 22300000
set_option maxRecDepth 14900
open KnotHolonomy.ProofExecution20261113
open OriginalSourceNormalizationsPreserveBothPhysicalHolonomiesAndLongitudes
open OriginalPhysicalSourceFlatClassificationIncludesTheTrueGaugeEquation
open OriginalSmoothFlatHolonomyClassifiesGaugesWithAnyPrescribedBaseValue
set_option maxHeartbeats 24200000

open KnotHolonomy.ProofExecution20261113
open OriginalFiniteFlatDifferencesAreMeridionalAndTheIncomingLimitIsPureGauge
open OriginalGenericBoundaryReferenceExistsOnEveryKnot
open OriginalSourceFlatClassificationUsesTheTwoLiteralNormalForms
open KnotHolonomy.Dots.Interface KnotHolonomy.Unknotting.DiagramEquivalence
open MeasureTheory OriginalFullPerturbedBodyHasItsActualEnergyControl
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261020
open scoped ENNReal NNReal InnerProductSpace
local instance (K : Representative) : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K
set_option maxHeartbeats 26700000
set_option synthInstance.maxHeartbeats 1240000

namespace KnotHolonomy.ProofExecution20261113.OriginalBothEndsAdmitOneChoiceCarryingTheActualLongitudeFormsThroughClassification

theorem the_actual_two_end_choices_preserve_the_native_longitudes_along_with_both_meridional_classifications_at_each_spectral_frequency :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
    let U : Representative := unknotRepresentative
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    let N := fun (k : Representative) (A : FlatConnection k) =>
      ∃ (β : CircleForm) (r : ℝ), BetaSmooth β ∧ 0 < r ∧ r ≤ innerRadius k ∧
        NativeCollarNormalForm k A.val.val x.val β r
    ∃ (I₀ : FlatConnection U) (R F : FlatConnection K),
      R.val.val = (referenceB m hm x.val).form ∧
      F.val.val = (residueB m hm (oldResidue m x)).form ∧
      BoundaryModel.NormalForm U ν ell I₀.val ∧
      BoundaryModel.NormalForm K ν ell R.val ∧ BoundaryModel.NormalForm K ν ell F.val ∧
      N U I₀ ∧ N K R ∧ N K F ∧
      (∀ A : FlatConnection U,
        MemLp (fun p => formRows ν A.val p - formRows ν I₀.val p) 2 (patchedConeMeasure U (ν : ℝ)) →
        ∃ g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge U, act g I₀.val = A.val) ∧
      (∀ A : FlatConnection K,
        MemLp (fun p => formRows ν A.val p - formRows ν R.val p) 2 (patchedConeMeasure K (ν : ℝ)) →
        ∃ (J : FlatConnection K) (g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge K),
          (J = R ∨ J = F) ∧ act g J.val = A.val) := by
  intro m hm x hx ν ell hν hcompat U K N
  obtain ⟨_, _, hgeneric⟩ :=
    (every_representative_has_the_original_generic_flat_diagonal_reference_and_one_character_for_all_frequencies
      U).1
  obtain ⟨I₀, _, _, _, hInormal, hIN⟩ := hgeneric x.val
  have hI := hInormal ν ell hcompat
  let lam := oldResidue m x
  obtain ⟨R, F, hR, hF, _, _, hsR, hsF, hr, hcR, hcF, hnormal, hclass⟩ :=
    every_original_source_meridional_flat_comes_from_the_same_two_actual_normalized_representatives_with_the_exact_gauge_equation
      m hm lam
  obtain ⟨hRn, hFn⟩ := hnormal ν ell hcompat
  let r := min (r0 m hm) (innerRadius K)
  have hp : 0 < r := lt_min hr (innerRadius_pos K)
  have hi : r ≤ innerRadius K := min_le_right _ _
  have hle : r ≤ r0 m hm := min_le_left _ _
  have hRN : N K R :=
    ⟨sourceBeta m hm lam.val (targetReferenceBeta m hm lam.val), r, hsR, hp, hi,
      fun y hy => hcR y (lt_of_lt_of_le hy hle)⟩
  have hFN : N K F :=
    ⟨sourceBeta m hm lam.val (targetFullNativeBeta m hm (targetFullResidueParameter m hm lam)),
      r, hsF, hp, hi, fun y hy => hcF y (lt_of_lt_of_le hy hle)⟩
  refine ⟨I₀, R, F, hR, hF, hI, hRn, hFn, hIN, hRN, hFN, ?_, ?_⟩
  · intro A hL
    let y := collarComplementCover U 0
    let paths : (q : Complement U) → Path.Homotopic.Quotient y q :=
      fun q => (canonicalCollarReferencePaths U y).symm.trans (canonicalCollarReferencePaths U q)
    obtain ⟨_, _, g, hg, _⟩ :=
      (the_true_flat_limit_is_meridional_and_is_the_unique_based_gauge_transform_on_the_incoming_end
        U ν ell x.val hν hcompat A I₀ hI hL y paths).2 rfl
    exact ⟨g, hg.2⟩
  · intro A hL
    have hmer :=
      (the_true_flat_limit_is_meridional_and_is_the_unique_based_gauge_transform_on_the_incoming_end
        K ν ell x.val hν hcompat A R hRn hL (SourceCanonicalHolonomyReadback.sourceBasepoint m)
          (canonicalCollarReferencePaths K)).1
    obtain ⟨J, _, hJ, _, g, hg, _⟩ := hclass hx.1 A hmer
    exact ⟨J, g, hJ, hg.2.1⟩

end KnotHolonomy.ProofExecution20261113.OriginalBothEndsAdmitOneChoiceCarryingTheActualLongitudeFormsThroughClassification
