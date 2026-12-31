import KnotHolonomy.ProofExecution20261113.OriginalSourceNormalizationsPreserveBothPhysicalHolonomiesAndLongitudes
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalSourceFlatClassificationIncludesTheTrueGaugeEquation
import KnotHolonomy.ProofExecution20261113.OriginalSmoothFlatHolonomyClassifiesGaugesWithAnyPrescribedBaseValue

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

namespace KnotHolonomy.ProofExecution20261113.OriginalSourceFlatClassificationUsesTheTwoLiteralNormalForms

theorem every_original_source_meridional_flat_comes_from_the_same_two_actual_normalized_representatives_with_the_exact_gauge_equation :
  ∀ (m : ℕ) (hm : 2 ≤ m) (lam : birthTargetResidueInterval m),
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    let b := SourceCanonicalHolonomyReadback.sourceBasepoint m
    let βR := sourceBeta m hm lam.val (targetReferenceBeta m hm lam.val)
    let βF := sourceBeta m hm lam.val (targetFullNativeBeta m hm (targetFullResidueParameter m hm lam))
    ∃ R F : FlatConnection K,
      R.val.val = (referenceB m hm lam.val).form ∧
      F.val.val = (residueB m hm lam).form ∧
      (∃ q : SU2, ∀ g : FundamentalGroup (Complement K) b,
        holonomy R b g = q * sourceReferenceModel m hm lam g * q⁻¹) ∧
      (∃ q : SU2, ∀ g : FundamentalGroup (Complement K) b,
        holonomy F b g = q * fullSourceRepresentation m hm lam g * q⁻¹) ∧
      BetaSmooth βR ∧ BetaSmooth βF ∧ 0 < r0 m hm ∧
      NativeCollarNormalForm K R.val.val lam.val βR (r0 m hm) ∧
      NativeCollarNormalForm K F.val.val lam.val βF (r0 m hm) ∧
      (∀ ν ell : ℕ, (ν : ℝ) * lam.val = (ell : ℝ) →
        BoundaryModel.NormalForm K ν ell R.val ∧ BoundaryModel.NormalForm K ν ell F.val) ∧
      (birthTargetLowerResidue m < lam.val →
        let μ := collarBasedPositiveMeridian K b (canonicalCollarReferencePaths K)
        let H := deckHolonomy lam.val 0 (Multiplicative.ofAdd (1, 0))
        ∀ A : FlatConnection K,
          (∃ u : SU2, holonomy A b μ = u * H * u⁻¹) →
          ∃ (J : FlatConnection K) (u : SU2),
            (J = R ∨ J = F) ∧
            (∀ g, holonomy A b g = u * holonomy J b g * u⁻¹) ∧
            ∃! g : Gauge K, g.val b = u ∧ act g J.val = A.val ∧
          ∀ (p : Complement K) (v : TangentSpace (𝓡 3) p),
            mvfderiv (𝓡 3) (fun q => (g.val q : Matrix2)) p v =
              (g.val p : Matrix2) * J.val.val p v - A.val.val p v * (g.val p : Matrix2)) := by
  intro m hm lam K b βR βF
  obtain ⟨R, F, hR, hF, hqR, hqF, hsR, hsF, hr, hcR, hcF, hnormal,
      A₀, B₀, gR, gF, hA₀, hB₀, _, _, _, _, hholR, hholF⟩ :=
    the_two_actual_based_collar_gauges_supply_flat_source_normal_forms_with_the_original_holonomies_and_longitudes
      m hm lam
  refine ⟨R, F, hR, hF, hqR, hqF, hsR, hsF, hr, hcR, hcF, hnormal, ?_⟩
  intro hlo μ H A hA
  obtain ⟨J₀, u, hbranch, hu, _⟩ :=
    every_original_source_meridional_flat_is_a_smooth_gauge_of_the_actual_reference_or_full_form_with_its_exact_differential
      m hm lam hlo A hA
  have normalized : ∃ J : FlatConnection K,
      (J = R ∨ J = F) ∧ holonomy J₀ b = holonomy J b := by
    rcases hbranch with h | h
    · have he : J₀ = A₀ := Subtype.ext (Subtype.ext (h.trans hA₀.symm))
      exact ⟨R, Or.inl rfl, (congrArg (fun T : FlatConnection K => holonomy T b) he).trans hholR⟩
    · have he : J₀ = B₀ := Subtype.ext (Subtype.ext (h.trans hB₀.symm))
      exact ⟨F, Or.inr rfl, (congrArg (fun T : FlatConnection K => holonomy T b) he).trans hholF⟩
  obtain ⟨J, hJ, hhol⟩ := normalized
  have hconj : ∀ γ, holonomy A b γ = u * holonomy J b γ * u⁻¹ := by
    intro γ
    rw [← hhol]
    exact hu γ
  refine ⟨J, u, hJ, hconj, ?_⟩
  obtain ⟨g, ⟨hb, hg⟩, huniq⟩ :=
    (the_two_actual_flat_connections_have_a_unique_intertwining_gauge_at_the_prescribed_base_value_exactly_for_holonomy_conjugacy
      K J A b u).mp hconj
  refine ⟨g, ⟨hb, hg, ?_⟩, fun k hk => huniq k ⟨hk.1, hk.2.1⟩⟩
  intro p v
  have hi : ((g.val p)⁻¹ : SU2) * (g.val p : Matrix2) = (1 : Matrix2) := by
    change (((g.val p)⁻¹ * g.val p : SU2) : Matrix2) = 1
    simp
  have hcancel (X : Matrix2) : X * ((g.val p)⁻¹ : SU2) * (g.val p : Matrix2) = X := by
    rw [mul_assoc, hi, mul_one]
  rw [← hg, act_apply, sub_mul, hcancel, hcancel, sub_sub_cancel]

end KnotHolonomy.ProofExecution20261113.OriginalSourceFlatClassificationUsesTheTwoLiteralNormalForms
