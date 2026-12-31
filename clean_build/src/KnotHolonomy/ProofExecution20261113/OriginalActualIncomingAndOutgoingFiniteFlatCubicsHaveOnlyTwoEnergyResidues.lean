import KnotHolonomy.ProofExecution20261113.OriginalBothEndsAdmitOneChoiceCarryingTheActualLongitudeFormsThroughClassification
import KnotHolonomy.ProofExecution20261113.OriginalWeakFiniteGaugeShiftHasTheExactIntegralPeriodAtEveryCompatibleFrequency
import KnotHolonomy.ProofExecution20261113.OriginalNormalizedSourceCubicIsExactlyTheActualIntegralAction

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
open KnotHolonomy.ProofExecution20261113
open OriginalBothEndsAdmitOneChoiceCarryingTheActualLongitudeFormsThroughClassification
open OriginalWeakFiniteGaugeShiftHasTheExactIntegralPeriodAtEveryCompatibleFrequency
open OriginalNormalizedSourceCubicIsExactlyTheActualIntegralAction
open KnotHolonomy.Dots.Development.HolonomyPerturbation
set_option maxHeartbeats 34700000
set_option maxRecDepth 19000

namespace KnotHolonomy.ProofExecution20261113.OriginalActualIncomingAndOutgoingFiniteFlatCubicsHaveOnlyTwoEnergyResidues

theorem the_true_outgoing_minus_incoming_finite_flat_cubic_is_zero_or_the_actual_action_modulo_the_exact_cover_period :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
    let U : Representative := unknotRepresentative
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    let μ := fun k : Representative => patchedConeMeasure k (ν : ℝ)
    let L := fun (k : Representative) (A B : FlatConnection k) =>
      MemLp (fun p => formRows ν A.val p - formRows ν B.val p) 2 (μ k) ∧
      MemLp (quadraticRows ν A.val B.val) 2 (μ k)
    let D := fun (k : Representative) (A B : FlatConnection k) =>
      -(1/3 : ℝ) * ∫ p, inner ℝ (formRows ν A.val p - formRows ν B.val p)
        (quadraticRows ν A.val B.val p) ∂μ k
    ∃ (I₀ : FlatConnection U) (R F : FlatConnection K),
      R.val.val = (referenceB m hm x.val).form ∧
      F.val.val = (residueB m hm (oldResidue m x)).form ∧
      BoundaryModel.NormalForm U ν ell I₀.val ∧
      BoundaryModel.NormalForm K ν ell R.val ∧ BoundaryModel.NormalForm K ν ell F.val ∧
      (∀ A : FlatConnection U, L U A I₀ →
        ∀ C : FlatConnection K, L K C R →
          ∃ σ z : ℤ, (σ = 0 ∨ σ = 1) ∧
            D K C R - D U A I₀ = 2 * Real.pi ^ 2 *
              ((σ : ℝ) * (KnotHolonomy.concretePhaseModel m hm).action x.val +
                2 * (z : ℝ) / (ν : ℝ))) := by
  intro m hm x hx ν ell hν hcompat U K μ L D
  obtain ⟨I₀, R, F, hR, hF, hIn, hRn, hFn, hI, hNR, hNF, hin, hout⟩ :=
    the_actual_two_end_choices_preserve_the_native_longitudes_along_with_both_meridional_classifications_at_each_spectral_frequency
      m hm x hx ν ell hν hcompat
  refine ⟨I₀, R, F, hR, hF, hIn, hRn, hFn, ?_⟩
  have diagonal (k : Representative) (B : FlatConnection k) : D k B B = 0 := by
    simp [D]
  have haction : D K F R =
      2 * Real.pi ^ 2 * (KnotHolonomy.concretePhaseModel m hm).action x.val := by
    have h :=
      the_original_full_minus_reference_cubic_is_two_pi_squared_times_the_actual_integral_action_on_the_whole_closed_interval
        m hm ν hν x R.val F.val hR hF
    rw [integral_const_mul] at h
    exact h
  intro A hA C hC
  obtain ⟨gI, hgI⟩ := hin A hA.1
  obtain ⟨J, gO, hJ, hgO⟩ := hout C hC.1
  have hshiftI : ∃ z : ℤ, D U A I₀ = D U I₀ I₀ + 2 * Real.pi ^ 2 * (2 * (z : ℝ) / (ν : ℝ)) :=
    the_original_weak_finite_gauge_shift_between_two_actual_anchors_has_the_integral_four_pi_squared_over_nu_period
      U ν hν ell x.val hcompat I₀ I₀ A gI hI hI hA hgI
  obtain ⟨zi, hi⟩ := hshiftI
  rw [diagonal U I₀, zero_add] at hi
  have hshiftO : ∃ z : ℤ, D K C R = D K J R + 2 * Real.pi ^ 2 * (2 * (z : ℝ) / (ν : ℝ)) := by
    refine the_original_weak_finite_gauge_shift_between_two_actual_anchors_has_the_integral_four_pi_squared_over_nu_period
      K ν hν ell x.val hcompat R J C gO hNR ?_ hC hgO
    rcases hJ with he | he
    · rw [he]
      exact hNR
    · rw [he]
      exact hNF
  obtain ⟨zo, ho⟩ := hshiftO
  rcases hJ with he | he
  · refine ⟨0, zo - zi, Or.inl rfl, ?_⟩
    rw [ho, hi, he, diagonal K R, Int.cast_zero, Int.cast_sub]
    ring
  · refine ⟨1, zo - zi, Or.inr rfl, ?_⟩
    rw [ho, hi, he, haction, Int.cast_one, Int.cast_sub]
    ring

end KnotHolonomy.ProofExecution20261113.OriginalActualIncomingAndOutgoingFiniteFlatCubicsHaveOnlyTwoEnergyResidues
