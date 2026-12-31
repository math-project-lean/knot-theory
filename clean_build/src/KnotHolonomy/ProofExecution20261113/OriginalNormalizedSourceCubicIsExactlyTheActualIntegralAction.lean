import KnotHolonomy.ProofExecution20261113.OriginalTwoPhysicalFamiliesAreSimultaneouslyFlatAnchoredAndHaveOneCollar
import KnotHolonomy.ProofExecution20261113.OriginalNormalizedFamilyRowsAreEverywhereCommutingOrUniformlyLipschitz
import KnotHolonomy.ProofExecution20261113.OriginalAnchoredPhysicalFamiliesWithTheActualPeriodsHaveTheIntegralAction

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


open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open SourceOriginalCollarGaugeNormalization
set_option maxHeartbeats 22300000
set_option maxRecDepth 14900
open KnotHolonomy.Dots.Interface
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.SmoothTorusDescent
open MeasureTheory
open KnotHolonomy.ProofExecution20261021.SourceNativeNormalAngle
set_option maxHeartbeats 23500000

open KnotHolonomy.ProofExecution20261021.SourceNFScalarReadbackV2
open Filter
set_option maxHeartbeats 26500000
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261113
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalTwoPhysicalFamiliesAreSimultaneouslyFlatAnchoredAndHaveOneCollar
open OriginalNormalizedFamilyRowsAreEverywhereCommutingOrUniformlyLipschitz
open OriginalAnchoredPhysicalFamiliesWithTheActualPeriodsHaveTheIntegralAction

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalizedSourceCubicIsExactlyTheActualIntegralAction

theorem the_original_full_minus_reference_cubic_is_two_pi_squared_times_the_actual_integral_action_on_the_whole_closed_interval :
  ∀ (m : ℕ) (hm : 2 ≤ m) (ν : ℕ), 0 < (ν : ℝ) →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    let μ := patchedConeMeasure K (ν : ℝ)
    ∀ (x : ParameterInterval m) (R F : SmoothConnection K),
      R.val = (referenceB m hm x.val).form →
      F.val = (residueB m hm (oldResidue m x)).form →
      (∫ p, -(1/3 : ℝ) * inner ℝ (formRows ν F p - formRows ν R p)
        (quadraticRows ν F R p) ∂μ) =
          2 * Real.pi ^ 2 * (KnotHolonomy.concretePhaseModel m hm).action x.val := by
  intro m hm ν hν K μ x R F hR hF
  obtain ⟨ψ, R₀, F₀, r, hr, hinner, hbirth, hdata, hback⟩ :=
    the_actual_two_collar_families_lift_the_entire_closed_interval_with_the_same_physical_rows_and_exact_birth_value
      m hm ν hν
  let ι := fun u : ℝ => targetFullResidueParameter m hm (oldResidue m (ψ u))
  obtain ⟨hctrlR, hctrlF⟩ :=
    each_of_the_actual_two_normalized_families_has_zero_quadratic_terms_or_a_uniform_row_estimate
      m hm ν hν ι R₀ F₀
      (fun u hu => (hdata u hu).2.1)
      (fun u hu => (hdata u hu).2.2.1)
      (fun u hu => (hdata u hu).2.2.2.1)
  let t := birthTargetParameter m hm x.val
  have hR₀ : R = R₀ t := Subtype.ext (hR.trans (hback x).2.2.1.symm)
  have hF₀ : F = F₀ t := Subtype.ext (hF.trans (hback x).2.2.2.symm)
  rw [hR₀, hF₀]
  exact the_actual_common_collar_families_and_their_two_row_bounds_realize_the_integral_action_at_all_original_parameters
    m hm ν hν ψ R₀ F₀ r hr hinner hbirth hctrlR hctrlF
    (fun u hu => ⟨(hdata u hu).1, (hdata u hu).2.2.2.2⟩) x

end KnotHolonomy.ProofExecution20261113.OriginalNormalizedSourceCubicIsExactlyTheActualIntegralAction
