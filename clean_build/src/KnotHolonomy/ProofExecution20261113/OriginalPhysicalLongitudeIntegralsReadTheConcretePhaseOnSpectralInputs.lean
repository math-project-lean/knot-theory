import KnotHolonomy.ProofExecution20261113.OriginalNormalFormHasTheExactFullPullbackToEachSmallTorus
import KnotHolonomy.ProofExecution20261113.OriginalTwoPhysicalLoopsReadTheExactScalarLongitudeIntegral
import KnotHolonomy.ProofExecution20261113.OriginalSimultaneousSmallCircleTransportsReadTheActualPreferredEigenphase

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
open OriginalNormalFormHasTheExactFullPullbackToEachSmallTorus
open OriginalTwoPhysicalLoopsReadTheExactScalarLongitudeIntegral
open OriginalSimultaneousSmallCircleTransportsReadTheActualPreferredEigenphase
open KnotHolonomy.Dots.Interface
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open MeasureTheory
set_option maxHeartbeats 23000000

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalLongitudeIntegralsReadTheConcretePhaseOnSpectralInputs

theorem the_original_preferred_phase_is_the_exponential_of_the_actual_signed_longitude_period_difference_on_all_spectral_inputs :
  ∀ (m : ℕ) (hm : 2 ≤ m),
    let z : ℝ → Circle := fun t => Circle.exp (2 * Real.pi * t)
    let P := fun (a : CircleForm) => ∫ t in (0 : ℝ)..1,
      a (z t) (realCurveTangent (𝓡 1) z t)
    let βR := fun x : ParameterInterval m =>
      sourceBeta m hm x.val (targetReferenceBeta m hm x.val)
    let βF := fun x : ParameterInterval m =>
      sourceBeta m hm x.val (targetFullNativeBeta m hm (targetFullResidueParameter m hm (oldResidue m x)))
    ∀ (x : ParameterInterval m), x ∈ spectralParameters m →
      Complex.exp (((-(P (βF x) - P (βR x)) : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((((KnotHolonomy.concretePhaseModel m hm).beta
          (2 * Real.pi * (x : ℝ)) : ℝ) : ℂ) * Complex.I) := by
  intro m hm z P βR βF x hx
  let K := OrientedDoubleTwistEmbedding.actualRepresentative m
  obtain ⟨R,F,_,_,_,_,h₀,hR,hF,hloops⟩ :=
    the_two_physical_based_frames_at_each_radius_give_the_original_preferred_phase_from_the_same_four_small_circle_transports
      m hm x hx
  let r := min (r0 m hm / 2) (tubeRadius K / 2)
  have hr : 0 < r := lt_min (half_pos h₀) (half_pos (tubeRadius_pos K))
  have ht : r < tubeRadius K := (min_le_right _ _).trans_lt (half_lt_self (tubeRadius_pos K))
  have hr₀ : r < r0 m hm := (min_le_left _ _).trans_lt (half_lt_self h₀)
  obtain ⟨μ,lon,hμ,hlon,hphase⟩ := hloops r hr ht
  have hpR :=
    the_native_normal_form_pulls_back_on_every_tangent_to_the_meridian_rate_and_the_actual_longitude_covector
      K R (x : ℝ) (βR x) (r0 m hm) hR r hr ht hr₀
  have hpF :=
    the_native_normal_form_pulls_back_on_every_tangent_to_the_meridian_rate_and_the_actual_longitude_covector
      K F (x : ℝ) (βF x) (r0 m hm) hF r hr ht hr₀
  obtain ⟨hmR,hlR⟩ :=
    (the_actual_small_circle_paths_have_simultaneous_deck_values_with_the_negative_native_longitude_period
      K R (x : ℝ) (βR x) r hr ht hpR).2 μ lon hμ hlon
  obtain ⟨hmF,hlF⟩ :=
    (the_actual_small_circle_paths_have_simultaneous_deck_values_with_the_negative_native_longitude_period
      K F (x : ℝ) (βF x) r hr ht hpF).2 μ lon hμ hlon
  have hscale (a b : ℝ) : -(a - b) =
      2 * Real.pi * (-a / (2 * Real.pi) - -b / (2 * Real.pi)) := by
    rw [← sub_div, mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)]
    ring
  rw [hscale (P (βF x)) (P (βR x))]
  exact hphase (-P (βR x) / (2 * Real.pi)) (-P (βF x) / (2 * Real.pi)) hmR hlR hmF hlF

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalLongitudeIntegralsReadTheConcretePhaseOnSpectralInputs
