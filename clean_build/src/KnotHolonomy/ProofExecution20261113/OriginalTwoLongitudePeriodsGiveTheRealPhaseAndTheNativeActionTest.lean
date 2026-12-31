import KnotHolonomy.ProofExecution20261113.OriginalSourceLongitudePeriodsAreContinuousAndShareTheBirthAnchor
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalLongitudeIntegralsReadTheConcretePhaseOnSpectralInputs
import KnotHolonomy.ProofExecution20261113.OriginalNativeVariationWithTheActualDenseLiftDeterminesTheEntireIntegralAction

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
open KnotHolonomy.ProofExecution20261113
open OriginalSourceLongitudePeriodsAreContinuousAndShareTheBirthAnchor
open OriginalPhysicalLongitudeIntegralsReadTheConcretePhaseOnSpectralInputs
open OriginalNativeVariationWithTheActualDenseLiftDeterminesTheEntireIntegralAction

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoLongitudePeriodsGiveTheRealPhaseAndTheNativeActionTest

theorem the_actual_two_periods_are_the_real_phase_on_the_closed_interval_and_give_the_original_native_action_test :
  ∀ (m : ℕ) (hm : 2 ≤ m),
    let z : ℝ → Circle := fun t => Circle.exp (2 * Real.pi * t)
    let P := fun (a : CircleForm) => ∫ t in (0 : ℝ)..1,
      a (z t) (realCurveTangent (𝓡 1) z t)
    let βR := fun x : ParameterInterval m =>
      sourceBeta m hm x.val (targetReferenceBeta m hm x.val)
    let βF := fun x : ParameterInterval m =>
      sourceBeta m hm x.val (targetFullNativeBeta m hm (targetFullResidueParameter m hm (oldResidue m x)))
    let d := fun x : ParameterInterval m => P (βF x) - P (βR x)
    Continuous d ∧ (∀ x : ParameterInterval m,
      d x = -(KnotHolonomy.concretePhaseModel m hm).beta (2 * Real.pi * x.val)) ∧
    (∀ S : ℝ → ℝ,
      let U := birthTargetTerminalParameter m hm
      let Ω : ℝ → ℝ := fun u => birthPhaseAngle m u / (2 * Real.pi)
      ContinuousOn Ω (Icc 0 U) →
      ContinuousOn S (Icc 0 U) → S 0 = 0 →
      (∀ u ∈ Ioo 0 U, ∃ (x : ParameterInterval m) (v : ℝ), x.val = Ω u ∧
        HasDerivAt Ω v u ∧ HasDerivAt S ((2 / Real.pi) * d x * v) u) →
      ∀ x : ParameterInterval m, S (birthTargetParameter m hm x.val) =
        (KnotHolonomy.concretePhaseModel m hm).action x.val) := by
  intro m hm z P βR βF d
  obtain ⟨_, _, hR, hF, hbirth⟩ :=
    the_actual_two_native_source_longitude_coefficients_and_their_periods_are_continuous_and_agree_exactly_at_birth
      m hm
  have hd : Continuous d := hF.sub hR
  have hzero (x : ParameterInterval m) (hx : x.val = birthTargetLowerResidue m) :
      d x = 0 := by
    change P (βF x) - P (βR x) = 0
    exact sub_eq_zero.mpr (hbirth x hx).2
  refine ⟨hd, ?_⟩
  exact the_actual_phase_and_native_interval_variation_determine_the_real_integral_action_including_both_endpoints
    m hm d hd hzero
    (the_original_preferred_phase_is_the_exponential_of_the_actual_signed_longitude_period_difference_on_all_spectral_inputs
      m hm)

end KnotHolonomy.ProofExecution20261113.OriginalTwoLongitudePeriodsGiveTheRealPhaseAndTheNativeActionTest
