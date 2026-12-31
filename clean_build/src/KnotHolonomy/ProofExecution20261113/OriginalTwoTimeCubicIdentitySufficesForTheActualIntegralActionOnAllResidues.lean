import KnotHolonomy.ProofExecution20261113.OriginalFiniteFlatRectangleDeterminesTheActionDerivativeWithoutAPeriodDerivative
import KnotHolonomy.ProofExecution20261113.OriginalTwoLongitudePeriodsGiveTheRealPhaseAndTheNativeActionTest
import KnotHolonomy.ProofExecution20261113.OriginalNativeFrequencyIsAnalyticOnTheClosedPositiveBranch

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
open OriginalFiniteFlatRectangleDeterminesTheActionDerivativeWithoutAPeriodDerivative
open OriginalTwoLongitudePeriodsGiveTheRealPhaseAndTheNativeActionTest
open OriginalNativeFrequencyIsAnalyticOnTheClosedPositiveBranch
open Filter

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoTimeCubicIdentitySufficesForTheActualIntegralActionOnAllResidues

theorem the_actual_longitude_rectangle_and_same_family_zero_derivatives_determine_the_whole_original_action :
  ∀ (m : ℕ) (hm : 2 ≤ m),
    let z : ℝ → Circle := fun t => Circle.exp (2 * Real.pi * t)
    let P := fun (a : CircleForm) => ∫ t in (0 : ℝ)..1,
      a (z t) (realCurveTangent (𝓡 1) z t)
    let βR := fun x : ParameterInterval m =>
      sourceBeta m hm x.val (targetReferenceBeta m hm x.val)
    let βF := fun x : ParameterInterval m =>
      sourceBeta m hm x.val (targetFullNativeBeta m hm (targetFullResidueParameter m hm (oldResidue m x)))
    let d := fun x : ParameterInterval m => P (βF x) - P (βR x)
    let U := birthTargetTerminalParameter m hm
    let Ω : ℝ → ℝ := fun u => birthPhaseAngle m u / (2 * Real.pi)
    let J := Icc (0 : ℝ) U
    ∀ (S : ℝ → ℝ), S 0 = 0 →
    (∀ u ∈ J, ∃ E : ℝ → ℝ, HasDerivWithinAt E 0 J u ∧
      ∀ t ∈ J, ∀ x y : ParameterInterval m, x.val = Ω u → y.val = Ω t →
        S t - S u = E t + 2 * Real.pi * (Ω t - Ω u) * (d y + d x)) →
    ∀ x : ParameterInterval m,
      S (birthTargetParameter m hm x.val) =
        2 * Real.pi ^ 2 * (KnotHolonomy.concretePhaseModel m hm).action x.val := by
  classical
  intro m hm z P βR βF d U Ω J S hzero hrect x
  obtain ⟨hΩ, _, _, hreg⟩ :=
    the_actual_native_frequency_is_analytic_and_inverts_the_original_parameter_including_both_endpoints
      m hm
  obtain ⟨hd, _, htest⟩ :=
    the_actual_two_periods_are_the_real_phase_on_the_closed_interval_and_give_the_original_native_action_test
      m hm
  let ψ : ℝ → ParameterInterval m := fun u =>
    if hu : u ∈ J then ⟨Ω u, (hreg u hu).2.1⟩ else x
  have hψ (u : ℝ) (hu : u ∈ J) : (ψ u).val = Ω u := by
    simp only [ψ, dite_eq_left hu]
  have hcψ : ContinuousOn ψ J := by
    apply Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
    exact hΩ.congr (fun u hu => hψ u hu)
  let D := d ∘ ψ
  have hD : ContinuousOn D J := hd.comp_continuousOn hcψ
  let A := fun t => S t / (2 * Real.pi ^ 2)
  have hder (u : ℝ) (hu : u ∈ J) : HasDerivAt Ω (deriv Ω u) u ∧
      HasDerivWithinAt A (2 / Real.pi * D u * deriv Ω u) J u := by
    have hΩu : HasDerivAt Ω (deriv Ω u) u :=
      ((hreg u hu).1.differentiableAt (by simp)).hasDerivAt
    obtain ⟨E, hE, heq⟩ := hrect u hu
    refine ⟨hΩu, ?_⟩
    exact the_anchored_two_time_identity_and_zero_cubic_derivative_give_the_normalized_action_derivative
      J Ω D S E u (deriv Ω u) hu hΩu (hD u hu) hE
      (fun t ht => heq t ht (ψ u) (ψ t) (hψ u hu) (hψ t ht))
  have hcA : ContinuousOn A J := fun u hu => (hder u hu).2.continuousWithinAt
  have hA0 : A 0 = 0 := by simp only [A, hzero, zero_div]
  have hint (u : ℝ) (hu : u ∈ Ioo 0 U) : ∃ (y : ParameterInterval m) (v : ℝ),
      y.val = Ω u ∧ HasDerivAt Ω v u ∧ HasDerivAt A (2 / Real.pi * d y * v) u := by
    have hj : u ∈ J := ⟨hu.1.le, hu.2.le⟩
    obtain ⟨h₁, h₂⟩ := hder u hj
    exact ⟨ψ u, deriv Ω u, hψ u hj, h₁, h₂.hasDerivAt (Icc_mem_nhds hu.1 hu.2)⟩
  have heq := htest A hΩ hcA hA0 hint x
  exact (div_eq_iff (by positivity : (2 * Real.pi ^ 2 : ℝ) ≠ 0)).mp heq |>.trans (mul_comm _ _)

end KnotHolonomy.ProofExecution20261113.OriginalTwoTimeCubicIdentitySufficesForTheActualIntegralActionOnAllResidues
