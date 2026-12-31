import KnotHolonomy.ProofExecution20261113.TheUnitValueOfAGaugeForcesTheActualTangentCancellationAndSymmetricSecondDerivative
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import Mathlib.Analysis.Quaternion
import KnotHolonomy.ProofExecution20261113.TheActualBallMeanAndGradientDetermineTheWholeClosedSecondJetGraph
import KnotHolonomy.ProofExecution20261113.TheTrueSymmetricSecondDerivativeIdentifiesTheClosedGradientJetsWithExactlyTheCurlKernel
import KnotHolonomy.ProofExecution20261113.TheActualGradientJetControlsItsUniqueMeanZeroPrimitiveOnTheClosedBall
import KnotHolonomy.ProofExecution20261113.TheTrueThreeDimensionalClosedBallCarriesTheHalfExponentOscillationEstimate
import KnotHolonomy.ProofExecution20261113.TheCompactReflectionAndSharpThreeDimensionalExponentControlFirstJetsWithoutBoundaryData
import KnotHolonomy.ProofExecution20261113.AFirstOrderTwoSampleReflectionProducesACompactExtensionOnTheTrueThreeBall
import KnotHolonomy.ProofExecution20261113.TheTwoRadialReflectionsControlActualThreeBallVolumeAndRemainInsideTheBall
import KnotHolonomy.ProofExecution20261113.TheActualReflectedCollarCarriesTheFullInteriorEnergyWithBoundedDistortion
import KnotHolonomy.ProofExecution20261113.TheReflectedExtensionBoundsItsEntireDerivativeEnergyByTheInteriorFirstJet
import KnotHolonomy.ProofExecution20261113.TheDerivedFirstJetEnergyControlsTheHalfHolderModulusIncludingBothBoundaryPoints
import KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOnEveryThreeBallHasTheExactHilbertNormAndFaithfulValue
import KnotHolonomy.ProofExecution20261113.TheMeanZeroScalarPotentialIsUniformlyLipschitzInTheActualGradientJet
import KnotHolonomy.ProofExecution20261113.EverySmoothScalarHasItsTrueFixedGradientAndTheSameNormalizedPrimitiveOnTheCompletion
import KnotHolonomy.ProofExecution20261113.TheTrueNeumannProjectionRealizesEachMeanZeroGaugeIncrementWithItsActualContinuousValue
import KnotHolonomy.ProofExecution20261113.TheFreeFirstJetClosureHasTheActualInteriorWeakDerivativesAndAFaithfulValueSlot
import KnotHolonomy.ProofExecution20261113.TheClosedScalarGaugeGraphIsFaithfullyDeterminedByItsContinuousBallValue

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry
open KnotHolonomy.ProofExecution20261113.TheUnitValueOfAGaugeForcesTheActualTangentCancellationAndSymmetricSecondDerivative
open KnotHolonomy.ProofExecution20261113.TheActualBallMeanAndGradientDetermineTheWholeClosedSecondJetGraph
open KnotHolonomy.ProofExecution20261113.TheTrueSymmetricSecondDerivativeIdentifiesTheClosedGradientJetsWithExactlyTheCurlKernel
open KnotHolonomy.ProofExecution20261113.TheActualGradientJetControlsItsUniqueMeanZeroPrimitiveOnTheClosedBall
open KnotHolonomy.ProofExecution20261113.TheTrueThreeDimensionalClosedBallCarriesTheHalfExponentOscillationEstimate
open KnotHolonomy.ProofExecution20261113.TheCompactReflectionAndSharpThreeDimensionalExponentControlFirstJetsWithoutBoundaryData
open KnotHolonomy.ProofExecution20261113.AFirstOrderTwoSampleReflectionProducesACompactExtensionOnTheTrueThreeBall
open KnotHolonomy.ProofExecution20261113.TheTwoRadialReflectionsControlActualThreeBallVolumeAndRemainInsideTheBall
open KnotHolonomy.ProofExecution20261113.TheActualReflectedCollarCarriesTheFullInteriorEnergyWithBoundedDistortion
open KnotHolonomy.ProofExecution20261113.TheReflectedExtensionBoundsItsEntireDerivativeEnergyByTheInteriorFirstJet
open KnotHolonomy.ProofExecution20261113.TheDerivedFirstJetEnergyControlsTheHalfHolderModulusIncludingBothBoundaryPoints
open KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOnEveryThreeBallHasTheExactHilbertNormAndFaithfulValue
open KnotHolonomy.ProofExecution20261113.TheMeanZeroScalarPotentialIsUniformlyLipschitzInTheActualGradientJet
open KnotHolonomy.ProofExecution20261113.EverySmoothScalarHasItsTrueFixedGradientAndTheSameNormalizedPrimitiveOnTheCompletion
open KnotHolonomy.ProofExecution20261113.TheTrueNeumannProjectionRealizesEachMeanZeroGaugeIncrementWithItsActualContinuousValue
open KnotHolonomy.ProofExecution20261113.TheFreeFirstJetClosureHasTheActualInteriorWeakDerivativesAndAFaithfulValueSlot
open KnotHolonomy.ProofExecution20261113.TheClosedScalarGaugeGraphIsFaithfullyDeterminedByItsContinuousBallValue

namespace KnotHolonomy.ProofExecution20261113.TheTrueClosedNeumannGraphSuppliesUnitQuaternionTangentAndHessianOnOneConullSet

universe u


/-- The mean and derivative equations make the actual closed set a scalar submodule. -/
private def neumannGraphSubmodule
    {K H : Type u} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : Set (C(K, ℝ) × H)) (L : H →L[ℝ] C(K, ℝ))
    (R : H →L[ℝ] H) (m : C(K, ℝ) →L[ℝ] ℝ)
    (hGraph : ∀ q : C(K, ℝ) × H, q ∈ T ↔
      R q.2 = q.2 ∧ q.1 = L q.2 + ContinuousMap.const K (m q.1)) :
    Submodule ℝ (C(K, ℝ) × H) where
  carrier := T
  zero_mem' := by
    apply (hGraph 0).2
    constructor
    · exact R.map_zero
    · change (0 : C(K, ℝ)) = L 0 + ContinuousMap.const K (m 0)
      ext p
      simp
  add_mem' := by
    intro q r hq hr
    obtain ⟨hqR, hqL⟩ := (hGraph q).1 hq
    obtain ⟨hrR, hrL⟩ := (hGraph r).1 hr
    apply (hGraph (q + r)).2
    constructor
    · change R (q.2 + r.2) = q.2 + r.2
      rw [map_add, hqR, hrR]
    · change q.1 + r.1 = L (q.2 + r.2) + ContinuousMap.const K (m (q.1 + r.1))
      rw [map_add, map_add]
      ext p
      have hqVal := congrArg (fun a : C(K, ℝ) => a p) hqL
      have hrVal := congrArg (fun a : C(K, ℝ) => a p) hrL
      change q.1 p = L q.2 p + m q.1 at hqVal
      change r.1 p = L r.2 p + m r.1 at hrVal
      change q.1 p + r.1 p = (L q.2 p + L r.2 p) + (m q.1 + m r.1)
      rw [hqVal, hrVal]
      abel
  smul_mem' := by
    intro c q hq
    obtain ⟨hqR, hqL⟩ := (hGraph q).1 hq
    apply (hGraph (c • q)).2
    constructor
    · change R (c • q.2) = c • q.2
      rw [map_smul, hqR]
    · change c • q.1 = L (c • q.2) + ContinuousMap.const K (m (c • q.1))
      rw [map_smul, map_smul]
      ext p
      have hqVal := congrArg (fun a : C(K, ℝ) => a p) hqL
      change q.1 p = L q.2 p + m q.1 at hqVal
      change c * q.1 p = c * L q.2 p + c * m q.1
      rw [hqVal, mul_add]

/-- The unit pair has fixed zero derivative and mean equal to its constant value. -/
private theorem unit_mem_neumannGraph
    {K H : Type u} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : Set (C(K, ℝ) × H)) (L : H →L[ℝ] C(K, ℝ))
    (R : H →L[ℝ] H) (m : C(K, ℝ) →L[ℝ] ℝ)
    (hGraph : ∀ q : C(K, ℝ) × H, q ∈ T ↔
      R q.2 = q.2 ∧ q.1 = L q.2 + ContinuousMap.const K (m q.1))
    (hConstant : ∀ c : ℝ, m (ContinuousMap.const K c) = c) :
    ((1, 0) : C(K, ℝ) × H) ∈ neumannGraphSubmodule T L R m hGraph := by
  apply (hGraph (1, 0)).2
  refine ⟨R.map_zero, ?_⟩
  change (1 : C(K, ℝ)) = L 0 + ContinuousMap.const K (m 1)
  have hMeanOne : m 1 = 1 := hConstant 1
  simpa only [map_zero, zero_add, hMeanOne] using
    (show (1 : C(K, ℝ)) = ContinuousMap.const K 1 from rfl)

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev JetValue := PiLp 2 (fun _ : Fin 4 => Space)
private abbrev SkewValue := EuclideanSpace ℝ (Fin 3 × Fin 3)
private abbrev BallMeasure := (volume : Measure Space).restrict (Metric.ball (0 : Space) 1)

private def skewCoordinates (v : JetValue) : SkewValue :=
  WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
    v ij.1.succ ij.2 - v ij.2.succ ij.1)

/-- A fixed Neumann jet has zero curl in Lp and hence symmetric second slots pointwise a.e. -/
private theorem fixed_jet_has_symmetric_slots
    (R : Lp JetValue 2 BallMeasure →L[ℝ] Lp JetValue 2 BallMeasure)
    (C : Lp JetValue 2 BallMeasure →L[ℝ] Lp SkewValue 2 BallMeasure)
    (hC : ∀ z, ⇑(C z) =ᵐ[BallMeasure] fun p => skewCoordinates (z p))
    (hProjectedCurl : ∀ z, C (R z) = 0)
    {z : Lp JetValue 2 BallMeasure} (hFixed : R z = z) :
    ∀ᵐ p ∂BallMeasure, ∀ i j : Fin 3, z p i.succ j = z p j.succ i := by
  have hCurl : C z = 0 := by rw [← hFixed, hProjectedCurl]
  have hSkew := (hC z).symm
  rw [hCurl] at hSkew
  have hZero := hSkew.trans (Lp.coeFn_zero SkewValue 2 BallMeasure)
  filter_upwards [hZero] with p hp
  intro i j
  have hCoordinate := congrArg (fun a : SkewValue => a (i, j)) hp
  change z p i.succ j - z p j.succ i = (0 : SkewValue) (i, j) at hCoordinate
  rw [PiLp.zero_apply] at hCoordinate
  exact sub_eq_zero.mp hCoordinate

theorem every_unit_gauge_on_the_actual_closed_neumann_graph_has_the_true_tangent_and_symmetric_hessian :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let jet := fun (b : E → E) (p : E) =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (e i))) : V)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let d := fun (i : Fin 3) (f : E → ℝ) (p : E) => fderiv ℝ f p (e i)
    let grad := fun (f : E → ℝ) (p : E) =>
      (WithLp.toLp 2 (fun i : Fin 3 => d i f p) : E)
    let Y := EuclideanSpace ℝ (Fin 3 × Fin 3)
    let sk := fun (v : V) => (WithLp.toLp 2
      (fun ij : Fin 3 × Fin 3 => v ij.1.succ ij.2 - v ij.2.succ ij.1) : Y)
    let Z := {z : H | ∃ b : E → E, ContDiff ℝ 1 b ∧ (⇑z =ᵐ[μ] jet b)}
    let A := {z : H | ∃ u : E → ℝ, ContDiff ℝ 2 u ∧ (⇑z =ᵐ[μ] jet (grad u))}
    let K := Metric.closedBall (0 : E) 1
    let P := fun (u : E → ℝ) (x : E) =>
      u x - (μ.real Set.univ)⁻¹ * ∫ y, u y ∂μ
    let X := C(↥K, ℝ)
    let S := {q : X × H | ∃ f : E → ℝ, ContDiff ℝ 2 f ∧
      (∀ x : ↥K, q.1 x = f x.val) ∧ (⇑q.2 =ᵐ[μ] jet (grad f))}
    let ext := fun (u : X) (p : E) => if h : p ∈ K then u ⟨p,h⟩ else 0
    let Q₀ := Quaternion ℝ
    let quat := fun (v : Fin 4 → ℝ) => (⟨v 0, v 1, v 2, v 3⟩ : Q₀)
    let Y₀ := X × H
    let val := fun (x : Fin 4 → Y₀) (p : E) => quat (fun i => ext (x i).1 p)
    let slot := fun (w : Fin 4 → H) (p : E) (i : Fin 4) (j : Fin 3) =>
      quat (fun k => w k p i j)
    let dx := fun (x : Fin 4 → Y₀) (p : E) (i : Fin 3) =>
      slot (fun k => (x k).2) p 0 i
    let d := fun (x : Fin 4 → Y₀) (k : Fin 4) => (x k).2
    let T := closure S
    ∀ (W G : Submodule ℝ H) (R : H →L[ℝ] H) (C : H →L[ℝ] Lp Y 2 μ),
      closure (W : Set H) = closure Z → G ≤ W → (G : Set H) ⊆ A →
      Set.range R = closure (G : Set H) → (∀ x, R (R x) = R x) →
      (∀ z, ⇑(C z) =ᵐ[μ] fun p => sk (z p)) →
      (∀ z ∈ closure (W : Set H), ‖z - R z‖ ^ 2 ≤ (3/4 : ℝ) * ‖C (z - R z)‖ ^ 2) →
      ∀ L : H →L[ℝ] C(↥K, ℝ),
      (∀ z ∈ G, ∀ u : E → ℝ, ContDiff ℝ 2 u → (⇑z =ᵐ[μ] jet (grad u)) →
        ∀ x : ↥K, L z x = P u x.val) →
      ∀ M : Y₀ →L[ℝ] H →L[ℝ] H,
      (∀ q ∈ T, ∀ r ∈ T, (q.1 * r.1, M q r.2 + M r q.2) ∈ T) →
      (∀ q ∈ T, ∀ᵐ p ∂μ, M q q.2 p 0 = ext q.1 p • q.2 p 0) →
      ∀ x : Fin 4 → Y₀, (∀ k, x k ∈ T) →
        (∀ p : ↥K, (∑ k, (x k).1 p ^ 2) = 1) →
        (∑ k, M (x k) (x k).2) = 0 ∧
        ∀ᵐ p ∂μ, Quaternion.normSq (val x p) = 1 ∧
          (∀ i, (dx x p i * star (val x p)).re = 0) ∧
          (∀ i j : Fin 3, slot (d x) p i.succ j = slot (d x) p j.succ i) := by
  dsimp only
  intro W G R C hW hGW hGA hRange hIdem hC hEstimate L hL M hProduct hRead x hx hUnit
  obtain ⟨m, _, _, hConstant, hGraph, _⟩ :=
    the_derivative_of_the_closed_mean_zero_graph_is_the_actual_gradient_projection_space_with_a_linear_inverse
      W G R C hW hGW hGA hRange hIdem hC hEstimate L hL
  let graph := neumannGraphSubmodule _ L R m hGraph
  have hOne := unit_mem_neumannGraph _ L R m hGraph hConstant
  have hProjectedCurl :=
    (symmetric_derivatives_and_the_closed_div_curl_estimate_identify_every_curl_free_jet_as_a_fixed_gradient
      W G R C hW hGW hGA hRange hIdem hC hEstimate).2.1
  have hFaithful : ∀ q ∈ graph, ∀ r ∈ graph, q.1 = r.1 → q = r := by
    intro q hq r hr hValue
    exact (the_actual_closed_scalar_pair_has_the_same_weak_gradient_and_equal_continuous_values_force_equal_jets
      q hq r hr).2.2.mpr hValue
  have hSymm : ∀ q ∈ graph, ∀ᵐ p ∂BallMeasure, ∀ i j : Fin 3,
      q.2 p i.succ j = q.2 p j.succ i := by
    intro q hq
    exact fixed_jet_has_symmetric_slots R C hC hProjectedCurl ((hGraph q).1 hq).1
  exact the_unit_scalar_graph_identity_gives_the_jet_tangent_and_all_symmetric_quaternion_hessian_components
    graph M hOne hFaithful hProduct hRead hSymm x hx hUnit

end KnotHolonomy.ProofExecution20261113.TheTrueClosedNeumannGraphSuppliesUnitQuaternionTangentAndHessianOnOneConullSet
