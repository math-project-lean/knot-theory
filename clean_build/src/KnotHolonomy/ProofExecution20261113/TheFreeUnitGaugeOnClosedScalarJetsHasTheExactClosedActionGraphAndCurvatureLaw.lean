import KnotHolonomy.ProofExecution20261113.TheWeakQuaternionGaugeEquationDefinesTheSameClosedGraphAsTheGenuineBilateralAction
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import Mathlib.Analysis.Quaternion
import KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOfTheBilateralFrameChangeHasItsFullInverseDerivativeAndExactOrder
import KnotHolonomy.ProofExecution20261113.BothQuaternionActionsLiftThroughTheSameContinuousBilinearMapAndEveryAlmostLinearReading
import KnotHolonomy.ProofExecution20261113.TheTwoActualQuaternionProductsReadAllFourFirstJetSlotsWithTheirOrderedDerivatives
import KnotHolonomy.ProofExecution20261113.BothFreeClosedQuaternionActionsRealizeTheSameGaugeEquationInAllActualSlots
import KnotHolonomy.ProofExecution20261113.TheUnitValueOfAGaugeForcesTheActualTangentCancellationAndSymmetricSecondDerivative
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
import KnotHolonomy.ProofExecution20261113.TheTrueClosedNeumannGraphSuppliesUnitQuaternionTangentAndHessianOnOneConullSet
import KnotHolonomy.ProofExecution20261113.TheFourActualTransformedJetRowsArePureAndDetermineTheTrueThreeCurvatureSlots
import KnotHolonomy.ProofExecution20261113.TheTrueQuaternionGaugeJetEquationForcesCurvatureConjugacyAndRetainsTheUnitTangent
import KnotHolonomy.ProofExecution20261113.TheActualProductRuleForGaugeRowsCarriesCurvatureNormsAndTwoConsecutiveFrameChanges
import KnotHolonomy.ProofExecution20261113.TheSameClosedGaugeJetEquationCarriesTheOriginalOrderedCommutatorAndEveryCurvatureNorm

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
open KnotHolonomy.ProofExecution20261113.TheWeakQuaternionGaugeEquationDefinesTheSameClosedGraphAsTheGenuineBilateralAction
open KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOfTheBilateralFrameChangeHasItsFullInverseDerivativeAndExactOrder
open KnotHolonomy.ProofExecution20261113.BothQuaternionActionsLiftThroughTheSameContinuousBilinearMapAndEveryAlmostLinearReading
open KnotHolonomy.ProofExecution20261113.TheTwoActualQuaternionProductsReadAllFourFirstJetSlotsWithTheirOrderedDerivatives
open KnotHolonomy.ProofExecution20261113.BothFreeClosedQuaternionActionsRealizeTheSameGaugeEquationInAllActualSlots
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
open KnotHolonomy.ProofExecution20261113.TheTrueClosedNeumannGraphSuppliesUnitQuaternionTangentAndHessianOnOneConullSet
open KnotHolonomy.ProofExecution20261113.TheFourActualTransformedJetRowsArePureAndDetermineTheTrueThreeCurvatureSlots
open KnotHolonomy.ProofExecution20261113.TheTrueQuaternionGaugeJetEquationForcesCurvatureConjugacyAndRetainsTheUnitTangent
open KnotHolonomy.ProofExecution20261113.TheActualProductRuleForGaugeRowsCarriesCurvatureNormsAndTwoConsecutiveFrameChanges
open KnotHolonomy.ProofExecution20261113.TheSameClosedGaugeJetEquationCarriesTheOriginalOrderedCommutatorAndEveryCurvatureNorm

namespace KnotHolonomy.ProofExecution20261113.TheFreeUnitGaugeOnClosedScalarJetsHasTheExactClosedActionGraphAndCurvatureLaw

universe u

theorem the_true_unit_first_jets_have_the_actual_closed_bilateral_graph_and_all_nine_covariance_slots :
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
    let Agrad := {z : H | ∃ u : E → ℝ, ContDiff ℝ 2 u ∧ (⇑z =ᵐ[μ] jet (grad u))}
    let K := Metric.closedBall (0 : E) 1
    let P := fun (u : E → ℝ) (x : E) =>
      u x - (μ.real Set.univ)⁻¹ * ∫ y, u y ∂μ
    let X := C(↥K, ℝ)
    let S := {q : X × H | ∃ f : E → ℝ, ContDiff ℝ 2 f ∧
      (∀ x : ↥K, q.1 x = f x.val) ∧ (⇑q.2 =ᵐ[μ] jet (grad f))}
    let ext := fun (u : X) (p : E) => if h : p ∈ K then u ⟨p,h⟩ else 0
    letI : Fact (1 ≤ (6 : ENNReal)) := ⟨by norm_num⟩
    let cross := fun (g b : E) => (WithLp.toLp 2
      (Fin.cases (motive := fun _ : Fin 4 => E) 0 (fun i => g i • b)) : V)
    let Q₀ := Quaternion ℝ
    let quat := fun (v : Fin 4 → ℝ) => (⟨v 0, v 1, v 2, v 3⟩ : Q₀)
    let Y₀ := X × H
    let val := fun (x : Fin 4 → Y₀) (p : E) => quat (fun i => ext (x i).1 p)
    let slot := fun (w : Fin 4 → H) (p : E) (i : Fin 4) (j : Fin 3) =>
      quat (fun k => w k p i j)
    let dx := fun (x : Fin 4 → Y₀) (p : E) (i : Fin 3) =>
      slot (fun k => (x k).2) p 0 i
    let d := fun (x : Fin 4 → Y₀) (k : Fin 4) => (x k).2
    let adj := fun (x : Fin 4 → Y₀) (k : Fin 4) => if k = 0 then x k else -x k
    let inj := fun (a : Fin 3 → H) =>
      Fin.cases (motive := fun _ : Fin 4 => H) 0 a
    let im := fun (z : Fin 4 → H) (i : Fin 3) => z i.succ
    let A := fun (a : Fin 3 → H) (p : E) (i : Fin 4) (j : Fin 3) =>
      (⟨0, a 0 p i j, a 1 p i j, a 2 p i j⟩ : Q₀)
    let curv := fun (a : Fin 3 → H) (p : E) (i j : Fin 3) =>
      A a p i.succ j - A a p j.succ i + (A a p 0 i * A a p 0 j - A a p 0 j * A a p 0 i)
    let U := Fin 3 → H
    let G₀ := Fin 4 → Y₀
    let Z₀ := closure Z
    let reg := fun (a : U) => ∀ i, a i ∈ Z₀
    let T := closure S
    ∀ (W G : Submodule ℝ H) (R : H →L[ℝ] H) (C : H →L[ℝ] Lp Y 2 μ),
      closure (W : Set H) = closure Z → G ≤ W → (G : Set H) ⊆ Agrad →
      Set.range R = closure (G : Set H) → (∀ x, R (R x) = R x) →
      (∀ z, ⇑(C z) =ᵐ[μ] fun p => sk (z p)) →
      (∀ z ∈ closure (W : Set H), ‖z - R z‖ ^ 2 ≤ (3/4 : ℝ) * ‖C (z - R z)‖ ^ 2) →
      ∀ L : H →L[ℝ] C(↥K, ℝ),
      (∀ z ∈ G, ∀ u : E → ℝ, ContDiff ℝ 2 u → (⇑z =ᵐ[μ] jet (grad u)) →
        ∀ x : ↥K, L z x = P u x.val) →
      ∀ M : Y₀ →L[ℝ] H →L[ℝ] H,
      (∀ q ∈ T, ∀ r ∈ T, (q.1 * r.1, M q r.2 + M r q.2) ∈ T) →
      (∀ q ∈ T, -q ∈ T ∧ q.2 ∈ Z₀) → (∀ q ∈ T, ∀ z ∈ Z₀, M q z ∈ Z₀) →
      ∀ J : H →L[ℝ] Lp E 6 μ, (∀ z ∈ Z₀, ⇑(J z) =ᵐ[μ] fun p => z p 0) →
      (∀ (u : X) (z w : H), ⇑(M (u,z) w) =ᵐ[μ] fun p =>
        ext u p • w p + cross (J z p) (J w p)) →
      ∃ L₁ R₁ : G₀ →L[ℝ] (Fin 4 → H) →L[ℝ] (Fin 4 → H),
      (∀ e : Y₀, (∀ w, M e w = w) → ∀ y, L₁ (Pi.single 0 e) y = y ∧ R₁ (Pi.single 0 e) y = y) ∧
      let act := fun (x : G₀) (a : U) => im (R₁ (adj x) (L₁ x (inj a) - d x))
      let unit := fun (x : G₀) => (∀ k, x k ∈ T) ∧
        (∀ p : ↥K, Quaternion.normSq (val x p.val) = 1)
      let fit := fun (x : G₀) (a b : U) =>
        ∀ᵐ p ∂μ, ∀ j : Fin 3, dx x p j = val x p * A a p 0 j - A b p 0 j * val x p
      Continuous (fun p : G₀ × U => act p.1 p.2) ∧
      IsClosed {x | unit x} ∧
      (∀ x, unit x ↔ (∀ k, x k ∈ T) ∧ (∀ p : ↥K, (∑ k, (x k).1 p ^ 2) = 1)) ∧
      (∀ x, unit x → ∀ k, ‖(x k).1‖ ≤ 1) ∧
      (∀ x a, unit x → reg a →
        reg (act x a) ∧ fit x a (act x a) ∧
        ∀ b, reg b → (fit x a b ↔ b = act x a)) ∧
      (∀ x a b, unit x → reg a → reg b → fit x a b →
          (∀ᵐ p ∂μ, ∀ i j, curv b p i j = val x p * curv a p i j * star (val x p) ∧
            ‖curv b p i j‖ = ‖curv a p i j‖)) ∧
      IsClosed {p : U × U × G₀ |
        reg p.1 ∧ reg p.2.1 ∧ unit p.2.2 ∧ fit p.2.2 p.1 p.2.1} := by
  intro E e V jet B μ H deriv grad Y sk Z Agrad K P X S ext cross
    Q₀ quat Y₀ val slot dx d adj inj im A curv U G₀ Z₀ reg T
    W G R C hW hG hGrad hRange hIdem hC hEstimate L hL M hMul hMinus hStable
    J hJ hM
  let _ : Fact (1 ≤ (6 : ENNReal)) := ⟨by norm_num⟩

  have hClosure : (W.topologicalClosure : Set H) = Z₀ := hW
  have hClosedMem {z : H} : z ∈ W.topologicalClosure ↔ z ∈ Z₀ := by
    change z ∈ (W.topologicalClosure : Set H) ↔ z ∈ Z₀
    rw [hClosure]
  have hMinus' (q : Y₀) (hq : q ∈ T) : -q ∈ T ∧ q.2 ∈ W.topologicalClosure :=
    ⟨(hMinus q hq).1, hClosedMem.mpr (hMinus q hq).2⟩
  have hStable' (q : Y₀) (hq : q ∈ T) (z : H) (hz : z ∈ W.topologicalClosure) :
      M q z ∈ W.topologicalClosure :=
    hClosedMem.mpr (hStable q hq z (hClosedMem.mp hz))
  obtain ⟨L₁, R₁, _, _, hIdentity, _, hLift⟩ :=
    the_two_canonical_hamilton_lifts_carry_the_free_closed_gauge_rows_with_their_true_ordered_derivatives
      T W.topologicalClosure hMinus' J M (fun z hz => hJ z (hClosedMem.mp hz)) hStable' hM

  -- The cross term in the product rule contributes only derivative slots.
  have hZeroSlot (q : Y₀) (_hq : q ∈ T) :
      ∀ᵐ p ∂μ, M q q.2 p 0 = ext q.1 p • q.2 p 0 := by
    filter_upwards [hM q.1 q.2 q.2] with p hp
    change M (q.1, q.2) q.2 p 0 = _
    rw [hp]
    change ext q.1 p • q.2 p 0 + (0 : E) = ext q.1 p • q.2 p 0
    exact add_zero _
  have hTangent :=
    every_unit_gauge_on_the_actual_closed_neumann_graph_has_the_true_tangent_and_symmetric_hessian
      W G R C hW hG hGrad hRange hIdem hC hEstimate L hL M hMul hZeroSlot

  let act₁ := fun (x : G₀) (a : U) => im (R₁ (adj x) (L₁ x (inj a) - d x))
  have hCont : Continuous (fun p : G₀ × U => act₁ p.1 p.2) := by
    have hIn : Continuous (fun p : G₀ × U => inj p.2) := by
      apply continuous_pi
      intro k
      refine Fin.cases ?_ (fun j => ?_) k
      · change Continuous (fun _ : G₀ × U => (0 : H))
        exact continuous_const
      · change Continuous (fun p : G₀ × U => p.2 j)
        exact (continuous_apply j).comp continuous_snd
    have hAdj : Continuous (fun p : G₀ × U => adj p.1) := by
      apply continuous_pi
      intro k
      have hCoord : Continuous (fun p : G₀ × U => p.1 k) :=
        (continuous_apply k).comp continuous_fst
      change Continuous (fun p : G₀ × U => if k = 0 then p.1 k else -p.1 k)
      by_cases hk : k = 0
      · simp only [ite_eq_left hk]
        exact hCoord
      · simp only [ite_eq_right hk]
        exact hCoord.neg
    have hD : Continuous (fun p : G₀ × U => d p.1) :=
      continuous_pi fun k => continuous_snd.comp ((continuous_apply k).comp continuous_fst)
    have hLeft : Continuous (fun p : G₀ × U => L₁ p.1 (inj p.2)) :=
      (L₁.continuous.comp continuous_fst).clm_apply hIn
    have hBoth : Continuous (fun p : G₀ × U => R₁ (adj p.1) (L₁ p.1 (inj p.2) - d p.1)) :=
      (R₁.continuous.comp hAdj).clm_apply (hLeft.sub hD)
    exact continuous_pi fun i => (continuous_apply i.succ).comp hBoth

  have hFaith (z : H) (hz : z ∈ Z₀) (w : H) (hw : w ∈ Z₀)
      (hVal : ∀ᵐ p ∂μ, z p 0 = w p 0) : z = w :=
    (the_true_compactly_supported_weak_derivative_recovers_every_free_first_jet_from_its_value
      z hz w hw).2.mpr hVal

  refine ⟨L₁, R₁, hIdentity, ?_⟩
  refine a_weak_intertwiner_is_exactly_the_continuous_gauge_action_on_the_closed_unit_graph
    T act₁ isClosed_closure hCont hFaith ?_
  intro x a hx hUnit ha
  have hIn (k : Fin 4) : inj a k ∈ W.topologicalClosure := by
    refine Fin.cases ?_ (fun j => ?_) k
    · exact W.topologicalClosure.zero_mem
    · exact hClosedMem.mpr (ha j)
  let z := R₁ (adj x) (L₁ x (inj a) - d x)
  obtain ⟨hz, hSlots⟩ := hLift x (inj a) hx hIn
  have hz₀ : z 0 ∈ Z₀ := hClosedMem.mp (hz 0)
  obtain ⟨_, _, hCurvature⟩ :=
    faithfulness_and_the_true_product_derivative_make_the_closed_ball_gauge_transform_pure_and_curvature_covariant
      x a z hz₀ (hTangent x hx hUnit).2 hSlots
  have hReg : reg (act₁ x a) := fun j => hClosedMem.mp (hz j.succ)
  refine ⟨hReg, ?_, ?_⟩
  · filter_upwards [hCurvature] with p hp
    exact fun j => (hp j).2.1
  · filter_upwards [hCurvature] with p hp
    exact fun i j => (hp j).2.2 i

end KnotHolonomy.ProofExecution20261113.TheFreeUnitGaugeOnClosedScalarJetsHasTheExactClosedActionGraphAndCurvatureLaw
