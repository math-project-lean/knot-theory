import KnotHolonomy.ProofExecution20261113.TheClosedScalarCayleyCorrectionHasTheExactRationalQuaternionValueAndAdjointNaturality
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import Mathlib.Analysis.Quaternion
import KnotHolonomy.ProofExecution20261113.TheLocalCayleyGaugeHasAnActualInverseInTheClosedScalarGraphAndIdentityLinearPart
import KnotHolonomy.ProofExecution20261113.TheSameLocalCayleyIncrementIsUnitaryInTheEntireClosedSecondJetProduct
import KnotHolonomy.ProofExecution20261113.TheClosedSecondJetGraphHasItsTrueBilinearProductAndLiftedThreeParameterUnitaryIncrement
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
import KnotHolonomy.ProofExecution20261113.TheClosedSecondJetProductActsAssociativelyOnEveryActualFreeFirstJet
import KnotHolonomy.ProofExecution20261113.ActualContinuousValuesAndSixthPowerGradientSlotsGiveAFirstJetMultiplier
import KnotHolonomy.ProofExecution20261113.TheRepresentedSixNormBoundGivesTheCanonicalLinearReadingOnTheWholeJetClosure
import KnotHolonomy.ProofExecution20261113.TheTrueUnitBallJetsGiveTheCriticalSixthPowerEstimateForEverySmoothDifference
import KnotHolonomy.ProofExecution20261113.OnTheUnitBallEverySmoothJetSubspaceHasItsTrueSixthPowerLimitReading
import KnotHolonomy.ProofExecution20261113.TheScalarGaugeActionMultipliesTheOriginalFirstJetWithItsTrueLeibnizRule
import KnotHolonomy.ProofExecution20261113.TheActualLeibnizActionGivesAUnitalProductAndAModuleOnTheTwoClosedBallSpaces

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
open KnotHolonomy.ProofExecution20261113.TheClosedScalarCayleyCorrectionHasTheExactRationalQuaternionValueAndAdjointNaturality
open KnotHolonomy.ProofExecution20261113.TheLocalCayleyGaugeHasAnActualInverseInTheClosedScalarGraphAndIdentityLinearPart
open KnotHolonomy.ProofExecution20261113.TheSameLocalCayleyIncrementIsUnitaryInTheEntireClosedSecondJetProduct
open KnotHolonomy.ProofExecution20261113.TheClosedSecondJetGraphHasItsTrueBilinearProductAndLiftedThreeParameterUnitaryIncrement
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
open KnotHolonomy.ProofExecution20261113.TheClosedSecondJetProductActsAssociativelyOnEveryActualFreeFirstJet
open KnotHolonomy.ProofExecution20261113.ActualContinuousValuesAndSixthPowerGradientSlotsGiveAFirstJetMultiplier
open KnotHolonomy.ProofExecution20261113.TheRepresentedSixNormBoundGivesTheCanonicalLinearReadingOnTheWholeJetClosure
open KnotHolonomy.ProofExecution20261113.TheTrueUnitBallJetsGiveTheCriticalSixthPowerEstimateForEverySmoothDifference
open KnotHolonomy.ProofExecution20261113.OnTheUnitBallEverySmoothJetSubspaceHasItsTrueSixthPowerLimitReading
open KnotHolonomy.ProofExecution20261113.TheScalarGaugeActionMultipliesTheOriginalFirstJetWithItsTrueLeibnizRule
open KnotHolonomy.ProofExecution20261113.TheActualLeibnizActionGivesAUnitalProductAndAModuleOnTheTwoClosedBallSpaces

namespace KnotHolonomy.ProofExecution20261113.TheActualMeanZeroGaugeCorrectionHasTheSameValueUnderQuaternionConjugation

universe u

theorem the_same_actual_scalar_product_and_neumann_primitive_supply_the_natural_local_gauge_correction :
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
    let Y₀ := X × H
    let e₀ : Y₀ := (1,0)
    let T := closure S
    letI : Fact (1 ≤ (6 : ENNReal)) := ⟨by norm_num⟩
    let ext := fun (u : X) (x : E) => if h : x ∈ K then u ⟨x, h⟩ else 0
    let cross := fun (g b : E) => (WithLp.toLp 2
      (Fin.cases (motive := fun _ : Fin 4 => E) 0 (fun i => g i • b)) : V)
    ∀ (W G : Submodule ℝ H) (R : H →L[ℝ] H) (C : H →L[ℝ] Lp Y 2 μ),
      closure (W : Set H) = closure Z → G ≤ W → (G : Set H) ⊆ A →
      Set.range R = closure (G : Set H) → (∀ x, R (R x) = R x) →
      (∀ z, ⇑(C z) =ᵐ[μ] fun p => sk (z p)) →
      (∀ z ∈ closure (W : Set H), ‖z - R z‖ ^ 2 ≤ (3/4 : ℝ) * ‖C (z - R z)‖ ^ 2) →
      (W : Set H) ⊆ Z →
      ∀ L : H →L[ℝ] C(↥K, ℝ),
      (∀ z ∈ G, ∀ u : E → ℝ, ContDiff ℝ 2 u → (⇑z =ᵐ[μ] jet (grad u)) →
        ∀ x : ↥K, L z x = P u x.val) →
      ∃ (J : H →L[ℝ] Lp E 6 μ) (M : Y₀ →L[ℝ] H →L[ℝ] H)
        (S₀ : Submodule ℝ Y₀) (P₀ : Y₀ →L[ℝ] Y₀ →L[ℝ] Y₀),
        (∀ z ∈ closure Z, ⇑(J z) =ᵐ[μ] fun p => z p 0) ∧
      (∀ (u : X) (z w : H), ⇑(M (u,z) w) =ᵐ[μ] fun p =>
        ext u p • w p + cross (J z p) (J w p)) ∧
        (∀ w, M e₀ w = w) ∧ (S₀ : Set Y₀) = T ∧ e₀ ∈ S₀ ∧
        (∀ q r, P₀ q r = (q.1 * r.1, M q r.2 + M r q.2)) ∧
        (∀ q ∈ S₀, ∀ r ∈ S₀, P₀ q r ∈ S₀) ∧
        (∀ q ∈ S₀, q.2 ∈ closure Z ∧ ∀ w ∈ closure Z, M q w ∈ closure Z) ∧
      let Q₀ := Quaternion ℝ
      let cay := fun (z : Q₀) =>
        let h := (1 + Quaternion.normSq z / 4)⁻¹
        ((↑(2 * h - 1) : Q₀) + h • z)
      let pot := fun (x : Fin 3 → H) (p : ↥K) =>
        (⟨0, L (R (x 0)) p, L (R (x 1)) p, L (R (x 2)) p⟩ : Q₀)
      let read := fun (q : Fin 4 → Y₀) (p : ↥K) =>
        (⟨(q 0).1 p, (q 1).1 p, (q 2).1 p, (q 3).1 p⟩ : Q₀)
      (∀ τ : Q₀, Quaternion.normSq τ = 1 →
        ∀ z, cay (star τ * z * τ) = star τ * cay z * τ) ∧
      let a₀ := Fin.cases (motive := fun _ : Fin 4 => Y₀) e₀ (fun _ => 0)
      ∃ g : (Fin 3 → H) → Fin 4 → Y₀, g 0 = a₀ ∧ ContDiffAt ℝ 1 g 0 ∧
        (∀ x, fderiv ℝ g 0 x = Fin.cases (motive := fun _ : Fin 4 => Y₀) 0
          (fun i => (L (R (x i)), R (x i)))) ∧
        ∀ᶠ x in 𝓝 (0 : Fin 3 → H), (∀ j, g x j ∈ S₀) ∧
          (∀ p : ↥K, (∑ j, (g x j).1 p ^ 2) = 1) ∧
          (∀ p : ↥K, read (g x) p = cay (pot x p)) := by
  intro E e V jet B μ H d grad Y sk Z A K P X S Y₀ e₀ T ext cross W G R C
    hDense hGW hGA hRange hRR hCurl hEstimate hW L hL
  let : CompactSpace (↥K) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨m, _hmBound, _hmMean, _hmConst, hT, I₀, _hIBound, hI₀, _hInverse, _hUnique⟩ :=
    the_derivative_of_the_closed_mean_zero_graph_is_the_actual_gradient_projection_space_with_a_linear_inverse
      W G R C hDense hGW hGA hRange hRR hCurl hEstimate L hL
  obtain ⟨J, _c, M, _hc, hJ, hAe, _hBound, hConst, _hSmoothAct,
      he₀, hleft, hcomm, _hSmoothClose, hclosed⟩ :=
    the_actual_leibniz_operator_gives_the_same_closed_product_and_the_first_jet_module W hW hDense
  let mul := fun (q r : Y₀) => (q.1 * r.1, M q r.2 + M r q.2)
  have hmul : ∀ q ∈ T, ∀ r ∈ T, mul q r ∈ T := fun q hq r hr =>
    ((hclosed q hq).2.2 r hr).1
  have hassoc : ∀ q ∈ T, ∀ r ∈ T, ∀ s ∈ T, mul (mul q r) s = mul q (mul r s) :=
    fun q hq r hr => ((hclosed q hq).2.2 r hr).2.2
  have hTclosed : IsClosed T := isClosed_closure
  have heT : e₀ ∈ T := subset_closure he₀
  obtain ⟨S₀, P₀, hST, hP, hPleft, hPmul, hPcomm, hPassoc, _hlift⟩ :=
    the_actual_graph_is_a_closed_algebra_and_each_unit_chart_lifts_with_zero_real_and_exact_imaginary_derivative
      (↥K) H T L R m I₀ M hTclosed hT hI₀ heT hleft hcomm hmul hassoc
  have hmem (q : Y₀) : q ∈ S₀ ↔ q ∈ T := by
    change q ∈ (S₀ : Set Y₀) ↔ _
    rw [hST]
  have hSclosed : IsClosed (S₀ : Set Y₀) := by
    rw [hST]
    exact hTclosed
  have heS : e₀ ∈ S₀ := (hmem e₀).2 heT
  have hMe (w : H) : M e₀ w = w := by
    change M (ContinuousMap.const (↥K) 1, 0) w = w
    rw [hConst, one_smul]
  have hfirst (q r : Y₀) : (P₀ q r).1 = q.1 * r.1 := congrArg Prod.fst (hP q r)
  have hI (z : H) : I₀ z = (L (R z), R z) ∧ I₀ z ∈ S₀ :=
    ⟨(hI₀ z).1, (hmem (I₀ z)).2 (hI₀ z).2.1⟩
  have hchart :=
    the_cayley_correction_is_unitary_in_the_full_scalar_graph_with_its_true_three_slot_differential
      Y₀ S₀ e₀ P₀ hSclosed heS hPleft hPmul (fun q _ r _ => hPcomm q r) hPassoc
  refine ⟨J, M, S₀, P₀, hJ, hAe, hMe, hST, heS, hP, hPmul, ?_, ?_⟩
  · intro q hq
    exact ⟨(hclosed q ((hmem q).1 hq)).1, (hclosed q ((hmem q).1 hq)).2.1⟩
  · exact the_cayley_gauge_on_the_normalized_graph_has_exact_values_derivative_and_unit_conjugation
      (↥K) H S₀ L R I₀ P₀ hfirst hI hchart

end KnotHolonomy.ProofExecution20261113.TheActualMeanZeroGaugeCorrectionHasTheSameValueUnderQuaternionConjugation
