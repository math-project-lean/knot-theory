import KnotHolonomy.ProofExecution20261113.TheClosedSecondJetProductActsAssociativelyOnEveryActualFreeFirstJet
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.ActualContinuousValuesAndSixthPowerGradientSlotsGiveAFirstJetMultiplier
import KnotHolonomy.ProofExecution20261113.TheRepresentedSixNormBoundGivesTheCanonicalLinearReadingOnTheWholeJetClosure
import KnotHolonomy.ProofExecution20261113.TheCompactReflectionAndSharpThreeDimensionalExponentControlFirstJetsWithoutBoundaryData
import KnotHolonomy.ProofExecution20261113.AFirstOrderTwoSampleReflectionProducesACompactExtensionOnTheTrueThreeBall
import KnotHolonomy.ProofExecution20261113.TheTwoRadialReflectionsControlActualThreeBallVolumeAndRemainInsideTheBall
import KnotHolonomy.ProofExecution20261113.TheActualReflectedCollarCarriesTheFullInteriorEnergyWithBoundedDistortion
import KnotHolonomy.ProofExecution20261113.TheReflectedExtensionBoundsItsEntireDerivativeEnergyByTheInteriorFirstJet
import KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOnEveryThreeBallHasTheExactHilbertNormAndFaithfulValue
import KnotHolonomy.ProofExecution20261113.TheTrueUnitBallJetsGiveTheCriticalSixthPowerEstimateForEverySmoothDifference
import KnotHolonomy.ProofExecution20261113.OnTheUnitBallEverySmoothJetSubspaceHasItsTrueSixthPowerLimitReading
import KnotHolonomy.ProofExecution20261113.TheScalarGaugeActionMultipliesTheOriginalFirstJetWithItsTrueLeibnizRule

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
open KnotHolonomy.ProofExecution20261113.TheClosedSecondJetProductActsAssociativelyOnEveryActualFreeFirstJet
open KnotHolonomy.ProofExecution20261113.ActualContinuousValuesAndSixthPowerGradientSlotsGiveAFirstJetMultiplier
open KnotHolonomy.ProofExecution20261113.TheRepresentedSixNormBoundGivesTheCanonicalLinearReadingOnTheWholeJetClosure
open KnotHolonomy.ProofExecution20261113.TheCompactReflectionAndSharpThreeDimensionalExponentControlFirstJetsWithoutBoundaryData
open KnotHolonomy.ProofExecution20261113.AFirstOrderTwoSampleReflectionProducesACompactExtensionOnTheTrueThreeBall
open KnotHolonomy.ProofExecution20261113.TheTwoRadialReflectionsControlActualThreeBallVolumeAndRemainInsideTheBall
open KnotHolonomy.ProofExecution20261113.TheActualReflectedCollarCarriesTheFullInteriorEnergyWithBoundedDistortion
open KnotHolonomy.ProofExecution20261113.TheReflectedExtensionBoundsItsEntireDerivativeEnergyByTheInteriorFirstJet
open KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOnEveryThreeBallHasTheExactHilbertNormAndFaithfulValue
open KnotHolonomy.ProofExecution20261113.TheTrueUnitBallJetsGiveTheCriticalSixthPowerEstimateForEverySmoothDifference
open KnotHolonomy.ProofExecution20261113.OnTheUnitBallEverySmoothJetSubspaceHasItsTrueSixthPowerLimitReading
open KnotHolonomy.ProofExecution20261113.TheScalarGaugeActionMultipliesTheOriginalFirstJetWithItsTrueLeibnizRule

namespace KnotHolonomy.ProofExecution20261113.TheActualLeibnizActionGivesAUnitalProductAndAModuleOnTheTwoClosedBallSpaces

universe u

theorem the_actual_leibniz_operator_gives_the_same_closed_product_and_the_first_jet_module :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let jet := fun (b : E → E) (p : E) =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (e i))) : V)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let K := Metric.closedBall (0 : E) 1
    let X := C(↥K, ℝ)
    letI : Fact (1 ≤ (6 : ENNReal)) := ⟨by norm_num⟩
    let ext := fun (u : X) (x : E) => if h : x ∈ K then u ⟨x, h⟩ else 0
    let cross := fun (g b : E) => (WithLp.toLp 2
      (Fin.cases (motive := fun _ : Fin 4 => E) 0 (fun i => g i • b)) : V)
    let d := fun (i : Fin 3) (f : E → ℝ) (p : E) => fderiv ℝ f p (e i)
    let grad := fun (f : E → ℝ) (p : E) =>
      (WithLp.toLp 2 (fun i : Fin 3 => d i f p) : E)
    let Z := {z : H | ∃ b : E → E, ContDiff ℝ 1 b ∧ (⇑z =ᵐ[μ] jet b)}
    let S := {q : X × H | ∃ f : E → ℝ, ContDiff ℝ 2 f ∧
      (∀ x : ↥K, q.1 x = f x.val) ∧ (⇑q.2 =ᵐ[μ] jet (grad f))}
    ∀ W : Submodule ℝ H, (W : Set H) ⊆ Z → closure (W : Set H) = closure Z →
      ∃ (J : H →L[ℝ] Lp E 6 μ) (c : ℝ) (M : X × H →L[ℝ] H →L[ℝ] H), 0 < c ∧
      (∀ z ∈ closure Z, ⇑(J z) =ᵐ[μ] fun p => z p 0) ∧
      (∀ (u : X) (z w : H), ⇑(M (u,z) w) =ᵐ[μ] fun p =>
        ext u p • w p + cross (J z p) (J w p)) ∧
      (∀ (u : X) (z w : H), ‖M (u,z) w‖ ≤
        (‖u‖ + c * ‖J z‖ * ‖J‖) * ‖w‖) ∧
      (∀ (a : ℝ) (w : H), M (ContinuousMap.const ↥K a, 0) w = a • w) ∧
      (∀ q ∈ S, ∀ w ∈ Z, ∀ (f : E → ℝ) (b : E → E),
        ContDiff ℝ 2 f → ContDiff ℝ 1 b → (∀ p : ↥K, q.1 p = f p.val) →
        (⇑q.2 =ᵐ[μ] jet (grad f)) → (⇑w =ᵐ[μ] jet b) →
          (⇑(M q w) =ᵐ[μ] jet (fun p => f p • b p))) ∧
      let mul := fun (q r : X × H) => (q.1 * r.1, M q r.2 + M r q.2)
      let one : X × H := (1,0)
      one ∈ S ∧ (∀ q, mul one q = q) ∧ (∀ q r, mul q r = mul r q) ∧
      (∀ q ∈ S, q.2 ∈ Z ∧ (∀ w ∈ Z, M q w ∈ Z) ∧ ∀ r ∈ S, mul q r ∈ S) ∧
      (∀ q ∈ closure S, q.2 ∈ closure Z ∧ (∀ w ∈ closure Z, M q w ∈ closure Z) ∧
        ∀ r ∈ closure S, mul q r ∈ closure S ∧
          (∀ w ∈ closure Z, M (mul q r) w = M q (M r w)) ∧
          (∀ s ∈ closure S, mul (mul q r) s = mul q (mul r s))) := by
  intro E e V jet B μ H K X ext cross d grad Z S W hW hClosure
  obtain ⟨J, c, M, hc, hJ, hM, hBound, hConst, hLeibniz⟩ :=
    the_actual_twice_differentiable_scalar_times_a_free_first_jet_is_realized_by_the_same_leibniz_operator
      W (fun z hz => hW hz)
  have hJZ (z : H) (hz : z ∈ closure Z) : ⇑(J z) =ᵐ[μ] fun p => z p 0 :=
    hJ z (by rw [hClosure]; exact hz)
  have hSmooth (q : X × H) (_hq : q ∈ S) (w : H) (hw : w ∈ Z)
      (f : E → ℝ) (b : E → E) (hf : ContDiff ℝ 2 f) (hb : ContDiff ℝ 1 b)
      (hfVal : ∀ p : ↥K, q.1 p = f p.val) (hfJet : ⇑q.2 =ᵐ[μ] jet (grad f))
      (hbJet : ⇑w =ᵐ[μ] jet b) : ⇑(M q w) =ᵐ[μ] jet (fun p => f p • b p) := by
    have hDerivative : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
    have hCoordinates : ContDiff ℝ 1 (fun p i => fderiv ℝ f p (e i)) :=
      contDiff_pi.2 fun i => hDerivative.clm_apply contDiff_const
    have hToLp : ContDiff ℝ 1 (@WithLp.toLp 2 (Fin 3 → ℝ)) := PiLp.contDiff_toLp
    have hGrad : ContDiff ℝ 1 (grad f) := hToLp.comp hCoordinates
    have hz : q.2 ∈ Z := ⟨grad f, hGrad, hfJet⟩
    have hz' : q.2 ∈ closure (W : Set H) := by
      rw [hClosure]
      exact subset_closure hz
    have hw' : w ∈ closure (W : Set H) := by
      rw [hClosure]
      exact subset_closure hw
    exact (hLeibniz q.1 q.2 w hz' hw' f b hf hb hfVal hfJet hbJet).2.2
  have hUnit (w : H) : M (1, 0) w = w := by
    have hOne : ContinuousMap.const ↥K (1 : ℝ) = (1 : X) := by
      apply ContinuousMap.ext
      intro p
      rfl
    calc
      M (1, 0) w = M (ContinuousMap.const ↥K 1, 0) w :=
        congrArg (fun u : X => M (u, 0) w) hOne.symm
      _ = w := by simpa only [one_smul] using hConst 1 w
  have hAdd (b c : E → E) (hb : ContDiff ℝ 1 b) (hc : ContDiff ℝ 1 c)
      (z w : H) (hz : ⇑z =ᵐ[μ] jet b) (hw : ⇑w =ᵐ[μ] jet c) :
      ⇑(z + w) =ᵐ[μ] jet (fun p => b p + c p) := by
    have hJetAlgebra :=
      (the_actual_first_jet_in_four_slots_has_the_exact_derivative_distance_and_faithful_value
        1 (by norm_num)).2.1 b c hb hc z w hz hw
    simpa only [one_smul] using hJetAlgebra.2.2 1
  exact ⟨J, c, M, hc, hJZ, hM, hBound, hConst, hSmooth,
    the_closed_second_jet_product_and_its_actual_action_are_unital_and_associative
      M hUnit hSmooth hAdd⟩

end KnotHolonomy.ProofExecution20261113.TheActualLeibnizActionGivesAUnitalProductAndAModuleOnTheTwoClosedBallSpaces
