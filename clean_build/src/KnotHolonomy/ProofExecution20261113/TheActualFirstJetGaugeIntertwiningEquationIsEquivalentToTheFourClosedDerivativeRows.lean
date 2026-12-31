import KnotHolonomy.ProofExecution20261113.OneBoundedFourByFourCoefficientOperatorEncodesTheTrueQuaternionGaugeEquation
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import Mathlib.Analysis.Quaternion
import KnotHolonomy.ProofExecution20261113.BothQuaternionActionsLiftThroughTheSameContinuousBilinearMapAndEveryAlmostLinearReading
import KnotHolonomy.ProofExecution20261113.TheTwoActualQuaternionProductsReadAllFourFirstJetSlotsWithTheirOrderedDerivatives
import KnotHolonomy.ProofExecution20261113.TheFreeFirstJetClosureHasTheActualInteriorWeakDerivativesAndAFaithfulValueSlot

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
open KnotHolonomy.ProofExecution20261113.OneBoundedFourByFourCoefficientOperatorEncodesTheTrueQuaternionGaugeEquation
open KnotHolonomy.ProofExecution20261113.BothQuaternionActionsLiftThroughTheSameContinuousBilinearMapAndEveryAlmostLinearReading
open KnotHolonomy.ProofExecution20261113.TheTwoActualQuaternionProductsReadAllFourFirstJetSlotsWithTheirOrderedDerivatives
open KnotHolonomy.ProofExecution20261113.TheFreeFirstJetClosureHasTheActualInteriorWeakDerivativesAndAFaithfulValueSlot

namespace KnotHolonomy.ProofExecution20261113.TheActualFirstJetGaugeIntertwiningEquationIsEquivalentToTheFourClosedDerivativeRows

universe u

theorem the_free_closed_first_jet_gauge_equation_has_the_same_continuous_linear_coefficient_rows :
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
    let Q₀ := Quaternion ℝ
    let quat := fun (v : Fin 4 → ℝ) => (⟨v 0, v 1, v 2, v 3⟩ : Q₀)
    let read := fun (q : Q₀) => ![q.re, q.imI, q.imJ, q.imK]
    let basis := fun (i : Fin 4) => quat (Pi.single i 1)
    let c := fun (k i j : Fin 4) => read (basis i * basis j) k
    let Y₀ := X × H
    let val := fun (x : Fin 4 → Y₀) (p : E) => quat (fun i => ext (x i).1 p)
    let slot := fun (w : Fin 4 → H) (p : E) (i : Fin 4) (j : Fin 3) =>
      quat (fun k => w k p i j)
    let dx := fun (x : Fin 4 → Y₀) (p : E) (i : Fin 3) =>
      slot (fun k => (x k).2) p 0 i
    let inj := fun (a : Fin 3 → H) =>
      Fin.cases (motive := fun _ : Fin 4 => H) 0 a
    let A := fun (a : Fin 3 → H) (p : E) (i : Fin 4) (j : Fin 3) =>
      (⟨0, a 0 p i j, a 1 p i j, a 2 p i j⟩ : Q₀)
    let Z := {z : H | ∃ b : E → E, ContDiff ℝ 1 b ∧ (⇑z =ᵐ[μ] jet b)}
    ∀ (T : Set Y₀) (W : Submodule ℝ H) (M : Y₀ →L[ℝ] H →L[ℝ] H),
      (∀ q ∈ T, q.2 ∈ W) → (∀ q ∈ T, ∀ w ∈ W, M q w ∈ W) →
      (W : Set H) ⊆ closure Z →
      ∀ J : H →L[ℝ] Lp E 6 μ, (∀ z ∈ W, ⇑(J z) =ᵐ[μ] fun p => z p 0) →
      (∀ (u : X) (z w : H), ⇑(M (u,z) w) =ᵐ[μ] fun p =>
        ext u p • w p + cross (J z p) (J w p)) →
      ∃ D : (Fin 3 → H) × (Fin 3 → H) →L[ℝ] (Fin 4 → Fin 4 → H),
        (∀ a b k i, D (a,b) k i =
          (∑ j, c k i j • inj a j) - (∑ j, c k j i • inj b j)) ∧
        (∀ a b k i, ‖D (a,b) k i‖ ≤ ‖D‖ * max ‖a‖ ‖b‖) ∧
        ∀ a b : Fin 3 → H, (∀ j, a j ∈ W) → (∀ j, b j ∈ W) →
          (∀ k i, D (a,b) k i ∈ W) ∧
          ∀ x : Fin 4 → Y₀, (∀ k, x k ∈ T) →
            ((∀ᵐ p ∂μ, ∀ j : Fin 3, dx x p j =
                val x p * A a p 0 j - A b p 0 j * val x p) ↔
              ∀ k, (x k).2 = ∑ i, M (x i) (D (a,b) k i)) := by
  intro E e V jet B μ H K X ext cross Q₀ quat read basis c Y₀ val slot dx inj A Z T W M hderiv hmul hClosure J hJ hlocal
  have hFaith (z : H) (hz : z ∈ W) (w : H) (hw : w ∈ W)
      (h : ∀ᵐ p ∂μ, z p 0 = w p 0) : z = w := by
    exact ((the_true_compactly_supported_weak_derivative_recovers_every_free_first_jet_from_its_value
      z (hClosure hz) w (hClosure hw)).2).2 h
  obtain ⟨L, R, hL, hR, _, _, hProducts⟩ :=
    left_and_right_multiplication_read_the_true_quaternion_value_and_all_ordered_derivative_slots
      J M hlocal
  refine one_fixed_coefficient_operator_on_pairs_of_connections_recovers_all_four_gauge_derivative_rows
    T W M hderiv hmul hFaith L R hL hR ?_
  intro x y hx hy
  filter_upwards [hProducts x y (fun k => hJ _ (hderiv _ (hx k))) (fun k => hJ _ (hy k))]
    with p hp j
  exact ⟨(hp j).1, (hp j).2.1⟩

end KnotHolonomy.ProofExecution20261113.TheActualFirstJetGaugeIntertwiningEquationIsEquivalentToTheFourClosedDerivativeRows
