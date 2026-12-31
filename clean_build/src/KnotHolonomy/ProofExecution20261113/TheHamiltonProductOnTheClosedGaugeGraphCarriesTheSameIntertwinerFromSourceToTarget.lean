import KnotHolonomy.ProofExecution20261113.MultiplyingFourClosedScalarJetsComposesUnitGaugesAndTheirWeakIntertwiningEquations
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import Mathlib.Analysis.Quaternion
import KnotHolonomy.ProofExecution20261113.BothQuaternionActionsLiftThroughTheSameContinuousBilinearMapAndEveryAlmostLinearReading
import KnotHolonomy.ProofExecution20261113.TheTwoActualQuaternionProductsReadAllFourFirstJetSlotsWithTheirOrderedDerivatives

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
open KnotHolonomy.ProofExecution20261113.MultiplyingFourClosedScalarJetsComposesUnitGaugesAndTheirWeakIntertwiningEquations
open KnotHolonomy.ProofExecution20261113.BothQuaternionActionsLiftThroughTheSameContinuousBilinearMapAndEveryAlmostLinearReading
open KnotHolonomy.ProofExecution20261113.TheTwoActualQuaternionProductsReadAllFourFirstJetSlotsWithTheirOrderedDerivatives

namespace KnotHolonomy.ProofExecution20261113.TheHamiltonProductOnTheClosedGaugeGraphCarriesTheSameIntertwinerFromSourceToTarget

universe u

theorem the_scalar_graph_product_defines_the_actual_continuous_composition_with_weak_leibniz_and_intertwining :
  let E := EuclideanSpace ℝ (Fin 3)
    let V := PiLp 2 (fun _ : Fin 4 => E)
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
    let A := fun (a : Fin 3 → H) (p : E) (i : Fin 4) (j : Fin 3) =>
      (⟨0, a 0 p i j, a 1 p i j, a 2 p i j⟩ : Q₀)
    ∀ (S₀ : Submodule ℝ Y₀) (M : Y₀ →L[ℝ] H →L[ℝ] H)
      (P₀ : Y₀ →L[ℝ] Y₀ →L[ℝ] Y₀),
      (∀ q r, P₀ q r = (q.1 * r.1, M q r.2 + M r q.2)) →
      (∀ q ∈ S₀, ∀ r ∈ S₀, P₀ q r ∈ S₀) →
      ∀ J : H →L[ℝ] Lp E 6 μ, (∀ q ∈ S₀, ⇑(J q.2) =ᵐ[μ] fun p => q.2 p 0) →
      (∀ (u : X) (z w : H), ⇑(M (u,z) w) =ᵐ[μ] fun p =>
        ext u p • w p + cross (J z p) (J w p)) →
      ∃ G : (Fin 4 → Y₀) →L[ℝ] (Fin 4 → Y₀) →L[ℝ] (Fin 4 → Y₀),
      (∀ x y k, G x y k = ∑ i, ∑ j, c k i j • P₀ (x i) (y j)) ∧
      (∀ x y p, val (G x y) p = val x p * val y p) ∧
      let unit := fun (x : Fin 4 → Y₀) => (∀ k, x k ∈ S₀) ∧
        (∀ p : ↥K, Quaternion.normSq (val x p.val) = 1)
      let fit := fun (x : Fin 4 → Y₀) (a b : Fin 3 → H) =>
        ∀ᵐ p ∂μ, ∀ j : Fin 3, dx x p j = val x p * A a p 0 j - A b p 0 j * val x p
      (∀ (x y : Fin 4 → Y₀), (∀ k, x k ∈ S₀) → (∀ k, y k ∈ S₀) →
        (∀ k, G x y k ∈ S₀) ∧
        (∀ᵐ p ∂μ, ∀ i : Fin 3, dx (G x y) p i =
          val x p * dx y p i + dx x p i * val y p)) ∧
      (∀ x y, unit x → unit y → unit (G x y)) ∧
      ∀ (x y : Fin 4 → Y₀) (a b d : Fin 3 → H),
        unit x → unit y → fit x b d → fit y a b → fit (G x y) a d := by
  intro E V B μ H K X ext cross Q₀ quat read basis c Y₀ val slot dx A
    S₀ M P₀ hP₀ hPClosed J hJ hM
  obtain ⟨G, _, hG, _, _, _, hReadG⟩ :=
    the_ordered_hamilton_products_lift_bilinearly_and_each_two_term_almost_linear_reading_is_exact
      Y₀ Y₀ P₀
  obtain ⟨L, R, hL, hR, _, _, hReadLR⟩ :=
    left_and_right_multiplication_read_the_true_quaternion_value_and_all_ordered_derivative_slots
      J M hM

  have hVal (x y : Fin 4 → Y₀) (p : E) : val (G x y) p = val x p * val y p := by
    let θ := fun (q : Y₀) (t : E) => ext q.1 t
    have hAdd (q r : Y₀) :
        ∀ᶠ t in (pure p : Filter E), θ (q + r) t = θ q t + θ r t := by
      change θ (q + r) p = θ q p + θ r p
      by_cases hp : p ∈ K
      · simp only [θ, ext, dite_eq_left hp]
        rfl
      · simp [θ, ext, hp]
    have hSmul (s : ℝ) (q : Y₀) :
        ∀ᶠ t in (pure p : Filter E), θ (s • q) t = s * θ q t := by
      change θ (s • q) p = s * θ q p
      by_cases hp : p ∈ K
      · simp only [θ, ext, dite_eq_left hp]
        rfl
      · simp [θ, ext, hp]
    let a := fun (t : E) (i : Fin 4) => θ (x i) t
    let b := fun (t : E) (j : Fin 4) => θ (y j) t
    let z := fun (_ : E) (_ : Fin 4) => (0 : ℝ)
    have hEval (i j : Fin 4) :
        ∀ᶠ t in (pure p : Filter E), θ (P₀ (x i) (y j)) t =
          a t i * b t j + z t i * z t j := by
      change θ (P₀ (x i) (y j)) p = _
      rw [hP₀]
      by_cases hp : p ∈ K
      · simp only [θ, a, b, z, ext, dite_eq_left hp, zero_mul, add_zero]
        rfl
      · simp [θ, a, b, z, ext, hp]
    have hPoint := hReadG E (pure p : Filter E) θ hAdd hSmul x y a b z z hEval
    change _ ∧ _ at hPoint
    have hZero : quat (z p) = 0 := rfl
    calc
      val (G x y) p = quat (a p) * quat (b p) + quat (z p) * quat (z p) := hPoint.1
      _ = quat (a p) * quat (b p) := by
        rw [hZero, zero_mul, add_zero]

  have hSlot (x y : Fin 4 → Y₀) (hx : ∀ k, x k ∈ S₀) (hy : ∀ k, y k ∈ S₀) :
      ∀ᵐ p ∂μ, ∀ i : Fin 3,
        slot (L x (fun k => (y k).2)) p 0 i = val x p * dx y p i ∧
        slot (R x (fun k => (y k).2)) p 0 i = dx y p i * val x p := by
    filter_upwards [hReadLR x (fun k => (y k).2)
      (fun k => hJ (x k) (hx k)) (fun k => hJ (y k) (hy k))] with p hp
    intro i
    exact ⟨(hp i).1, (hp i).2.1⟩

  refine ⟨G, hG, hVal, ?_⟩
  exact the_ordered_gauge_product_preserves_the_closed_unit_graph_and_composes_the_weak_equations
    S₀ M P₀ hP₀ hPClosed G L R hG hVal hL hR hSlot

end KnotHolonomy.ProofExecution20261113.TheHamiltonProductOnTheClosedGaugeGraphCarriesTheSameIntertwinerFromSourceToTarget
