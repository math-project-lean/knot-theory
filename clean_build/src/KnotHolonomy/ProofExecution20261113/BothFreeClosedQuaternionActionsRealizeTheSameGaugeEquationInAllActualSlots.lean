import KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOfTheBilateralFrameChangeHasItsFullInverseDerivativeAndExactOrder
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
open KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOfTheBilateralFrameChangeHasItsFullInverseDerivativeAndExactOrder
open KnotHolonomy.ProofExecution20261113.BothQuaternionActionsLiftThroughTheSameContinuousBilinearMapAndEveryAlmostLinearReading
open KnotHolonomy.ProofExecution20261113.TheTwoActualQuaternionProductsReadAllFourFirstJetSlotsWithTheirOrderedDerivatives

namespace KnotHolonomy.ProofExecution20261113.BothFreeClosedQuaternionActionsRealizeTheSameGaugeEquationInAllActualSlots

universe u

theorem the_two_canonical_hamilton_lifts_carry_the_free_closed_gauge_rows_with_their_true_ordered_derivatives :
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
    let adj := fun (x : Fin 4 → Y₀) (k : Fin 4) => if k = 0 then x k else -x k
    let d := fun (x : Fin 4 → Y₀) (k : Fin 4) => (x k).2
    ∀ (T : Set Y₀) (W : Submodule ℝ H), (∀ q ∈ T, -q ∈ T ∧ q.2 ∈ W) →
      ∀ (J : H →L[ℝ] Lp E 6 μ) (M : Y₀ →L[ℝ] H →L[ℝ] H),
        (∀ z ∈ W, ⇑(J z) =ᵐ[μ] fun p => z p 0) →
        (∀ q ∈ T, ∀ z ∈ W, M q z ∈ W) →
      (∀ (u : X) (z w : H), ⇑(M (u,z) w) =ᵐ[μ] fun p =>
        ext u p • w p + cross (J z p) (J w p)) →
      ∃ L R : (Fin 4 → Y₀) →L[ℝ] (Fin 4 → H) →L[ℝ] (Fin 4 → H),
        (∀ x y k, L x y k = ∑ i, ∑ j, c k i j • M (x i) (y j)) ∧
        (∀ x y k, R x y k = ∑ i, ∑ j, c k j i • M (x i) (y j)) ∧
        (∀ e : Y₀, (∀ w, M e w = w) → ∀ y, L (Pi.single 0 e) y = y ∧ R (Pi.single 0 e) y = y) ∧
      (∀ (x : Fin 4 → Y₀) (y : Fin 4 → H),
        (∀ k, x k ∈ T) → (∀ k, y k ∈ W) →
        (∀ k, L x y k ∈ W ∧ R x y k ∈ W) ∧
          ∀ᵐ p ∂μ, ∀ j : Fin 3,
            slot (L x y) p 0 j = val x p * slot y p 0 j ∧
            slot (R x y) p 0 j = slot y p 0 j * val x p ∧
            ∀ i : Fin 3,
              slot (L x y) p i.succ j =
                val x p * slot y p i.succ j + dx x p i * slot y p 0 j ∧
              slot (R x y) p i.succ j =
                slot y p i.succ j * val x p + slot y p 0 j * dx x p i) ∧
      let act₁ := fun (x : Fin 4 → Y₀) (y : Fin 4 → H) => R (adj x) (L x y - d x)
      ∀ (x : Fin 4 → Y₀) (y : Fin 4 → H), (∀ k, x k ∈ T) → (∀ k, y k ∈ W) →
        (∀ k, act₁ x y k ∈ W) ∧
        ∀ᵐ p ∂μ, ∀ j : Fin 3,
          slot (act₁ x y) p 0 j =
            (val x p * slot y p 0 j - dx x p j) * star (val x p) ∧
          ∀ i : Fin 3, slot (act₁ x y) p i.succ j =
            (dx x p i * slot y p 0 j + val x p * slot y p i.succ j -
              slot (d x) p i.succ j) * star (val x p) +
            (val x p * slot y p 0 j - dx x p j) * star (dx x p i) := by
  intro E V B μ H K X extension cross Q₀ quat read basis c Y₀ val slot dx adj d T W hT J M hJ hMW hM
  obtain ⟨L, R, hL, hR, hunit, hclosed, hslots⟩ :=
    left_and_right_multiplication_read_the_true_quaternion_value_and_all_ordered_derivative_slots
      J M hM
  have hLR (x : Fin 4 → Y₀) (y : Fin 4 → H)
      (hx : ∀ k, x k ∈ T) (hy : ∀ k, y k ∈ W) :=
    And.intro
      (hclosed W x y (fun i j => hMW (x i) (hx i) (y j) (hy j)))
      (hslots x y (fun k => hJ (x k).2 (hT (x k) (hx k)).2)
        (fun k => hJ (y k) (hy k)))
  refine ⟨L, R, hL, hR, hunit, hLR, ?_⟩
  exact the_closed_bilateral_action_has_the_actual_zeroth_slot_and_the_full_inverse_product_derivative
    T W hT L R hLR

end KnotHolonomy.ProofExecution20261113.BothFreeClosedQuaternionActionsRealizeTheSameGaugeEquationInAllActualSlots
