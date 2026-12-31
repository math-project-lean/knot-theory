import KnotHolonomy.ProofExecution20261113.BothQuaternionActionsLiftThroughTheSameContinuousBilinearMapAndEveryAlmostLinearReading
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import Mathlib.Analysis.Quaternion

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
open KnotHolonomy.ProofExecution20261113.BothQuaternionActionsLiftThroughTheSameContinuousBilinearMapAndEveryAlmostLinearReading

namespace KnotHolonomy.ProofExecution20261113.TheTwoActualQuaternionProductsReadAllFourFirstJetSlotsWithTheirOrderedDerivatives

universe u

theorem left_and_right_multiplication_read_the_true_quaternion_value_and_all_ordered_derivative_slots :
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
    ∀ (J : H →L[ℝ] Lp E 6 μ) (M : Y₀ →L[ℝ] H →L[ℝ] H),
      (∀ (u : X) (z w : H), ⇑(M (u,z) w) =ᵐ[μ] fun p =>
        ext u p • w p + cross (J z p) (J w p)) →
      ∃ L R : (Fin 4 → Y₀) →L[ℝ] (Fin 4 → H) →L[ℝ] (Fin 4 → H),
        (∀ x y k, L x y k = ∑ i, ∑ j, c k i j • M (x i) (y j)) ∧
        (∀ x y k, R x y k = ∑ i, ∑ j, c k j i • M (x i) (y j)) ∧
        (∀ e : Y₀, (∀ w, M e w = w) → ∀ y, L (Pi.single 0 e) y = y ∧ R (Pi.single 0 e) y = y) ∧
        (∀ (S : Submodule ℝ H) x y, (∀ i j, M (x i) (y j) ∈ S) →
          ∀ k, L x y k ∈ S ∧ R x y k ∈ S) ∧
        ∀ (x : Fin 4 → Y₀) (y : Fin 4 → H),
          (∀ k, ⇑(J (x k).2) =ᵐ[μ] fun p => (x k).2 p 0) →
          (∀ k, ⇑(J (y k)) =ᵐ[μ] fun p => y k p 0) →
          ∀ᵐ p ∂μ, ∀ j : Fin 3,
            slot (L x y) p 0 j = val x p * slot y p 0 j ∧
            slot (R x y) p 0 j = slot y p 0 j * val x p ∧
            ∀ i : Fin 3,
              slot (L x y) p i.succ j =
                val x p * slot y p i.succ j + dx x p i * slot y p 0 j ∧
              slot (R x y) p i.succ j =
                slot y p i.succ j * val x p + slot y p 0 j * dx x p i := by

  intro E V B μ H K X ext cross Q₀ quat read basis c Y₀ val slot dx J M hM
  obtain ⟨L, R, hL, hR, hUnit, hClosed, hRead⟩ :=
    the_ordered_hamilton_products_lift_bilinearly_and_each_two_term_almost_linear_reading_is_exact
      Y₀ H M
  refine ⟨L, R, hL, hR, hUnit, hClosed, ?_⟩
  intro x y hx hy

  let θ := fun (i : Fin 4) (j : Fin 3) (w : H) (p : E) => w p i j
  have hAdd (i : Fin 4) (j : Fin 3) (v w : H) :
      ∀ᵐ p ∂μ, θ i j (v + w) p = θ i j v p + θ i j w p := by
    filter_upwards [Lp.coeFn_add v w] with p hp
    change (v + w) p = v p + w p at hp
    exact congrArg (fun z : V => z i j) hp
  have hSMul (i : Fin 4) (j : Fin 3) (r : ℝ) (w : H) :
      ∀ᵐ p ∂μ, θ i j (r • w) p = r * θ i j w p := by
    filter_upwards [Lp.coeFn_smul r w] with p hp
    change (r • w) p = r • w p at hp
    exact congrArg (fun z : V => z i j) hp

  have hJet (a b : Fin 4) : ∀ᵐ p ∂μ,
      M (x a) (y b) p = ext (x a).1 p • y b p + cross ((x a).2 p 0) (y b p 0) := by
    filter_upwards [hM (x a).1 (x a).2 (y b), hx a, hy b] with p hm hu hv
    change M (x a) (y b) p = ext (x a).1 p • y b p +
      cross (J (x a).2 p) (J (y b) p) at hm
    change J (x a).2 p = (x a).2 p 0 at hu
    change J (y b) p = y b p 0 at hv
    rw [hm, hu, hv]

  let A : E → Fin 4 → ℝ := fun p a => ext (x a).1 p
  let W : Fin 4 → Fin 3 → E → Fin 4 → ℝ := fun i j p b => y b p i j
  let D : Fin 3 → E → Fin 4 → ℝ := fun i p a => (x a).2 p 0 i
  let Z : E → Fin 4 → ℝ := fun _ _ => 0

  have hValue (j : Fin 3) : ∀ᵐ p ∂μ,
      slot (L x y) p 0 j = val x p * slot y p 0 j ∧
      slot (R x y) p 0 j = slot y p 0 j * val x p := by
    have hPair (a b : Fin 4) : ∀ᵐ p ∂μ,
        θ 0 j (M (x a) (y b)) p = A p a * W 0 j p b + Z p a * Z p b := by
      filter_upwards [hJet a b] with p hp
      calc
        θ 0 j (M (x a) (y b)) p =
            (ext (x a).1 p • y b p + cross ((x a).2 p 0) (y b p 0)) 0 j :=
          congrArg (fun z : V => z 0 j) hp
        _ = A p a * W 0 j p b + Z p a * Z p b := by
          change A p a * W 0 j p b + 0 = A p a * W 0 j p b + Z p a * Z p b
          rw [show Z p a = 0 from rfl, zero_mul]
    have h := hRead E (ae μ) (θ 0 j) (hAdd 0 j) (hSMul 0 j) x y A (W 0 j) Z Z hPair
    change ∀ᵐ p ∂μ,
      slot (L x y) p 0 j = val x p * slot y p 0 j + quat (Z p) * quat (Z p) ∧
      slot (R x y) p 0 j = slot y p 0 j * val x p + quat (Z p) * quat (Z p) at h
    have hz (p : E) : quat (Z p) = (0 : Q₀) := rfl
    simpa only [hz, mul_zero, add_zero] using h

  have hDerivative (i j : Fin 3) : ∀ᵐ p ∂μ,
      slot (L x y) p i.succ j = val x p * slot y p i.succ j + dx x p i * slot y p 0 j ∧
      slot (R x y) p i.succ j = slot y p i.succ j * val x p + slot y p 0 j * dx x p i := by
    have hPair (a b : Fin 4) : ∀ᵐ p ∂μ,
        θ i.succ j (M (x a) (y b)) p = A p a * W i.succ j p b + D i p a * W 0 j p b := by
      filter_upwards [hJet a b] with p hp
      exact congrArg (fun z : V => z i.succ j) hp
    exact hRead E (ae μ) (θ i.succ j) (hAdd i.succ j) (hSMul i.succ j)
      x y A (W i.succ j) (D i) (W 0 j) hPair

  have hAllValues := eventually_all.mpr hValue
  have hAllDerivatives := eventually_all.mpr fun j =>
    eventually_all.mpr fun i => hDerivative i j
  filter_upwards [hAllValues, hAllDerivatives] with p hv hd j
  exact ⟨(hv j).1, (hv j).2, hd j⟩

end KnotHolonomy.ProofExecution20261113.TheTwoActualQuaternionProductsReadAllFourFirstJetSlotsWithTheirOrderedDerivatives
