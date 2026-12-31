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

namespace KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOfTheBilateralFrameChangeHasItsFullInverseDerivativeAndExactOrder

universe u

private abbrev JetPoint := EuclideanSpace ℝ (Fin 3)

private abbrev JetVector := PiLp 2 (fun _ : Fin 4 => JetPoint)

private abbrev jetMeasure : Measure JetPoint :=
  (volume : Measure JetPoint).restrict (Metric.ball 0 1)

private abbrev JetLp := Lp JetVector 2 jetMeasure

private abbrev JetClosedBall := Metric.closedBall (0 : JetPoint) 1

private abbrev JetScalar := C(↥JetClosedBall, ℝ)

private abbrev JetInput := JetScalar × JetLp

private def extendValue (u : JetScalar) (p : JetPoint) : ℝ :=
  if hp : p ∈ JetClosedBall then u ⟨p, hp⟩ else 0

private def quaternionOf (v : Fin 4 → ℝ) : Quaternion ℝ :=
  ⟨v 0, v 1, v 2, v 3⟩

private def rowValue (x : Fin 4 → JetInput) (p : JetPoint) : Quaternion ℝ :=
  quaternionOf (fun k => extendValue (x k).1 p)

private def rowSlot (w : Fin 4 → JetLp) (p : JetPoint) (i : Fin 4) (j : Fin 3) :
    Quaternion ℝ :=
  quaternionOf (fun k => w k p i j)

private def rowDerivative (x : Fin 4 → JetInput) (p : JetPoint) (j : Fin 3) :
    Quaternion ℝ :=
  rowSlot (fun k => (x k).2) p 0 j

private def adjointRow (x : Fin 4 → JetInput) (k : Fin 4) : JetInput :=
  if k = 0 then x k else -x k

private theorem extendValue_neg (u : JetScalar) (p : JetPoint) :
    extendValue (-u) p = -extendValue u p := by
  by_cases hp : p ∈ JetClosedBall
  · simp only [extendValue, dite_eq_left hp]
    rfl
  · simp only [extendValue, dite_eq_right hp, neg_zero]

private theorem adjointRow_mem (T : Set JetInput)
    (hneg : ∀ q ∈ T, -q ∈ T) (x : Fin 4 → JetInput)
    (hx : ∀ k, x k ∈ T) (k : Fin 4) :
    adjointRow x k ∈ T := by
  by_cases hk : k = 0
  · simpa only [adjointRow, ite_eq_left hk] using hx k
  · simpa only [adjointRow, ite_eq_right hk] using hneg (x k) (hx k)

private theorem rowValue_adjoint (x : Fin 4 → JetInput) (p : JetPoint) :
    rowValue (adjointRow x) p = star (rowValue x p) := by
  have himaginary (k : Fin 4) (hk : k ≠ 0) :
      extendValue (adjointRow x k).1 p = -extendValue (x k).1 p := by
    rw [adjointRow, ite_eq_right hk]
    exact extendValue_neg (x k).1 p
  apply Quaternion.ext
  · rw [Quaternion.re_star]
    change extendValue (adjointRow x 0).1 p = extendValue (x 0).1 p
    rw [adjointRow, ite_eq_left (show (0 : Fin 4) = 0 from rfl)]
  · rw [Quaternion.imI_star]
    exact himaginary 1 (by decide)
  · rw [Quaternion.imJ_star]
    exact himaginary 2 (by decide)
  · rw [Quaternion.imK_star]
    exact himaginary 3 (by decide)

private theorem rowDerivative_adjoint (x : Fin 4 → JetInput) :
    ∀ᵐ p ∂jetMeasure, ∀ j : Fin 3,
      rowDerivative (adjointRow x) p j = star (rowDerivative x p j) := by
  -- Choose common representatives for the three negated jet coordinates.
  have hneg : ∀ᵐ p ∂jetMeasure, ∀ k : Fin 4,
      (-(x k).2 : JetLp) p = -(x k).2 p :=
    ae_all_iff.mpr (fun k => Lp.coeFn_neg (x k).2)
  filter_upwards [hneg] with p hp j
  have himaginary (k : Fin 4) (hk : k ≠ 0) :
      (adjointRow x k).2 p 0 j = -(x k).2 p 0 j := by
    rw [adjointRow, ite_eq_right hk]
    change (-(x k).2 : JetLp) p 0 j = -(x k).2 p 0 j
    simp only [hp k, PiLp.neg_apply]
  apply Quaternion.ext
  · rw [Quaternion.re_star]
    change (adjointRow x 0).2 p 0 j = (x 0).2 p 0 j
    rw [adjointRow, ite_eq_left (show (0 : Fin 4) = 0 from rfl)]
  · rw [Quaternion.imI_star]
    exact himaginary 1 (by decide)
  · rw [Quaternion.imJ_star]
    exact himaginary 2 (by decide)
  · rw [Quaternion.imK_star]
    exact himaginary 3 (by decide)

private theorem rowSlot_sub (w z : Fin 4 → JetLp) :
    ∀ᵐ p ∂jetMeasure, ∀ (i : Fin 4) (j : Fin 3),
      rowSlot (w - z) p i j = rowSlot w p i j - rowSlot z p i j := by
  have hsub : ∀ᵐ p ∂jetMeasure, ∀ k : Fin 4,
      (w k - z k) p = w k p - z k p :=
    ae_all_iff.mpr (fun k => Lp.coeFn_sub (w k) (z k))
  filter_upwards [hsub] with p hp i j
  have hcoordinate (k : Fin 4) :
      (w k - z k) p i j = w k p i j - z k p i j := by
    simp only [hp k, PiLp.sub_apply]
  apply Quaternion.ext
  · exact hcoordinate 0
  · exact hcoordinate 1
  · exact hcoordinate 2
  · exact hcoordinate 3

theorem the_closed_bilateral_action_has_the_actual_zeroth_slot_and_the_full_inverse_product_derivative :
  let E := EuclideanSpace ℝ (Fin 3)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let K := Metric.closedBall (0 : E) 1
    let X := C(↥K, ℝ)
    let ext := fun (u : X) (x : E) => if h : x ∈ K then u ⟨x, h⟩ else 0
    let Q₀ := Quaternion ℝ
    let quat := fun (v : Fin 4 → ℝ) => (⟨v 0, v 1, v 2, v 3⟩ : Q₀)
    let Y₀ := X × H
    let val := fun (x : Fin 4 → Y₀) (p : E) => quat (fun i => ext (x i).1 p)
    let slot := fun (w : Fin 4 → H) (p : E) (i : Fin 4) (j : Fin 3) =>
      quat (fun k => w k p i j)
    let dx := fun (x : Fin 4 → Y₀) (p : E) (i : Fin 3) =>
      slot (fun k => (x k).2) p 0 i
    let adj := fun (x : Fin 4 → Y₀) (k : Fin 4) => if k = 0 then x k else -x k
    let d := fun (x : Fin 4 → Y₀) (k : Fin 4) => (x k).2
    ∀ (T : Set Y₀) (W : Submodule ℝ H), (∀ q ∈ T, -q ∈ T ∧ q.2 ∈ W) →
      ∀ L R : (Fin 4 → Y₀) →L[ℝ] (Fin 4 → H) →L[ℝ] (Fin 4 → H),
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
                slot y p i.succ j * val x p + slot y p 0 j * dx x p i) →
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
  intro E V B μ H K X extension Q₀ quat Y₀ val slot dx adj d T W hT L R hLR act₁ x y hx hy
  have hleft := hLR x y hx hy
  have hadjoint (k : Fin 4) : adj x k ∈ T :=
    adjointRow_mem T (fun q hq => (hT q hq).1) x hx k
  have hdifference (k : Fin 4) : (L x y - d x) k ∈ W :=
    W.sub_mem (hleft.1 k).1 (hT (x k) (hx k)).2
  have hright := hLR (adj x) (L x y - d x) hadjoint hdifference
  have hstarValue (p : E) : val (adj x) p = star (val x p) :=
    rowValue_adjoint x p
  have hstarDerivative : ∀ᵐ p ∂μ, ∀ i : Fin 3,
      dx (adj x) p i = star (dx x p i) :=
    rowDerivative_adjoint x
  have hsub : ∀ᵐ p ∂μ, ∀ (i : Fin 4) (j : Fin 3),
      slot (L x y - d x) p i j = slot (L x y) p i j - slot (d x) p i j :=
    rowSlot_sub (L x y) (d x)
  refine ⟨fun k => (hright.1 k).2, ?_⟩
  filter_upwards [hleft.2, hright.2, hstarDerivative, hsub] with p hl hr hstar hs
  intro j
  -- Read both applications on the same full-measure set.
  have hbase :
      slot (L x y - d x) p 0 j = val x p * slot y p 0 j - dx x p j := by
    calc
      slot (L x y - d x) p 0 j = slot (L x y) p 0 j - slot (d x) p 0 j :=
        hs 0 j
      _ = val x p * slot y p 0 j - dx x p j :=
        congrArg (fun q => q - dx x p j) (hl j).1
  constructor
  · calc
      slot (act₁ x y) p 0 j =
          slot (L x y - d x) p 0 j * val (adj x) p :=
        (hr j).2.1
      _ = (val x p * slot y p 0 j - dx x p j) * star (val x p) := by
        rw [hbase, hstarValue p]
  · intro i
    have hfirst :
        slot (L x y - d x) p i.succ j =
          dx x p i * slot y p 0 j + val x p * slot y p i.succ j -
            slot (d x) p i.succ j := by
      calc
        slot (L x y - d x) p i.succ j =
            slot (L x y) p i.succ j - slot (d x) p i.succ j :=
          hs i.succ j
        _ = _ := by
          rw [((hl j).2.2 i).1, add_comm (val x p * slot y p i.succ j)]
    calc
      slot (act₁ x y) p i.succ j =
          slot (L x y - d x) p i.succ j * val (adj x) p +
          slot (L x y - d x) p 0 j * dx (adj x) p i :=
        ((hr j).2.2 i).2
      _ = _ := by rw [hfirst, hbase, hstarValue p, hstar i]

end KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOfTheBilateralFrameChangeHasItsFullInverseDerivativeAndExactOrder
