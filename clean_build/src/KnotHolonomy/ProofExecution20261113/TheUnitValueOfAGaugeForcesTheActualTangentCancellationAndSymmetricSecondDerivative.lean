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

namespace KnotHolonomy.ProofExecution20261113.TheUnitValueOfAGaugeForcesTheActualTangentCancellationAndSymmetricSecondDerivative

universe u


private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev JetValue := PiLp 2 (fun _ : Fin 4 => Space)
private abbrev Ball := Metric.ball (0 : Space) 1
private abbrev ClosedBall := Metric.closedBall (0 : Space) 1
private abbrev BallMeasure := (volume : Measure Space).restrict Ball
private abbrev Jet := Lp JetValue 2 BallMeasure
private abbrev ScalarValue := C(↥ClosedBall, ℝ)
private abbrev ScalarPair := ScalarValue × Jet

private noncomputable def extendValue (u : ScalarValue) (p : Space) : ℝ :=
  if h : p ∈ ClosedBall then u ⟨p, h⟩ else 0

private def combineQuaternion (a : Fin 4 → ℝ) : Quaternion ℝ :=
  ⟨a 0, a 1, a 2, a 3⟩

private def componentSlot (x : Fin 4 → ScalarPair) (p : Space) (i : Fin 4) (j : Fin 3) :
    Fin 4 → ℝ :=
  fun k => (x k).2 p i j

/-- The sum of scalar squares stays in the graph and is identified by its continuous value. -/
private theorem closedGraph_square_sum
    (T : Submodule ℝ ScalarPair) (M : ScalarPair →L[ℝ] Jet →L[ℝ] Jet)
    (hOne : ((1, 0) : ScalarPair) ∈ T)
    (hFaithful : ∀ q ∈ T, ∀ r ∈ T, q.1 = r.1 → q = r)
    (hProduct : ∀ q ∈ T, ∀ r ∈ T, (q.1 * r.1, M q r.2 + M r q.2) ∈ T)
    (x : Fin 4 → ScalarPair) (hx : ∀ k, x k ∈ T)
    (hUnit : ∀ p : ↥ClosedBall, (∑ k, (x k).1 p ^ 2) = 1) :
    (∑ k, M (x k) (x k).2) = 0 := by
  let a : Fin 4 → Jet := fun k => M (x k) (x k).2
  let square : Fin 4 → ScalarPair := fun k => ((x k).1 * (x k).1, a k + a k)
  let sumSquare : ScalarPair := ∑ k, square k
  have hSquare : ∀ k, square k ∈ T :=
    fun k => hProduct (x k) (hx k) (x k) (hx k)
  have hSum : sumSquare ∈ T := T.sum_mem (fun k _ => hSquare k)
  have hValue : sumSquare.1 = 1 := by
    apply ContinuousMap.ext
    intro p
    let evaluate : ScalarPair →ₗ[ℝ] ℝ :=
      (ContinuousMap.evalCLM ℝ p).toLinearMap.comp (LinearMap.fst ℝ ScalarValue Jet)
    change evaluate (∑ k, square k) = 1
    rw [map_sum]
    change (∑ k, (x k).1 p * (x k).1 p) = 1
    simpa only [pow_two] using hUnit p
  have hEqual := hFaithful sumSquare hSum (1, 0) hOne hValue
  have hJet : (∑ k, (a k + a k)) = 0 := by
    let project : ScalarPair →ₗ[ℝ] Jet := LinearMap.snd ℝ ScalarValue Jet
    have h := congrArg project hEqual
    change project (∑ k, square k) = 0 at h
    rw [map_sum] at h
    exact h
  have hDouble : (2 : ℝ) • (∑ k, a k) = 0 := by
    rw [two_smul]
    rw [Finset.sum_add_distrib] at hJet
    exact hJet
  exact (smul_eq_zero.mp hDouble).resolve_left (by norm_num)

/-- Read the actual zeroth jet slot of the zero sum through its Lp representatives. -/
private theorem zerothSlot_sum
    (x : Fin 4 → ScalarPair) (M : ScalarPair →L[ℝ] Jet →L[ℝ] Jet)
    (hSum : (∑ k, M (x k) (x k).2) = 0)
    (hRead : ∀ k, ∀ᵐ p ∂BallMeasure,
      M (x k) (x k).2 p 0 = extendValue (x k).1 p • (x k).2 p 0) :
    ∀ᵐ p ∂BallMeasure, ∀ j : Fin 3,
      (∑ k, extendValue (x k).1 p * componentSlot x p 0 j k) = 0 := by
  let a : Fin 4 → Jet := fun k => M (x k) (x k).2
  have hRepresentative : ∀ᵐ p ∂BallMeasure, (∑ k, a k p) = 0 := by
    have hReadSum := Lp.coeFn_finsetSum Finset.univ a
    change (⇑(∑ k, a k) : Space → JetValue) =ᵐ[BallMeasure]
      (fun p => ∑ k, a k p) at hReadSum
    rw [show (∑ k, a k) = 0 from hSum] at hReadSum
    exact hReadSum.symm.trans (Lp.coeFn_zero JetValue 2 BallMeasure)
  filter_upwards [hRepresentative, Filter.eventually_all.2 hRead] with p hp hread
  intro j
  let coordinate : JetValue →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) j).comp
      (PiLp.proj 2 (fun _ : Fin 4 => Space) 0)
  have hCoordinate : coordinate (∑ k, a k p) = 0 := by rw [hp, map_zero]
  rw [map_sum] at hCoordinate
  calc
    (∑ k, extendValue (x k).1 p * componentSlot x p 0 j k) =
        ∑ k, coordinate (a k p) := by
      apply Finset.sum_congr rfl
      intro k _
      change extendValue (x k).1 p * ((x k).2 p 0 j) = a k p 0 j
      rw [show a k p 0 = _ from hread k, PiLp.smul_apply, smul_eq_mul]
    _ = 0 := hCoordinate

/-- The real part after multiplication by the conjugate is the scalar coordinate pairing. -/
private theorem realPart_mul_star_eq_sum (a b : Fin 4 → ℝ) :
    (combineQuaternion a * star (combineQuaternion b)).re = ∑ k, b k * a k := by
  simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, combineQuaternion, Fin.sum_univ_four]
  ring

/-- On the closed ball the extended values are the four original continuous coordinates. -/
private theorem quaternion_unit_on_closedBall
    (x : Fin 4 → ScalarPair)
    (hUnit : ∀ p : ↥ClosedBall, (∑ k, (x k).1 p ^ 2) = 1)
    {p : Space} (hp : p ∈ ClosedBall) :
    Quaternion.normSq (combineQuaternion (fun k => extendValue (x k).1 p)) = 1 := by
  have hValue : ∀ k, extendValue (x k).1 p = (x k).1 ⟨p, hp⟩ := by
    intro k
    simp [extendValue, hp]
  calc
    Quaternion.normSq (combineQuaternion (fun k => extendValue (x k).1 p)) =
        ∑ k, (x k).1 ⟨p, hp⟩ ^ 2 := by
      simp only [Quaternion.normSq_def, realPart_mul_star_eq_sum, hValue, pow_two]
    _ = 1 := hUnit ⟨p, hp⟩

/-- Componentwise symmetry gives equality of the actual quaternion-valued second slots. -/
private theorem quaternion_slots_symmetric
    (x : Fin 4 → ScalarPair) (p : Space)
    (hSymm : ∀ k, ∀ i j : Fin 3, (x k).2 p i.succ j = (x k).2 p j.succ i) :
    ∀ i j : Fin 3,
      combineQuaternion (componentSlot x p i.succ j) =
        combineQuaternion (componentSlot x p j.succ i) := by
  intro i j
  apply congrArg combineQuaternion
  funext k
  exact hSymm k i j

theorem the_unit_scalar_graph_identity_gives_the_jet_tangent_and_all_symmetric_quaternion_hessian_components :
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
    let d := fun (x : Fin 4 → Y₀) (k : Fin 4) => (x k).2
    ∀ (T : Submodule ℝ Y₀) (M : Y₀ →L[ℝ] H →L[ℝ] H),
      ((1,0) : Y₀) ∈ T → (∀ q ∈ T, ∀ r ∈ T, q.1 = r.1 → q = r) →
      (∀ q ∈ T, ∀ r ∈ T, (q.1 * r.1, M q r.2 + M r q.2) ∈ T) →
      (∀ q ∈ T, ∀ᵐ p ∂μ, M q q.2 p 0 = ext q.1 p • q.2 p 0) →
      (∀ q ∈ T, ∀ᵐ p ∂μ, ∀ i j : Fin 3, q.2 p i.succ j = q.2 p j.succ i) →
      ∀ x : Fin 4 → Y₀, (∀ k, x k ∈ T) →
        (∀ p : ↥K, (∑ k, (x k).1 p ^ 2) = 1) →
        (∑ k, M (x k) (x k).2) = 0 ∧
        ∀ᵐ p ∂μ, Quaternion.normSq (val x p) = 1 ∧
          (∀ i, (dx x p i * star (val x p)).re = 0) ∧
          (∀ i j : Fin 3, slot (d x) p i.succ j = slot (d x) p j.succ i) := by
  change ∀ (T : Submodule ℝ ScalarPair) (M : ScalarPair →L[ℝ] Jet →L[ℝ] Jet),
    ((1, 0) : ScalarPair) ∈ T →
    (∀ q ∈ T, ∀ r ∈ T, q.1 = r.1 → q = r) →
    (∀ q ∈ T, ∀ r ∈ T, (q.1 * r.1, M q r.2 + M r q.2) ∈ T) →
    (∀ q ∈ T, ∀ᵐ p ∂BallMeasure, M q q.2 p 0 = extendValue q.1 p • q.2 p 0) →
    (∀ q ∈ T, ∀ᵐ p ∂BallMeasure, ∀ i j : Fin 3, q.2 p i.succ j = q.2 p j.succ i) →
    ∀ x : Fin 4 → ScalarPair, (∀ k, x k ∈ T) →
      (∀ p : ↥ClosedBall, (∑ k, (x k).1 p ^ 2) = 1) →
      (∑ k, M (x k) (x k).2) = 0 ∧
      ∀ᵐ p ∂BallMeasure, Quaternion.normSq (combineQuaternion (fun k => extendValue (x k).1 p)) = 1 ∧
        (∀ i, (combineQuaternion (componentSlot x p 0 i) *
          star (combineQuaternion (fun k => extendValue (x k).1 p))).re = 0) ∧
        (∀ i j : Fin 3, combineQuaternion (componentSlot x p i.succ j) =
          combineQuaternion (componentSlot x p j.succ i))
  intro T M hOne hFaithful hProduct hRead hSymm x hx hUnit
  have hSum := closedGraph_square_sum T M hOne hFaithful hProduct x hx hUnit
  refine ⟨hSum, ?_⟩
  have hBall : ∀ᵐ p ∂BallMeasure, p ∈ Ball :=
    ae_restrict_mem (μ := (volume : Measure Space)) Metric.isOpen_ball.measurableSet
  have hZeroth := zerothSlot_sum x M hSum (fun k => hRead (x k) (hx k))
  have hAllSymm : ∀ᵐ p ∂BallMeasure, ∀ k, ∀ i j : Fin 3,
      (x k).2 p i.succ j = (x k).2 p j.succ i :=
    Filter.eventually_all.2 (fun k => hSymm (x k) (hx k))
  filter_upwards [hBall, hZeroth, hAllSymm] with p hp hzero hsymm
  refine ⟨quaternion_unit_on_closedBall x hUnit (Metric.ball_subset_closedBall hp),
    ?_, quaternion_slots_symmetric x p hsymm⟩
  intro i
  rw [realPart_mul_star_eq_sum]
  exact hzero i

end KnotHolonomy.ProofExecution20261113.TheUnitValueOfAGaugeForcesTheActualTangentCancellationAndSymmetricSecondDerivative
