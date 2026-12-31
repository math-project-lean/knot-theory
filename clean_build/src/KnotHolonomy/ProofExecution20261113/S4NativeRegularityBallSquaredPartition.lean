import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry
import KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive
import KnotHolonomy.ProofExecution20261113.S4SquaredPartitionInNativeCoordinateFrames
import KnotHolonomy.ProofExecution20261113.S4SmallChartSquaredPartition

noncomputable section

open Set
open Function
open Filter
open Bundle
open Manifold
open Module
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped BigOperators
open scoped Manifold
open scoped ContDiff
open scoped Topology
open scoped _root_.Topology

set_option linter.ambiguousOpen false
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.S4NativeRegularityBallSquaredPartition

universe u

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B358:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "BEGIN"

private def originalChart (c : Bool) : OpenPartialHomeomorph S4 E4 :=
  if c then RoundS4CyclicGeometry.chartInfinityOPH else RoundS4CyclicGeometry.chartZeroOPH

private theorem chart_target (c : Bool) : (originalChart c).target = Set.univ := by
  cases c
  · exact RoundS4CyclicGeometry.chartZero_target
  · exact RoundS4CyclicGeometry.chartInfinity_target

private theorem chart_inverse (c : Bool) (x : E4) : (originalChart c).symm x = sphereMap c x := by
  cases c
  · exact (RoundS4CyclicGeometry.chartZeroOPH_inverse_literal x).trans
      (congrFun S4StereographicTransitionPositive.actual_chart_transition.1 x)
  · exact (RoundS4CyclicGeometry.chartInfinityOPH_inverse_literal x).trans
      (congrFun S4StereographicTransitionPositive.actual_chart_transition.2.1 x)

private theorem sphereMap_injective (c : Bool) : Function.Injective (sphereMap c) := by
  intro x y h
  have hInverse (z : E4) : originalChart c (sphereMap c z) = z := by
    rw [← chart_inverse c z]
    exact (originalChart c).right_inv (by rw [chart_target]; exact Set.mem_univ _)
  rw [← hInverse x, ← hInverse y, h]

private theorem sphereMap_open (c : Bool) : IsOpenMap (sphereMap c) := by
  intro V hV
  have hSymm : (originalChart c).symm = sphereMap c := funext (chart_inverse c)
  rw [← hSymm]
  apply (originalChart c).isOpen_image_symm_of_subset_target hV
  rw [chart_target]
  exact Set.subset_univ _

private theorem smooth_ball_pullback (c : Bool) (x₀ : E4) (r : ℝ) (f : S4 → ℝ)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f)
    (hSupport : tsupport f ⊆ sphereMap c '' Metric.ball x₀ r) :
    ContDiff ℝ ∞ (fun x : E4 => f (sphereMap c x)) ∧
    HasCompactSupport (fun x : E4 => f (sphereMap c x)) ∧
    tsupport (fun x : E4 => f (sphereMap c x)) ⊆ Metric.ball x₀ r := by
  let g (x : E4) := f (sphereMap c x)
  have hPreClosed : IsClosed (sphereMap c ⁻¹' tsupport f) :=
    isClosed_closure.preimage (sphereMap_smooth c ∞).continuous
  have hPre : tsupport g ⊆ sphereMap c ⁻¹' tsupport f := by
    apply closure_minimal _ hPreClosed
    intro x hx
    exact subset_closure hx
  have hBall : tsupport g ⊆ Metric.ball x₀ r := by
    intro x hx
    obtain ⟨y, hy, heq⟩ := hSupport (hPre hx)
    exact (sphereMap_injective c heq) ▸ hy
  have hCompact : HasCompactSupport g :=
    (isCompact_closedBall x₀ r).of_isClosed_subset isClosed_closure
      (hBall.trans Metric.ball_subset_closedBall)
  exact ⟨(hf.comp (sphereMap_smooth c ∞)).contDiff, hCompact, hBall⟩

run_cmd recordBoundary "ACTUAL_STEREOGRAPHIC_IMAGE_AND_COMPACT_PULLBACK_END"

theorem exists_native_regular_ball_squared_partition :
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
      let U := fun a : S4 => S4LocalTwistedCharts.plusBase E a a ∩ S4LocalTwistedCharts.minusBase E a a;
      ∀ (P : S4 → Bool → E4 → ℝ → Prop),
        (∀ (a : S4) (c : Bool) (x₀ : E4), sphereMap c x₀ ∈ U a →
          ∃ r : ℝ, 0 < r ∧ Metric.closedBall x₀ r ⊆ sphereMap c ⁻¹' U a ∧ P a c x₀ r) →
        ∃ (n : ℕ) (a : Fin n → S4) (c : Fin n → Bool) (x₀ : Fin n → E4)
          (r : Fin n → ℝ) (ψ : Fin n → S4 → ℝ),
          (∀ i : Fin n,
            0 < r i ∧ Metric.closedBall (x₀ i) (r i) ⊆ sphereMap (c i) ⁻¹' U (a i) ∧ P (a i) (c i) (x₀ i) (r i) ∧
            ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (ψ i) ∧
            tsupport (ψ i) ⊆ sphereMap (c i) '' Metric.ball (x₀ i) (r i) ∧
            ContDiff ℝ ∞ (fun x : E4 => ψ i (sphereMap (c i) x)) ∧
            HasCompactSupport (fun x : E4 => ψ i (sphereMap (c i) x)) ∧
            tsupport (fun x : E4 => ψ i (sphereMap (c i) x)) ⊆ Metric.ball (x₀ i) (r i)) ∧
          (∀ (i : Fin n) (p : S4), 0 ≤ ψ i p) ∧
          (∀ p : S4, (∑ i : Fin n, (ψ i p) ^ 2) = 1) ∧
          (∀ (p : S4) (v : TangentSpace (𝓡 4) p),
            (∑ i : Fin n, 2 * ψ i p * mvfderiv (𝓡 4) (ψ i) p v) = 0) := by
  intro E U P hP
  classical
  obtain ⟨m, oldCenter, oldψ, _, hOldSupport, _, hUnity, _⟩ :=
    S4SquaredPartitionInNativeCoordinateFrames.exists_native_coordinate_and_unitary_squared_partition E
  have hCover (p : S4) :
      ∃ (a : S4) (c : Bool) (x₀ : E4) (r : ℝ),
        sphereMap c x₀ = p ∧ 0 < r ∧ Metric.closedBall x₀ r ⊆ sphereMap c ⁻¹' U a ∧ P a c x₀ r := by
    have hNonzero : ∃ k : Fin m × Bool, oldψ k p ≠ 0 := by
      by_contra! h
      have hSum := hUnity p
      simp [h] at hSum
    obtain ⟨k, hk⟩ := hNonzero
    have hMembership :
        p ∈ U (oldCenter k.1) ∩ Set.range (sphereMap k.2) :=
      (hOldSupport k).1 (subset_closure (show p ∈ Function.support (oldψ k) from hk))
    obtain ⟨x₀, hx₀⟩ := hMembership.2
    have hxU : sphereMap k.2 x₀ ∈ U (oldCenter k.1) := hx₀.symm ▸ hMembership.1
    obtain ⟨r, hr, hClosed, hProp⟩ := hP (oldCenter k.1) k.2 x₀ hxU
    exact ⟨oldCenter k.1, k.2, x₀, r, hx₀, hr, hClosed, hProp⟩
  choose center chart origin radius chosen using hCover
  let V (p : S4) : Set S4 := sphereMap (chart p) '' Metric.ball (origin p) (radius p)
  have hOpen (p : S4) : IsOpen (V p) := sphereMap_open (chart p) _ Metric.isOpen_ball
  have hSelf (p : S4) : p ∈ V p :=
    ⟨origin p, Metric.mem_ball_self (chosen p).2.1, (chosen p).1⟩
  obtain ⟨n, point, ψ, hSmooth, hSupport, hNonnegative, hSquare, hDerivative⟩ :=
    S4SmallChartSquaredPartition.exists_squared_partition_subordinate_to_actual_neighborhoods
      V hOpen hSelf
  refine ⟨n, center ∘ point, chart ∘ point, origin ∘ point, radius ∘ point, ψ,
    ?_, hNonnegative, hSquare, hDerivative⟩
  intro i
  have hPull := smooth_ball_pullback (chart (point i)) (origin (point i)) (radius (point i))
    (ψ i) (hSmooth i) (hSupport i)
  exact ⟨(chosen (point i)).2.1, (chosen (point i)).2.2.1, (chosen (point i)).2.2.2,
    hSmooth i, hSupport i, hPull.1, hPull.2.1, hPull.2.2⟩

run_cmd recordBoundary "ACTUAL_COMMON_REGULARITY_BALL_SQUARED_PARTITION_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeRegularityBallSquaredPartition
