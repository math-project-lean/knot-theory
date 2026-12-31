import KnotHolonomy.ProofExecution20261113.OriginalNativeTubeTransitionsPreserveNormalRays
import KnotHolonomy.ProofExecution20261113.OriginalNativeConnectionPullsBackToItsPhysicalTubeFrames

noncomputable section
open Set Manifold Bundle KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalFrameTransitionIntertwinesTheSameDeckLift

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B878:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B865_B871"

private theorem frame_intertwines {V W : Type u}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (s t : Fin 2 → V) (s' t' : Fin 2 → W) (L : V →ₗ[ℂ] W)
    (hs : ∀ z : V, (∑ k : Fin 2, inner ℂ (s k) z • s k) = z)
    (ht' : ∀ z : W, (∑ k : Fin 2, inner ℂ (t' k) z • t' k) = z) :
    Matrix.of (fun i j : Fin 2 => inner ℂ (s' i) (L (s j))) *
      Matrix.of (fun i j : Fin 2 => inner ℂ (s i) (t j)) =
    Matrix.of (fun i j : Fin 2 => inner ℂ (s' i) (t' j)) *
      Matrix.of (fun i j : Fin 2 => inner ℂ (t' i) (L (t j))) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, Matrix.of_apply]
  calc
    (∑ k : Fin 2, inner ℂ (s' i) (L (s k)) * inner ℂ (s k) (t j)) =
        ∑ k : Fin 2, inner ℂ (s' i) (L (inner ℂ (s k) (t j) • s k)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smul, inner_smul_right, mul_comm]
    _ = inner ℂ (s' i) (L (t j)) := by rw [← inner_sum, ← map_sum, hs]
    _ = ∑ k : Fin 2, inner ℂ (s' i) (inner ℂ (t' k) (L (t j)) • t' k) := by
      rw [← inner_sum, ht']
    _ = ∑ k : Fin 2, inner ℂ (s' i) (t' k) * inner ℂ (t' k) (L (t j)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [inner_smul_right, mul_comm]

run_cmd recordBoundary "ONE_LIFTED_VECTOR_READ_IN_BOTH_FRAMES"

theorem the_original_physical_frame_transition_intertwines_the_same_deck_lift :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4),
let S := S4StereographicMetric.S4;
let E4 := S4StereographicMetric.E4;
let Frame := Fin 2 → (p : S) → E.Fiber p;
let Spans := fun (U : Set S) (s : Frame) =>
  ∀ p ∈ U, ∀ z : E.Fiber p, (∑ i : Fin 2, inner ℂ (s i p) z • s i p) = z;
∀ (θ : ℝ),
let R := RoundS4CyclicGeometry.sphereRotate θ;
let rotate := RoundS4CyclicGeometry.normalRotate θ;
∀ (lift : (p : S) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (R p)),
  let D := fun (s : Frame) (p : S) => Matrix.of (fun i j : Fin 2 =>
    inner ℂ (s i (R p)) (lift p (s j p)));
  let H := fun (s t : Frame) (p : S) => Matrix.of (fun i j : Fin 2 => inner ℂ (s i p) (t j p));
  ∀ (U₀ U₁ : Set S) (s t : Frame), Spans U₀ s → Spans U₁ t →
    ∀ (N₀ N₁ : E4 → S) (O₀ O₁ : Set E4),
      MapsTo N₀ O₀ U₀ → MapsTo N₁ O₁ U₁ → InjOn N₁ O₁ →
      MapsTo rotate O₀ O₀ → MapsTo rotate O₁ O₁ →
      EqOn (R ∘ N₀) (N₀ ∘ rotate) O₀ → EqOn (R ∘ N₁) (N₁ ∘ rotate) O₁ →
      ∀ Φ : E4 → E4, MapsTo Φ O₀ O₁ → EqOn N₀ (N₁ ∘ Φ) O₀ →
        let g := fun x => H s t (N₀ x);
        let D₀ := fun x => D s (N₀ x);
        let D₁ := fun y => D t (N₁ y);
        ∀ x ∈ O₀, Φ (rotate x) = rotate (Φ x) ∧ D₀ x * g x = g (rotate x) * D₁ (Φ x)
:= by
  intro E S E4 Frame Spans θ R rotate lift D H U₀ U₁ s t hs ht N₀ N₁ O₀ O₁
    hN₀ hN₁ hInj hRot₀ hRot₁ hEquiv₀ hEquiv₁ Φ hΦ hOverlap g D₀ D₁ x hx
  have hRotx : rotate x ∈ O₀ := hRot₀ hx
  have hΦx : Φ x ∈ O₁ := hΦ hx
  have hRotΦx : rotate (Φ x) ∈ O₁ := hRot₁ hΦx
  have hp : N₀ x = N₁ (Φ x) := hOverlap hx
  have hpR : R (N₀ x) = N₀ (rotate x) := hEquiv₀ hx
  have hqR : R (N₁ (Φ x)) = N₁ (rotate (Φ x)) := hEquiv₁ hΦx
  have hpqR : R (N₀ x) = N₁ (rotate (Φ x)) := (congrArg R hp).trans hqR
  refine ⟨?_, ?_⟩
  · apply hInj (hΦ hRotx) hRotΦx
    have hCross : N₀ (rotate x) = N₁ (Φ (rotate x)) := hOverlap hRotx
    exact hCross.symm.trans (hpR.symm.trans hpqR)
  · have hsx := hs (N₀ x) (hN₀ hx)
    have htRx : R (N₀ x) ∈ U₁ := by
      rw [hpqR]
      exact hN₁ hRotΦx
    have htR := ht (R (N₀ x)) htRx
    change D s (N₀ x) * H s t (N₀ x) = H s t (N₀ (rotate x)) * D t (N₁ (Φ x))
    rw [← hpR, ← hp]
    exact frame_intertwines (fun i => s i (N₀ x)) (fun i => t i (N₀ x))
      (fun i => s i (R (N₀ x))) (fun i => t i (R (N₀ x)))
      (lift (N₀ x)).toLinearEquiv.toLinearMap hsx htR

run_cmd recordBoundary "ACTUAL_OVERLAP_ROTATION_AND_EXACT_MATRIX_INTERTWINING"
end KnotHolonomy.ProofExecution20261113.OriginalPhysicalFrameTransitionIntertwinesTheSameDeckLift

run_cmd do
  let out ← IO.getStderr
  out.putStrLn "B878:SOURCE_EOF:NOT_PASS"
  out.flush
