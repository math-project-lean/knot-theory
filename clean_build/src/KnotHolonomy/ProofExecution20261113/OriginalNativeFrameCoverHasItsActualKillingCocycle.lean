import KnotHolonomy.ProofExecution20261113.OriginalNativeFramesHaveTheirExactConnectionTransition
import KnotHolonomy.ProofExecution20261113.OriginalKillingCocycleBuildsItsSmoothCoarseBundle
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalFrameTransitionIntertwinesTheSameDeckLift

noncomputable section
open Set Manifold Bundle KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeFrameCoverHasItsActualKillingCocycle

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B886:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_4f69059f06be_B886_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B886" then
    IO.FS.withFile "B886_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private theorem frameProduct {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (s t w : Fin 2 → V)
    (ht : ∀ z : V, (∑ k : Fin 2, inner ℂ (t k) z • t k) = z) :
    Matrix.of (fun a b : Fin 2 => inner ℂ (w a) (t b)) *
      Matrix.of (fun a b : Fin 2 => inner ℂ (t a) (s b)) =
      Matrix.of (fun a b : Fin 2 => inner ℂ (w a) (s b)) := by
  apply Matrix.ext
  intro a b
  simp only [Matrix.mul_apply,Matrix.of_apply]
  calc
    (∑ k : Fin 2, inner ℂ (w a) (t k) * inner ℂ (t k) (s b)) =
        ∑ k : Fin 2, inner ℂ (w a) (inner ℂ (t k) (s b) • t k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [inner_smul_right,mul_comm]
    _ = inner ℂ (w a) (s b) := by rw [←inner_sum,ht]

private theorem liftedFrameIntertwines {V W : Type u}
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
  simp only [Matrix.mul_apply,Matrix.of_apply]
  calc
    (∑ k : Fin 2, inner ℂ (s' i) (L (s k)) * inner ℂ (s k) (t j)) =
        ∑ k : Fin 2, inner ℂ (s' i) (L (inner ℂ (s k) (t j) • s k)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smul,inner_smul_right,mul_comm]
    _ = inner ℂ (s' i) (L (t j)) := by rw [←inner_sum,←map_sum,hs]
    _ = ∑ k : Fin 2, inner ℂ (s' i) (inner ℂ (t' k) (L (t j)) • t' k) := by
      rw [←inner_sum,ht']
    _ = ∑ k : Fin 2, inner ℂ (s' i) (t' k) * inner ℂ (t' k) (L (t j)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [inner_smul_right,mul_comm]

run_cmd recordBoundary "ACTUAL_FRAME_PRODUCT_AND_SAME_LIFT_INTERTWINING"

private theorem iterateIntertwining {S : Type} {M : Type} [Monoid M]
    (R : S → S) (W : Set S) (hR : MapsTo R W W) (f : S → M) (τ : M)
    (h : ∀ p ∈ W, f (R p) * τ = τ * f p) {p : S} (hp : p ∈ W) (n : ℕ) :
    (R^[n]) p ∈ W ∧ f ((R^[n]) p) * τ ^ n = τ ^ n * f p := by
  induction n with
  | zero => simp [hp]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨hR ih.1,?_⟩
    calc
      f (R ((R^[n]) p)) * τ ^ (n+1) = (f (R ((R^[n]) p)) * τ) * τ ^ n := by
        rw [pow_succ',mul_assoc]
      _ = τ * (f ((R^[n]) p) * τ ^ n) := by rw [h _ ih.1,mul_assoc]
      _ = τ ^ (n+1) * f p := by rw [ih.2,pow_succ',mul_assoc]

run_cmd recordBoundary "SAME_ORIGINAL_GENERATOR_ITERATES"

theorem the_original_native_frame_cover_has_its_actual_killing_cocycle :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (_hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (_hC : ∀ (f : S4StereographicMetric.S4 → ℂ) (s : (q : S4StereographicMetric.S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
      A (fun t => f t • s t) q v = f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q),
let S := S4StereographicMetric.S4;
let F := ASDSectors.SU2Model;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let Frame := Fin 2 → (p : S) → E.Fiber p;
let Smooth := fun (O : Set S) (s : Frame) =>
  ∀ i : Fin 2, ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
    (fun p => Bundle.TotalSpace.mk' F p (s i p)) O;
let Unitary := fun (O : Set S) (s : Frame) =>
  ∀ p ∈ O, Orthonormal ℂ (fun i : Fin 2 => s i p) ∧
    E.determinant p (fun i : Fin 2 => s i p) = 1 ∧
    ∀ z : E.Fiber p, (∑ i : Fin 2, inner ℂ (s i p) z • s i p) = z;
let readFrame := fun (t s : Frame) (p : S) =>
  Matrix.of (fun i j : Fin 2 => inner ℂ (t i p) (s j p));
let G := Matrix.specialUnitaryGroup (Fin 2) ℂ;
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  let θ := 2 * Real.pi / (ν : ℝ);
  let R := RoundS4CyclicGeometry.sphereRotate θ;
  let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (ν : ℂ));
  let τ : K := Matrix.diagonal ![ζ ^ (-(ell : ℤ)), ζ ^ ell];
  τ ∈ G →
  ∀ (lift : (p : S) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (R p))
    (ι : Type v) (U : ι → Set S) (s : ι → Frame),
      (∀ i, IsOpen (U i) ∧ Smooth (U i) (s i) ∧ Unitary (U i) (s i)) →
      (∀ i, MapsTo R (U i) (U i)) →
      (∀ i p, p ∈ U i → Matrix.of (fun a b : Fin 2 =>
        inner ℂ (s i a (R p)) (lift p (s i b p))) = τ) →
      let g := fun i j p => readFrame (s j) (s i) p;
      (∀ i j (a b : Fin 2), ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p => g i j p a b) (U i ∩ U j)) ∧
      (∀ i j p, p ∈ U i ∩ U j → g i j p ∈ G) ∧
      (∀ i p, p ∈ U i → g i i p = 1) ∧
      (∀ i j k p, p ∈ U i → p ∈ U j → p ∈ U k → g j k p * g i j p = g i k p) ∧
      (∀ i j p, p ∈ U i ∩ U j → g i j (R p) * τ = τ * g i j p) ∧
      ∀ i j p, p ∈ U i ∩ U j → ∀ r : ℕ, r < ν →
        g i j (RoundS4CyclicGeometry.sphereRotate ((r : ℝ) * θ) p) =
          τ ^ r * g i j p * (τ ^ r).conjTranspose := by
  intro E A hA hC S F K Frame Smooth Unitary readFrame G ν ell _hell _horder θ R ζ τ hτ
    lift ι U s hFrames hInvariant hDeck g
  have hTransitions :=
    OriginalNativeFramesHaveTheirExactConnectionTransition.the_original_native_frames_have_their_exact_connection_transition
      E A hA hC
  have hSmoothUnitary (i j : ι) :
      (∀ a b : Fin 2, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p => g i j p a b) (U i ∩ U j)) ∧
      (∀ p ∈ U i ∩ U j, g i j p ∈ G) := by
    have hi := hFrames i
    have hj := hFrames j
    have hs := hTransitions.2.1 (U i) (U j) (s i) (s j)
      hi.1 hj.1 hi.2.1 hj.2.1 hi.2.2 hj.2.2
    exact ⟨hs.1,fun p hp => (hs.2.2 p hp).1⟩
  have hId (i : ι) (p : S) (hp : p ∈ U i) : g i i p = 1 := by
    apply Matrix.ext
    intro a b
    change inner ℂ (s i a p) (s i b p) = (1 : K) a b
    rw [Matrix.one_apply]
    exact (orthonormal_iff_ite.mp ((hFrames i).2.2 p hp).1) a b
  have hCocycle (i j k : ι) (p : S) (_hi : p ∈ U i) (hj : p ∈ U j) (_hk : p ∈ U k) :
      g j k p * g i j p = g i k p :=
    frameProduct (fun a => s i a p) (fun a => s j a p) (fun a => s k a p)
      (((hFrames j).2.2 p hj).2.2)
  have hEquiv (i j : ι) (p : S) (hp : p ∈ U i ∩ U j) :
      g i j (R p) * τ = τ * g i j p := by
    have hSpanJ := ((hFrames j).2.2 p hp.2).2.2
    have hSpanIR := ((hFrames i).2.2 (R p) (hInvariant i hp.1)).2.2
    have heq := liftedFrameIntertwines (fun a => s j a p) (fun a => s i a p)
      (fun a => s j a (R p)) (fun a => s i a (R p))
      (lift p).toLinearEquiv.toLinearMap hSpanJ hSpanIR
    change
      Matrix.of (fun a b : Fin 2 => inner ℂ (s j a (R p)) (lift p (s j b p))) * g i j p =
        g i j (R p) * Matrix.of (fun a b : Fin 2 => inner ℂ (s i a (R p)) (lift p (s i b p))) at heq
    rw [hDeck j p hp.2,hDeck i p hp.1] at heq
    exact heq.symm
  refine ⟨fun i j => (hSmoothUnitary i j).1,fun i j => (hSmoothUnitary i j).2,hId,hCocycle,hEquiv,?_⟩
  intro i j p hp r _hr
  have hMap : MapsTo R (U i ∩ U j) (U i ∩ U j) := fun _ hq =>
    ⟨hInvariant i hq.1,hInvariant j hq.2⟩
  have hI := (iterateIntertwining R (U i ∩ U j) hMap (g i j) τ (hEquiv i j) hp r).2
  have hU : τ ^ r * (τ ^ r).conjTranspose = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp (G.pow_mem hτ r)).1
  have hResult := congrArg (fun m : K => m * (τ ^ r).conjTranspose) hI
  change (g i j ((R^[r]) p) * τ ^ r) * (τ ^ r).conjTranspose =
    (τ ^ r * g i j p) * (τ ^ r).conjTranspose at hResult
  rw [mul_assoc (g i j ((R^[r]) p)),hU,mul_one] at hResult
  rw [←RoundS4CyclicGeometry.sphereRotate_iterate θ r p]
  exact hResult

run_cmd recordBoundary "ACTUAL_NATIVE_SMOOTH_COCYCLE_AND_POWER_CONJUGATION"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalNativeFrameCoverHasItsActualKillingCocycle
