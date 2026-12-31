import KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseReadsItsActualAngularSquareAndMixedJets
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalAngularFrequenciesReadTheActualFirstHessianGraph

noncomputable section
open Set Filter MeasureTheory KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped ContDiff InnerProductSpace ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 18000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseHasItsActualMeasuredAngularFirstAndMixedGraphs

universe u v w

open KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseReadsItsActualAngularSquareAndMixedJets
open KnotHolonomy.ProofExecution20261113.OriginalASDNormalAngularFrequenciesReadTheActualFirstHessianGraph

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1153:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_94e7266402a0_B1153_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev timeVolume := (volume : Measure ℝ)
private abbrev TimeLp (E : Type*) [NormedAddCommGroup E] := Lp E 2 timeVolume

private theorem integrable_time_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : TimeLp E) (φ : ℝ → ℝ) (hφ : MemLp φ 2 timeVolume) :
    Integrable (fun t => φ t • g t) timeVolume :=
  memLp_one_iff_integrable.1 (hφ.smul (Lp.memLp g))

private def modalEvaluation {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (b : HilbertBasis ℕ ℂ V) (j : ℕ) : V →L[ℝ] ℂ :=
  ((lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 j).comp
    b.repr.toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ

private theorem modalEvaluation_integral {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (b : HilbertBasis ℕ ℂ V)
    (j : ℕ) (g : TimeLp V) (φ : ℝ → ℝ) (hφ : MemLp φ 2 timeVolume) :
    modalEvaluation b j (∫ t, φ t • g t ∂timeVolume) =
      ∫ t, b.repr (g t) j * (φ t : ℂ) ∂timeVolume := by
  rw [← (modalEvaluation b j).integral_comp_comm (integrable_time_test g φ hφ)]
  apply integral_congr_ae
  filter_upwards with t
  rw [map_smul]
  change (φ t : ℂ) * b.repr (g t) j = b.repr (g t) j * (φ t : ℂ)
  exact mul_comm _ _

private theorem same_vector_weak_identity {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (b : HilbertBasis ℕ ℂ V)
    (g g' : TimeLp V) (φ ψ : ℝ → ℝ)
    (hφ : MemLp φ 2 timeVolume) (hψ : MemLp ψ 2 timeVolume)
    (h : ∀ j : ℕ, (∫ t, b.repr (g' t) j * (φ t : ℂ) ∂timeVolume) =
      -(∫ t, b.repr (g t) j * (ψ t : ℂ) ∂timeVolume)) :
    (∫ t, φ t • g' t ∂timeVolume) = -(∫ t, ψ t • g t ∂timeVolume) := by
  apply b.repr.injective
  apply lp.ext
  funext j
  change modalEvaluation b j (∫ t, φ t • g' t ∂timeVolume) =
    modalEvaluation b j (-(∫ t, ψ t • g t ∂timeVolume))
  rw [map_neg,modalEvaluation_integral b j g' φ hφ,modalEvaluation_integral b j g ψ hψ]
  exact h j

run_cmd recordBoundary "SAME_MODAL_WEAK_IDENTITY_LIFTED_TO_BOCHNER_PAIRING"

private def measuredAngular {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Q : V →L[ℝ] W) (P : TimeLp V →L[ℂ] TimeLp V) : TimeLp V →L[ℝ] TimeLp W :=
  (Q.compLpL 2 timeVolume).comp (P.restrictScalars ℝ)

private theorem measuredAngular_norm {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Q : V →L[ℝ] W) (P : TimeLp V →L[ℂ] TimeLp V) (hQ : ‖Q‖ ≤ 1) (hP : ‖P‖ ≤ 1) :
    ‖measuredAngular Q P‖ ≤ 1 := by
  unfold measuredAngular
  calc
    _ ≤ ‖Q.compLpL 2 timeVolume‖ * ‖P.restrictScalars ℝ‖ :=
      (Q.compLpL 2 timeVolume).opNorm_comp_le _
    _ ≤ 1 * 1 := mul_le_mul ((Q.norm_compLpL_le (p := 2) (μ := timeVolume)).trans hQ)
      (by simpa only [ContinuousLinearMap.norm_restrictScalars] using hP)
      (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private theorem measuredAngular_read {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Q : V →L[ℝ] W) (P : TimeLp V →L[ℂ] TimeLp V) (f : TimeLp V) :
    measuredAngular Q P f =ᵐ[timeVolume] fun t => Q (P f t) :=
  Q.coeFn_compLpL (P f)

private theorem measuredAngular_integral {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (Q : V →L[ℝ] W) (P : TimeLp V →L[ℂ] TimeLp V) (f : TimeLp V)
    (φ : ℝ → ℝ) (hφ : MemLp φ 2 timeVolume) :
    (∫ t, φ t • measuredAngular Q P f t ∂timeVolume) =
      Q (∫ t, φ t • P f t ∂timeVolume) := by
  calc
    _ = ∫ t, Q (φ t • P f t) ∂timeVolume := by
      apply integral_congr_ae
      filter_upwards [measuredAngular_read Q P f] with t ht
      rw [ht,map_smul]
    _ = _ := Q.integral_comp_comm (integrable_time_test (P f) φ hφ)

run_cmd recordBoundary "SAME_BOUNDED_ANGULAR_MAP_ON_ACTUAL_TIME_L2"


-- Preserve the timing markers after the parent applications.
set_option linter.unusedTactic false in

theorem the_same_normal_source_gives_the_actual_angular_Hessian_and_its_weak_time_derivative :
∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (S : Type v) [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
    (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H],
  ∀ (b : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ) (e : Bool)
    (C : V ≃ₗᵢ[ℝ] WithLp 2 (S × S)) (ι : S →ₗᵢ[ℝ] H) (T : H →ₗ.[ℝ] H),
    (∀ j : ℕ, 0 ≤ freq e j) →
    (∀ x : V, C ((Complex.I : ℂ) • x) = WithLp.toLp 2 (-(C x).snd,(C x).fst)) →
    IsClosed (T.graph : Set (H × H)) →
    (∀ x a y z : H, (x,a) ∈ T.graph → (y,z) ∈ T.graph →
      inner ℝ a y = inner ℝ x z) →
    let W := WithLp 2 (H × H);
    let includePair : V → W := fun v => WithLp.toLp 2 (ι (C v).fst, ι (C v).snd);
    let pairGraph : W → W → Prop := fun x y =>
      (x.fst,y.fst) ∈ T.graph ∧ (x.snd,y.snd) ∈ T.graph;
    (∀ j : ℕ, ∃ h : W, pairGraph (includePair (b j)) h ∧
      pairGraph h (includePair (((freq e j : ℂ)^2) • b j))) →
    ∀ (TB : V →ₗ.[ℂ] V),
      (∀ x y : V, (x,y) ∈ TB.graph ↔
        ∀ j : ℕ, b.repr y j = ((freq e j : ℂ)^2) * b.repr x j) →
    let dt := (volume : Measure ℝ);
    let L := Lp (α := ℝ) V 2 dt;
    let LW := Lp (α := ℝ) W 2 dt;
    let F := scalarFourierModes b;
    let q := normalWeight freq e;
    let τ := normalTimeFrequency;
    let ang := fun a : ℝ × ℕ => freq e a.2;
    ∀ (T₀ : L →L[ℂ] L),
      (∀ f : L, (fun a => F (T₀ f) a) =ᵐ[ScalarModeMeasure]
        fun a => (q a : ℂ)⁻¹ * F f a) →
      ∃ Tt Ttt Tw Ttw Tww : L →L[ℂ] L,
        ‖Tt‖ ≤ 1 ∧ ‖Ttt‖ ≤ 1 ∧ ‖Tw‖ ≤ 1 ∧ ‖Ttw‖ ≤ 1 ∧ ‖Tww‖ ≤ 1 ∧
        (∀ f : L, (fun a => F (Tt f) a) =ᵐ[ScalarModeMeasure]
          fun a => (Complex.I * (τ a : ℂ) / (q a : ℂ)) * F f a) ∧
        (∀ f : L, (fun a => F (Ttt f) a) =ᵐ[ScalarModeMeasure]
          fun a => (-((τ a : ℂ)^2) / (q a : ℂ)) * F f a) ∧
        (∀ f : L, (fun a => F (Tw f) a) =ᵐ[ScalarModeMeasure]
          fun a => ((ang a : ℂ) / (q a : ℂ)) * F f a) ∧
        (∀ f : L, (fun a => F (Ttw f) a) =ᵐ[ScalarModeMeasure]
          fun a => (Complex.I * (τ a : ℂ) * (ang a : ℂ) / (q a : ℂ)) * F f a) ∧
        (∀ f : L, (fun a => F (Tww f) a) =ᵐ[ScalarModeMeasure]
          fun a => ((ang a : ℂ)^2 / (q a : ℂ)) * F f a) ∧
        (∀ f : L, ∀ (j : ℕ) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          let I := fun (g : L) (ψ : ℝ → ℝ) =>
            ∫ t : ℝ, b.repr (g t) j * (ψ t : ℂ) ∂dt;
          I (Tt f) φ = -I (T₀ f) (deriv φ) ∧
          I (Ttt f) φ = -I (Tt f) (deriv φ) ∧
          I (Ttw f) φ = -I (Tw f) (deriv φ)) ∧
        (∀ (δ : ℝ) (B : L →L[ℂ] L),
          (∀ f : L, (fun a => F (B f) a) =ᵐ[ScalarModeMeasure]
            fun a => (normalSymbol δ freq e a / (q a : ℂ)) * F f a) →
          let κ := normalShift δ e;
          B = Tww - Ttt - ((2 * κ : ℝ) : ℂ) • Tt - ((κ ^ 2 : ℝ) : ℂ) • T₀) ∧
        ∃ (A At : L →L[ℝ] LW),
          ‖A‖ ≤ 1 ∧ ‖At‖ ≤ 1 ∧
          (∀ f : L, ∀ᵐ t ∂dt,
            pairGraph (includePair (T₀ f t)) (A f t) ∧
            pairGraph (A f t) (includePair (Tww f t)) ∧
            pairGraph (includePair (Tt f t)) (At f t) ∧
            ‖A f t‖ = ‖Tw f t‖ ∧ ‖At f t‖ = ‖Ttw f t‖) ∧
          ∀ (f : L) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
            (∫ t : ℝ, φ t • At f t ∂dt) = -(∫ t : ℝ, deriv φ t • A f t ∂dt)
:= by
  intro V _ _ _ S _ _ _ H _ _ _ b freq e C ι T hNonneg hI hClosed hSym
    W includePair pairGraph hMode TB hTB dt L LW F q τ ang T₀ hT₀
  obtain ⟨Tt,Ttt,Tw,Ttw,Tww,hTtNorm,hTttNorm,hTwNorm,hTtwNorm,hTwwNorm,
    hTt,hTtt,hTw,hTtw,hTww,hGraphs,hWeak,hSymbol⟩ :=
    the_same_normal_inverse_source_has_exact_angular_square_and_mixed_time_jets
      V b freq e TB hTB hNonneg T₀ hT₀
  run_tac liftM (recordBoundary "ORIGINAL_FIVE_NORMAL_JETS_AND_SQUARE_GRAPH")
  obtain ⟨Q,hQ,_,hFirst,hSecond⟩ :=
    the_actual_angular_first_graph_is_read_by_the_same_frequency_factor
      V S H b (freq e) C ι T hNonneg hI hClosed hSym hMode
  run_tac liftM (recordBoundary "ORIGINAL_ANGULAR_FIRST_GRAPH_PRODUCER")
  let A : L →L[ℝ] LW := measuredAngular Q Tw
  let At : L →L[ℝ] LW := measuredAngular Q Ttw
  refine ⟨Tt,Ttt,Tw,Ttw,Tww,hTtNorm,hTttNorm,hTwNorm,hTtwNorm,hTwwNorm,
    hTt,hTtt,hTw,hTtw,hTww,hWeak,hSymbol,A,At,
    measuredAngular_norm Q Tw hQ hTwNorm,measuredAngular_norm Q Ttw hQ hTtwNorm,?_,?_⟩
  · intro f
    filter_upwards [hGraphs f,measuredAngular_read Q Tw f,measuredAngular_read Q Ttw f]
      with t ht hA hAt
    obtain ⟨hSq,hW,hTW⟩ := ht
    have h0 := hFirst (T₀ f t) (Tw f t) hW
    have h1 := hFirst (Tt f t) (Ttw f t) hTW
    have h2 := hSecond (T₀ f t) (Tw f t) (Tww f t) hW ((hTB _ _).1 hSq)
    change pairGraph (includePair (T₀ f t)) (measuredAngular Q Tw f t) ∧
      pairGraph (measuredAngular Q Tw f t) (includePair (Tww f t)) ∧
      pairGraph (includePair (Tt f t)) (measuredAngular Q Ttw f t) ∧
      ‖measuredAngular Q Tw f t‖ = ‖Tw f t‖ ∧
      ‖measuredAngular Q Ttw f t‖ = ‖Ttw f t‖
    rw [hA,hAt]
    exact ⟨h0.1,h2,h1.1,h0.2,h1.2⟩
  · intro f φ hφ hCompact
    have hφLp : MemLp φ 2 timeVolume := hφ.continuous.memLp_of_hasCompactSupport hCompact
    have hDerivLp : MemLp (deriv φ) 2 timeVolume :=
      (hφ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hCompact.deriv
    have hVector := same_vector_weak_identity b (Tw f) (Ttw f) φ (deriv φ) hφLp hDerivLp
      (fun j => (hWeak f j φ hφ hCompact).2.2)
    change (∫ t, φ t • measuredAngular Q Ttw f t ∂timeVolume) =
      -(∫ t, deriv φ t • measuredAngular Q Tw f t ∂timeVolume)
    rw [measuredAngular_integral Q Ttw f φ hφLp,measuredAngular_integral Q Tw f (deriv φ) hDerivLp,
      hVector,map_neg]

run_cmd recordBoundary "SAME_MEASURED_ANGULAR_AND_WEAK_TIME_GRAPHS_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseHasItsActualMeasuredAngularFirstAndMixedGraphs
