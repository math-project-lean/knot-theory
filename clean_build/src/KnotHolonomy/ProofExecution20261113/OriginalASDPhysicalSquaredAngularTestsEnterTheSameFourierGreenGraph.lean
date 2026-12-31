import KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseHasItsActualMeasuredAngularFirstAndMixedGraphs
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakCylinderTestsHaveTheirActualGraphAndGreenPairing

noncomputable section
open Set Filter MeasureTheory KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped ContDiff InnerProductSpace ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 18000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalSquaredAngularTestsEnterTheSameFourierGreenGraph

universe u v w

private def recordBoundary (stage : String) : IO Unit := do
  let err ← IO.getStderr
  err.putStrLn s!"B1234:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  err.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private theorem real_color_pairing
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {S : Type v} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : V ≃ₗᵢ[ℝ] WithLp 2 (S × S)) (ι : S →ₗᵢ[ℝ] H) (x y : V) :
    inner ℝ (WithLp.toLp 2 (ι (C x).fst, ι (C x).snd)) (WithLp.toLp 2 (ι (C y).fst, ι (C y).snd)) =
      (inner ℂ x y).re := by
  letI : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
  calc
    _ = inner ℝ (ι (C x).fst) (ι (C y).fst) + inner ℝ (ι (C x).snd) (ι (C y).snd) := rfl
    _ = inner ℝ (C x) (C y) := by
      rw [ι.inner_map_map, ι.inner_map_map]
      rfl
    _ = inner ℝ x y := C.inner_map_map x y
    _ = _ := rfl

private theorem re_inner_real_smul_left
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (r : ℝ) (x y : V) :
    (inner ℂ ((r : ℂ) • x) y).re = r * (inner ℂ x y).re := by
  rw [inner_smul_left, Complex.conj_ofReal, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem re_inner_quarter_turn
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (x y : V) :
    (inner ℂ ((Complex.I : ℂ) • x) y).re = (inner ℂ x y).im := by
  simp only [inner_smul_left, Complex.conj_I, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, neg_zero, zero_mul, neg_mul, one_mul, zero_sub, neg_neg]

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 380000 in
theorem the_same_physical_angular_square_tests_enter_the_original_cylinder_Green_graph :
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
    (∀ v w : V, inner ℝ (includePair v) (includePair w) = (inner ℂ v w).re) ∧
    (∀ v z : V, ∀ y : W, pairGraph (includePair v) y →
      pairGraph y (includePair z) → (v,z) ∈ TB.graph) ∧
    ((∀ R : ℝ, Set.Finite {j : ℕ | freq e j ≤ R}) →
    let dt := (volume : Measure ℝ);
    let L := Lp (α := ℝ) V 2 dt;
    let F := scalarFourierModes b;
    let q := normalWeight freq e;
    let τ := normalTimeFrequency;
    let ang := fun a : ℝ × ℕ => freq e a.2;
    ∀ (δ : ℝ) (T0 Tt Ttt Tww B : L →L[ℂ] L),
      (∀ f : L, (fun a => F (T0 f) a) =ᵐ[ScalarModeMeasure]
        fun a => (q a : ℂ)⁻¹ * F f a) →
      (∀ f : L, (fun a => F (Tt f) a) =ᵐ[ScalarModeMeasure]
        fun a => (Complex.I * (τ a : ℂ) / (q a : ℂ)) * F f a) →
      (∀ f : L, (fun a => F (Ttt f) a) =ᵐ[ScalarModeMeasure]
        fun a => (-((τ a : ℂ)^2) / (q a : ℂ)) * F f a) →
      (∀ f : L, (fun a => F (Tww f) a) =ᵐ[ScalarModeMeasure]
        fun a => ((ang a : ℂ)^2 / (q a : ℂ)) * F f a) →
      (∀ f : L, (fun a => F (B f) a) =ᵐ[ScalarModeMeasure]
        fun a => (normalSymbol δ freq e a / (q a : ℂ)) * F f a) →
      let κ := normalShift δ e;
      let Bo := Tww - Ttt + ((2 * κ : ℝ) : ℂ) • Tt - ((κ ^ 2 : ℝ) : ℂ) • T0;

      ∀ (u ut utt uww : L),
        let I := fun (v : L) (j : ℕ) (ψ : ℝ → ℝ) =>
          ∫ t : ℝ, b.repr (v t) j * (ψ t : ℂ) ∂dt;
        (∀ (j : ℕ) (ψ : ℝ → ℝ), ContDiff ℝ 1 ψ → HasCompactSupport ψ →
          I ut j ψ = -I u j (deriv ψ)) →
        (∀ (j : ℕ) (ψ : ℝ → ℝ), ContDiff ℝ 1 ψ → HasCompactSupport ψ →
          I utt j ψ = -I ut j (deriv ψ)) →
        ∀ mid : ℝ → W,
          (∀ᵐ t ∂dt, pairGraph (includePair (u t)) (mid t) ∧
            pairGraph (mid t) (includePair (uww t))) →
        (∀ᵐ t ∂dt, (u t,uww t) ∈ TB.graph) ∧
        let graphInput := u - utt + uww;
        let driftTest := uww - utt + ((2 * κ : ℝ) : ℂ) • ut - ((κ ^ 2 : ℝ) : ℂ) • u;
        (∀ᵐ a ∂ScalarModeMeasure, F graphInput a = (q a : ℂ) * F u a) ∧
        T0 graphInput = u ∧ Tt graphInput = ut ∧ Ttt graphInput = utt ∧
        Tww graphInput = uww ∧ Bo graphInput = driftTest ∧
        ‖graphInput‖ ≤ ‖u‖ + ‖utt‖ + ‖uww‖ ∧
        ∀ f : L,
          Integrable (fun t => inner ℂ (B f t) (u t)) dt ∧
          Integrable (fun t => inner ℂ (T0 f t) (driftTest t)) dt ∧
          (∫ t : ℝ, inner ℂ (B f t) (u t) ∂dt) =
            ∫ t : ℝ, inner ℂ (T0 f t) (driftTest t) ∂dt) := by
  intro V _ _ _ S _ _ _ H _ _ _ b freq e C ι T hFreq hRotation _hClosed hSym
    W includePair pairGraph hModes TB hTB
  have hPair (x y : V) : inner ℝ (includePair x) (includePair y) = (inner ℂ x y).re :=
    real_color_pairing C ι x y
  have hColorSymm (x a y z : W) (hxa : pairGraph x a) (hyz : pairGraph y z) :
      inner ℝ a y = inner ℝ x z := by
    change inner ℝ a.fst y.fst + inner ℝ a.snd y.snd =
      inner ℝ x.fst z.fst + inner ℝ x.snd z.snd
    rw [hSym x.fst a.fst y.fst z.fst hxa.1 hyz.1, hSym x.snd a.snd y.snd z.snd hxa.2 hyz.2]
  let rotate : W → W := fun x => WithLp.toLp 2 (-x.snd,x.fst)
  have hRotateGraph (x y : W) (hxy : pairGraph x y) : pairGraph (rotate x) (rotate y) := by
    change ((-x.snd,-y.snd) ∈ T.graph) ∧ (x.fst,y.fst) ∈ T.graph
    exact ⟨T.graph.neg_mem hxy.2,hxy.1⟩
  have hRotateInclude (x : V) : includePair ((Complex.I : ℂ) • x) = rotate (includePair x) := by
    change WithLp.toLp 2 (ι (C ((Complex.I : ℂ) • x)).fst, ι (C ((Complex.I : ℂ) • x)).snd) =
      WithLp.toLp 2 (-ι (C x).snd, ι (C x).fst)
    rw [hRotation x]
    change WithLp.toLp 2 (ι (-(C x).snd), ι (C x).fst) =
      WithLp.toLp 2 (-ι (C x).snd, ι (C x).fst)
    rw [map_neg]
  have hSquare (x z : V) (mid : W) (hxm : pairGraph (includePair x) mid)
      (hmz : pairGraph mid (includePair z)) : (x,z) ∈ TB.graph := by
    apply (hTB x z).2
    intro j
    let r : ℝ := (freq e j)^2
    have hCast : (r : ℂ) = (freq e j : ℂ)^2 := Complex.ofReal_pow (freq e j) 2
    obtain ⟨eig,hFirst,hSecond⟩ := hModes j
    have hSecond' : pairGraph eig (includePair ((r : ℂ) • b j)) := by
      rw [hCast]
      exact hSecond
    have hTest (k : V) (m : W) (hkm : pairGraph (includePair k) m)
        (hmk : pairGraph m (includePair ((r : ℂ) • k))) :
        (inner ℂ k z).re = r * (inner ℂ k x).re := by
      calc
        _ = inner ℝ (includePair k) (includePair z) := (hPair k z).symm
        _ = inner ℝ m mid := (hColorSymm _ _ _ _ hkm hmz).symm
        _ = inner ℝ (includePair ((r : ℂ) • k)) (includePair x) :=
          (hColorSymm _ _ _ _ hmk hxm).symm
        _ = _ := (hPair _ _).trans (re_inner_real_smul_left r k x)
    have hRe : (inner ℂ (b j) z).re = r * (inner ℂ (b j) x).re := hTest (b j) eig hFirst hSecond'
    have hFirstI : pairGraph (includePair ((Complex.I : ℂ) • b j)) (rotate eig) := by
      rw [hRotateInclude]
      exact hRotateGraph _ _ hFirst
    have hEquiv : includePair ((r : ℂ) • ((Complex.I : ℂ) • b j)) =
        rotate (includePair ((r : ℂ) • b j)) := by
      calc
        _ = includePair ((Complex.I : ℂ) • ((r : ℂ) • b j)) := by
          rw [smul_smul, smul_smul, mul_comm]
        _ = _ := hRotateInclude _
    have hSecondI : pairGraph (rotate eig) (includePair ((r : ℂ) • ((Complex.I : ℂ) • b j))) := by
      rw [hEquiv]
      exact hRotateGraph _ _ hSecond'
    have hIm : (inner ℂ (b j) z).im = r * (inner ℂ (b j) x).im := by
      simpa only [re_inner_quarter_turn] using
        hTest ((Complex.I : ℂ) • b j) (rotate eig) hFirstI hSecondI
    rw [b.repr_apply_apply, b.repr_apply_apply, ← hCast]
    apply Complex.ext
    · simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using hRe
    · simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using hIm
  run_tac liftM (recordBoundary "SAME_TWO_COLOR_INNER_AND_SQUARE_GRAPH")
  refine ⟨hPair,hSquare,?_⟩
  intro hFinite dt L F q τ ang δ T0 Tt Ttt Tww B hT0 hTt hTtt hTww hB κ Bo
    u0 ut utt uww I ht htt mid hInput
  have hActual : ∀ᵐ t ∂dt, (u0 t,uww t) ∈ TB.graph := by
    filter_upwards [hInput] with t hm
    exact hSquare (u0 t) (uww t) (mid t) hm.1 hm.2
  run_tac liftM (recordBoundary "ACTUAL_ANGULAR_GRAPH_ALMOST_EVERYWHERE")
  refine ⟨hActual,?_⟩
  exact
    OriginalASDWeakCylinderTestsHaveTheirActualGraphAndGreenPairing.the_same_weak_time_and_angular_test_is_an_actual_whole_cylinder_graph_value
      V b freq e TB hTB hFreq hFinite δ T0 Tt Ttt Tww B hT0 hTt hTtt hTww hB
      u0 ut utt uww ht htt hActual

run_cmd recordBoundary "SAME_ACTUAL_FOURIER_GREEN_FORMULA"

end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalSquaredAngularTestsEnterTheSameFourierGreenGraph
