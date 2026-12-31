import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndDataSuppliesTheSameNormalizedCartanSliceInputs

noncomputable section
open Set Filter
open scoped InnerProductSpace BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNormalAngularFrequenciesReadTheActualFirstHessianGraph

universe u v w

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1147:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_23fc255758dd_B1147_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"


open scoped _root_.Topology
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

private abbrev TwoColors (E : Type*) := WithLp 2 (E × E)

private def twoColorGraph {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →ₗ.[ℝ] H) : Submodule ℝ (TwoColors H × TwoColors H) :=
  T.graph.comap ((WithLp.fstₗ 2 ℝ H H).prodMap (WithLp.fstₗ 2 ℝ H H)) ⊓
  T.graph.comap ((WithLp.sndₗ 2 ℝ H H).prodMap (WithLp.sndₗ 2 ℝ H H))

private theorem twoColorGraph_closed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →ₗ.[ℝ] H) (hT : IsClosed (T.graph : Set (H × H))) :
    IsClosed (twoColorGraph T : Set (TwoColors H × TwoColors H)) := by
  have hf : Continuous (fun z : TwoColors H × TwoColors H => (z.1.fst,z.2.fst)) :=
    (((WithLp.fstL 2 ℝ H H).continuous).comp continuous_fst).prodMk
      (((WithLp.fstL 2 ℝ H H).continuous).comp continuous_snd)
  have hs : Continuous (fun z : TwoColors H × TwoColors H => (z.1.snd,z.2.snd)) :=
    (((WithLp.sndL 2 ℝ H H).continuous).comp continuous_fst).prodMk
      (((WithLp.sndL 2 ℝ H H).continuous).comp continuous_snd)
  exact (hT.preimage hf).inter (hT.preimage hs)

private def rotateColors {H : Type*} [Neg H] (x : TwoColors H) : TwoColors H :=
  WithLp.toLp 2 (-x.snd,x.fst)

private theorem twoColorGraph_rotate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →ₗ.[ℝ] H) {x y : TwoColors H} (h : (x,y) ∈ twoColorGraph T) :
    (rotateColors x,rotateColors y) ∈ twoColorGraph T := by
  change (x.fst,y.fst) ∈ T.graph ∧ (x.snd,y.snd) ∈ T.graph at h
  exact ⟨T.graph.neg_mem h.2,h.1⟩

private theorem twoColorGraph_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →ₗ.[ℝ] H)
    (hSym : ∀ x a y z : H, (x,a) ∈ T.graph → (y,z) ∈ T.graph →
      inner ℝ a y = inner ℝ x z)
    {x a y z : TwoColors H} (hxa : (x,a) ∈ twoColorGraph T) (hyz : (y,z) ∈ twoColorGraph T) :
    inner ℝ a y = inner ℝ x z := by
  change (x.fst,a.fst) ∈ T.graph ∧ (x.snd,a.snd) ∈ T.graph at hxa
  change (y.fst,z.fst) ∈ T.graph ∧ (y.snd,z.snd) ∈ T.graph at hyz
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change inner ℝ a.fst y.fst + inner ℝ a.snd y.snd =
    inner ℝ x.fst z.fst + inner ℝ x.snd z.snd
  exact congrArg₂ (· + ·) (hSym _ _ _ _ hxa.1 hyz.1) (hSym _ _ _ _ hxa.2 hyz.2)

private theorem twoColorGraph_hasSum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →ₗ.[ℝ] H) (hClosed : IsClosed (twoColorGraph T : Set (TwoColors H × TwoColors H)))
    {f g : ℕ → TwoColors H} {x y : TwoColors H}
    (hf : HasSum f x) (hg : HasSum g y) (hMem : ∀ j, (f j,g j) ∈ twoColorGraph T) :
    (x,y) ∈ twoColorGraph T := by
  change (x,y) ∈ (twoColorGraph T : Set (TwoColors H × TwoColors H))
  refine hClosed.mem_of_tendsto (Filter.Tendsto.prodMk_nhds hf hg) (Eventually.of_forall ?_)
  intro s
  have hs := (twoColorGraph T).sum_mem (fun j (_ : j ∈ s) => hMem j)
  have hsum : (∑ j ∈ s, (f j,g j)) = (∑ j ∈ s, f j, ∑ j ∈ s, g j) := by
    apply Prod.ext
    · exact map_sum (LinearMap.fst ℝ (TwoColors H) (TwoColors H)) (fun j => (f j,g j)) s
    · exact map_sum (LinearMap.snd ℝ (TwoColors H) (TwoColors H)) (fun j => (f j,g j)) s
  exact hsum ▸ hs

private theorem complex_mode_real_parts
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (a : ℂ) (x : V) :
    a • x = a.re • x + a.im • ((Complex.I : ℂ) • x) := by
  calc
    _ = ((a.re : ℂ) + (a.im : ℂ) * Complex.I) • x :=
      congrArg (fun z : ℂ => z • x) (Complex.re_add_im a).symm
    _ = _ := by rw [add_smul,mul_smul]; rfl

private theorem distinct_complex_modes_real_inner
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (b : HilbertBasis ℕ ℂ V) {i j : ℕ} (hij : i ≠ j) (a d : ℂ) :
    letI : InnerProductSpace ℝ V := InnerProductSpace.complexToReal;
    inner ℝ (a • b i) (d • b j) = 0 := by
  have h : inner ℂ (a • b i) (d • b j) = 0 := by
    rw [inner_smul_left,inner_smul_right,b.orthonormal.2 hij,mul_zero,mul_zero]
  change (inner ℂ (a • b i) (d • b j)).re = 0
  rw [h,Complex.zero_re]

run_cmd recordBoundary "TWO_COLOR_GRAPH_SYMMETRY_AND_CLOSED_SUMS"

private theorem normalized_modes_have_bounded_fourier_synthesis
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (b : HilbertBasis ℕ ℂ V) (freq : ℕ → ℝ) (hNonneg : ∀ j, 0 ≤ freq j)
    (image : ℕ → ℂ →ₗ[ℝ] W)
    (hImageNorm : ∀ j a, ‖image j a‖ = freq j * ‖a‖)
    (hImageOrth : ∀ i j, i ≠ j → ∀ a d, inner ℝ (image i a) (image j d) = 0) :
    ∃ Q : V →L[ℝ] W,
      ‖Q‖ ≤ 1 ∧ (∀ x : V, (∀ j, freq j = 0 → b.repr x j = 0) → ‖Q x‖ = ‖x‖) ∧
      ∀ x : V, HasSum (fun j => (freq j)⁻¹ • image j (b.repr x j)) (Q x) := by
  classical
  letI : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
  let wave (j : ℕ) : ℂ →ₗ[ℝ] V :=
    ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (b j)).restrictScalars ℝ
  let U := WithLp 2 (W × V)
  let mode (j : ℕ) : ℂ →ₗ[ℝ] U :=
    (WithLp.linearEquiv 2 ℝ (W × V)).symm.toLinearMap.comp
      (((freq j)⁻¹ • image j).prod (if freq j = 0 then wave j else 0))
  have hFirst (j : ℕ) (a : ℂ) : (mode j a).fst = (freq j)⁻¹ • image j a := rfl
  have hSecond (j : ℕ) (a : ℂ) :
      (mode j a).snd = if freq j = 0 then a • b j else 0 := by
    change (if freq j = 0 then wave j else 0) a = _
    by_cases hj : freq j = 0
    · simp [hj,wave]
    · simp [hj]
  have hFirstNorm (j : ℕ) (a : ℂ) (hj : freq j ≠ 0) : ‖(mode j a).fst‖ = ‖a‖ := by
    rw [hFirst,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (hNonneg j)),
      hImageNorm,← mul_assoc,inv_mul_cancel₀ hj,one_mul]
  have hNorm (j : ℕ) (a : ℂ) : ‖mode j a‖ = ‖a‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    by_cases hj : freq j = 0
    · rw [hFirst,hSecond,ite_eq_left hj,hj,inv_zero,zero_smul,norm_zero,norm_smul,
        b.orthonormal.norm_eq_one,mul_one]
      ring
    · rw [hFirstNorm j a hj,hSecond,ite_eq_right hj,norm_zero]
      ring
  let listed (j : ℕ) : ℂ →ₗᵢ[ℝ] U :=
    { toLinearMap := mode j
      norm_map' := hNorm j }
  have hFamily : OrthogonalFamily ℝ (fun _ : ℕ => ℂ) listed := by
    intro i j hij a d
    change inner ℝ (mode i a) (mode j d) = 0
    rw [WithLp.prod_inner_apply]
    change inner ℝ (mode i a).fst (mode j d).fst +
      inner ℝ (mode i a).snd (mode j d).snd = 0
    rw [hFirst,hFirst,real_inner_smul_left,real_inner_smul_right,
      hImageOrth i j hij, mul_zero,mul_zero,zero_add,hSecond,hSecond]
    split_ifs
    · exact distinct_complex_modes_real_inner b hij a d
    · exact inner_zero_right _ 
    · exact inner_zero_left _
    · exact inner_zero_left _
  let fromLp : V →L[ℝ] U :=
    hFamily.linearIsometry.toContinuousLinearMap.comp (b.repr.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ)
  let Q : V →L[ℝ] W := (WithLp.fstL 2 ℝ W V).comp fromLp
  have hFromNorm (x : V) : ‖fromLp x‖ = ‖x‖ :=
    (hFamily.linearIsometry.norm_map (b.repr x)).trans (b.repr.norm_map x)
  have hFromSum (x : V) : HasSum (fun j => mode j (b.repr x j)) (fromLp x) :=
    hFamily.hasSum_linearIsometry (b.repr x)
  refine ⟨Q,ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_,?_,?_⟩
  · intro x
    change ‖(fromLp x).fst‖ ≤ 1 * ‖x‖
    rw [one_mul,← hFromNorm x]
    exact WithLp.norm_fst_le W (fromLp x)
  · intro x hx
    have hZero (j : ℕ) : (mode j (b.repr x j)).snd = 0 := by
      rw [hSecond]
      split_ifs with hj
      · rw [hx j hj,zero_smul]
      · rfl
    have hs : HasSum (fun j => (mode j (b.repr x j)).snd) (fromLp x).snd :=
      (WithLp.sndL 2 ℝ W V).hasSum (hFromSum x)
    have hsZero : HasSum (fun _ : ℕ => (0 : V)) (fromLp x).snd :=
      (funext hZero) ▸ hs
    have hAux : (fromLp x).snd = 0 := hsZero.unique hasSum_zero
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖(fromLp x).fst‖^2 = ‖x‖^2
    have he := WithLp.prod_norm_sq_eq_of_L2 (fromLp x)
    rw [hFromNorm,hAux,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero] at he
    exact he.symm
  · intro x
    have hf : HasSum (fun j => (mode j (b.repr x j)).fst) (Q x) :=
      (WithLp.fstL 2 ℝ W V).hasSum (hFromSum x)
    exact (funext (fun j => hFirst j (b.repr x j))) ▸ hf

run_cmd recordBoundary "NORMALIZED_ORTHOGONAL_MODE_SYNTHESIS"


set_option linter.unusedTactic false in
private theorem actual_color_mode_images
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →ₗ.[ℝ] H) (b : HilbertBasis ℕ ℂ V) (freq : ℕ → ℝ) (hNonneg : ∀ j, 0 ≤ freq j)
    (hSym : ∀ x a y z : H, (x,a) ∈ T.graph → (y,z) ∈ T.graph →
      inner ℝ a y = inner ℝ x z) :
    letI : InnerProductSpace ℝ V := InnerProductSpace.complexToReal;
    ∀ (embedding : V →ₗᵢ[ℝ] TwoColors H),
      (∀ x : V, embedding (Complex.I • x) = rotateColors (embedding x)) →
      (∀ j : ℕ, ∃ h : TwoColors H, (embedding (b j),h) ∈ twoColorGraph T ∧
        (h,embedding (((freq j : ℂ)^2) • b j)) ∈ twoColorGraph T) →
      ∃ image : ℕ → ℂ →ₗ[ℝ] TwoColors H,
        (∀ j a, ‖image j a‖ = freq j * ‖a‖) ∧
        (∀ i j, i ≠ j → ∀ a d, inner ℝ (image i a) (image j d) = 0) ∧
        (∀ j (a : ℂ), (embedding (a • b j),image j a) ∈ twoColorGraph T) ∧
        (∀ j (a : ℂ), (image j a,embedding ((freq j)^2 • (a • b j))) ∈ twoColorGraph T) := by
  letI : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
  intro embedding hIncRotation hMode
  let W := TwoColors H
  let G := twoColorGraph T
  choose m hM using hMode
  have hFirst (j : ℕ) : (embedding (b j),m j) ∈ G := (hM j).1
  have hSecond (j : ℕ) : (m j,embedding ((freq j)^2 • b j)) ∈ G := by
    have hm : (m j,embedding (((freq j : ℂ)^2) • b j)) ∈ G := (hM j).2
    change (m j,embedding ((↑((freq j)^2) : ℂ) • b j)) ∈ G
    rw [Complex.ofReal_pow]
    exact hm
  run_tac liftM (recordBoundary "ACTUAL_ORIGINAL_MODE_PAIR")
  have hFirstRot (j : ℕ) : (embedding (Complex.I • b j),rotateColors (m j)) ∈ G := by
    rw [hIncRotation]
    exact twoColorGraph_rotate T (hFirst j)
  have hSecondRot (j : ℕ) :
      (rotateColors (m j),embedding ((freq j)^2 • (Complex.I • b j))) ∈ G := by
    rw [smul_comm ((freq j)^2) Complex.I, hIncRotation]
    exact twoColorGraph_rotate T (hSecond j)
  run_tac liftM (recordBoundary "EXACT_FIRST_AND_SECOND_ROTATED_MODE")
  let image (j : ℕ) : ℂ →ₗ[ℝ] W :=
    Complex.reCLM.toLinearMap.smulRight (m j) +
      Complex.imCLM.toLinearMap.smulRight (rotateColors (m j))
  have hFirstImage (j : ℕ) (a : ℂ) : (embedding (a • b j),image j a) ∈ G := by
    have hEmb : embedding (a • b j) =
        a.re • embedding (b j) + a.im • embedding (Complex.I • b j) :=
      (congrArg embedding (complex_mode_real_parts a (b j))).trans
        ((embedding.map_add _ _).trans
          (congrArg₂ (· + ·) (embedding.map_smul a.re _) (embedding.map_smul a.im _)))
    rw [hEmb]
    exact G.add_mem (G.smul_mem a.re (hFirst j)) (G.smul_mem a.im (hFirstRot j))
  run_tac liftM (recordBoundary "EXACT_FIRST_GRAPH_FOR_COMPLEX_COEFFICIENT")
  have hSecondImage (j : ℕ) (a : ℂ) :
      (image j a, embedding ((freq j)^2 • (a • b j))) ∈ G := by
    have hExpand : (freq j)^2 • (a • b j) =
        a.re • ((freq j)^2 • b j) + a.im • ((freq j)^2 • (Complex.I • b j)) := by
      rw [complex_mode_real_parts a (b j),smul_add]
      exact congrArg₂ (· + ·) (smul_comm _ _ _) (smul_comm _ _ _)
    have hEmb : embedding ((freq j)^2 • (a • b j)) =
        a.re • embedding ((freq j)^2 • b j) +
          a.im • embedding ((freq j)^2 • (Complex.I • b j)) :=
      (congrArg embedding hExpand).trans
        ((embedding.map_add _ _).trans
          (congrArg₂ (· + ·) (embedding.map_smul a.re _) (embedding.map_smul a.im _)))
    rw [hEmb]
    exact G.add_mem (G.smul_mem a.re (hSecond j)) (G.smul_mem a.im (hSecondRot j))
  run_tac liftM (recordBoundary "EXACT_SECOND_GRAPH_FOR_COMPLEX_COEFFICIENT")
  have hInner (i j : ℕ) (a d : ℂ) : inner ℝ (image i a) (image j d) =
      inner ℝ (a • b i) ((freq j)^2 • (d • b j)) :=
    (twoColorGraph_inner T hSym (hFirstImage i a) (hSecondImage j d)).trans
      (embedding.inner_map_map _ _)
  have hNorm (j : ℕ) (a : ℂ) : ‖image j a‖ = freq j * ‖a‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (hNonneg j) (norm_nonneg _))).mp
    calc
      ‖image j a‖^2 = inner ℝ (image j a) (image j a) :=
        (real_inner_self_eq_norm_sq _).symm
      _ = inner ℝ (a • b j) ((freq j)^2 • (a • b j)) := hInner j j a a
      _ = (freq j * ‖a‖)^2 := by
        rw [real_inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,
          b.orthonormal.norm_eq_one,mul_one,mul_pow]
  have hOrth (i j : ℕ) (hij : i ≠ j) (a d : ℂ) :
      inner ℝ (image i a) (image j d) = 0 := by
    rw [hInner i j a d,real_inner_smul_right,distinct_complex_modes_real_inner b hij a d,mul_zero]
  exact ⟨image,hNorm,hOrth,hFirstImage,hSecondImage⟩

run_cmd recordBoundary "ACTUAL_PHYSICAL_ANGULAR_MODE_IMAGES"


set_option linter.unusedTactic false in
theorem the_actual_angular_first_graph_is_read_by_the_same_frequency_factor :
∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (S : Type v) [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
    (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H],
  ∀ (b : HilbertBasis ℕ ℂ V) (freq : ℕ → ℝ)
    (C : V ≃ₗᵢ[ℝ] WithLp 2 (S × S)) (ι : S →ₗᵢ[ℝ] H) (T : H →ₗ.[ℝ] H),
    (∀ j : ℕ, 0 ≤ freq j) →
    (∀ x : V, C ((Complex.I : ℂ) • x) = WithLp.toLp 2 (-(C x).snd,(C x).fst)) →
    IsClosed (T.graph : Set (H × H)) →
    (∀ x a y z : H, (x,a) ∈ T.graph → (y,z) ∈ T.graph →
      inner ℝ a y = inner ℝ x z) →
    let W := WithLp 2 (H × H);
    let includePair : V → W := fun v => WithLp.toLp 2 (ι (C v).fst, ι (C v).snd);
    let pairGraph : W → W → Prop := fun x y =>
      (x.fst,y.fst) ∈ T.graph ∧ (x.snd,y.snd) ∈ T.graph;
    (∀ j : ℕ, ∃ h : W, pairGraph (includePair (b j)) h ∧
      pairGraph h (includePair (((freq j : ℂ)^2) • b j))) →
    ∃ Q : V →L[ℝ] W,
      ‖Q‖ ≤ 1 ∧
      (∀ v : V, (∀ j : ℕ, freq j = 0 → b.repr v j = 0) → ‖Q v‖ = ‖v‖) ∧
      (∀ u w : V, (∀ j : ℕ, b.repr w j = (freq j : ℂ) * b.repr u j) →
        pairGraph (includePair u) (Q w) ∧ ‖Q w‖ = ‖w‖) ∧
      ∀ u w z : V,
        (∀ j : ℕ, b.repr w j = (freq j : ℂ) * b.repr u j) →
        (∀ j : ℕ, b.repr z j = ((freq j : ℂ)^2) * b.repr u j) →
        pairGraph (Q w) (includePair z)

:= by
  classical
  intro V _ _ _ S _ _ _ H _ _ _ b freq C ι T hNonneg hImag hClosed hSym W includePair
    pairGraph hMode
  letI : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
  let embedding : V →ₗᵢ[ℝ] W := (ι.withLpProdMap 2 ι).comp C.toLinearIsometry
  let G := twoColorGraph T
  have hG : IsClosed (G : Set (W × W)) := twoColorGraph_closed T hClosed
  have hIncRotation (x : V) : embedding (Complex.I • x) = rotateColors (embedding x) := by
    calc
      _ = (ι.withLpProdMap 2 ι) (WithLp.toLp 2 (-(C x).snd,(C x).fst)) :=
        congrArg (ι.withLpProdMap 2 ι) (hImag x)
      _ = _ := by
        apply WithLp.ofLp_injective 2
        exact Prod.ext (map_neg ι _) rfl
  run_tac liftM (recordBoundary "SAME_REAL_ISOMETRIC_COLOR_INCLUSION")
  obtain ⟨image,hNorm,hOrth,hFirstImage,hSecondImage⟩ :=
    actual_color_mode_images T b freq hNonneg hSym embedding hIncRotation hMode
  obtain ⟨Q,hQ,hIsometry,hQSum⟩ :=
    normalized_modes_have_bounded_fourier_synthesis b freq hNonneg image hNorm hOrth
  run_tac liftM (recordBoundary "ACTUAL_NORMALIZED_MODE_IMAGES")
  have hIncluded (x : V) : HasSum (fun j => embedding (b.repr x j • b j)) (embedding x) :=
    embedding.toContinuousLinearMap.hasSum (b.hasSum_repr x)
  have hImageSum (x w : V) (hw : ∀ j, b.repr w j = (freq j : ℂ) * b.repr x j) :
      HasSum (fun j => image j (b.repr x j)) (Q w) := by
    have hAt (j : ℕ) : (freq j)⁻¹ • image j (b.repr w j) = image j (b.repr x j) := by
      by_cases hj : freq j = 0
      · rw [hj,inv_zero,zero_smul]
        symm
        apply norm_eq_zero.mp
        rw [hNorm,hj,zero_mul]
      · rw [hw j]
        change (freq j)⁻¹ • image j (freq j • b.repr x j) = _
        rw [map_smul,smul_smul,inv_mul_cancel₀ hj,one_smul]
    simpa only [hAt] using hQSum w
  refine ⟨Q,hQ,hIsometry,?_,?_⟩
  · intro x w hw
    have hIn : (embedding x,Q w) ∈ G :=
      twoColorGraph_hasSum T hG (hIncluded x) (hImageSum x w hw)
        (fun j => hFirstImage j (b.repr x j))
    exact ⟨hIn,hIsometry w (fun j hz => by rw [hw j,hz,Complex.ofReal_zero,zero_mul])⟩
  · intro x w z hw hz
    have hFinite (j : ℕ) : (image j (b.repr x j),embedding (b.repr z j • b j)) ∈ G := by
      rw [hz j,mul_smul,← Complex.ofReal_pow]
      exact hSecondImage j (b.repr x j)
    exact twoColorGraph_hasSum T hG (hImageSum x w hw) (hIncluded z) hFinite

run_cmd recordBoundary "SAME_FIRST_AND_SQUARE_GRAPH_LIMITS"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDNormalAngularFrequenciesReadTheActualFirstHessianGraph
