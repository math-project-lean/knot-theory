import KnotHolonomy.ProofExecution20261113.OriginalSphereCollarReturnsTheActualPhysicalWeakHessian
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallNeumannSolutionHasItsPhysicalMixedBoundaryJets
import KnotHolonomy.ProofExecution20261113.OriginalPositiveHalfWeakDirectionalJetHasFiniteSmoothProductRule

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalNeumannBoundaryJetsReturnToTheSamePhysicalCartesianChart

open scoped BigOperators

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B1007:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_THREE_PUBLISHED_CARTESIAN_JET_PARENTS"

private abbrev X := S4StereographicMetric.E4
private abbrev b := S4StereographicMetric.basis
private abbrev vol : Measure X := volume
private abbrev res (O : Set X) := vol.restrict O
private abbrev CX := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev d {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (u : X → Y) (i : Fin 4) (x : X) := fderiv ℝ u x (b i)

private abbrev Weak (O : Set X) (u : X → ℝ) (g : Fin 4 → X → ℝ) : Prop :=
  ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
    ∀ i : Fin 4, (∫ x, g i x * φ x ∂res O) = -(∫ x, u x * d φ i x ∂res O)

private theorem basis_read (x : X) : (∑ i : Fin 4, inner ℝ x (b i) • b i) = x := by
  have he (i : Fin 4) : inner ℝ x (b i) = inner ℝ (b i) x := real_inner_comm (b i) x
  simp only [he]
  simpa only [EuclideanSpace.basisFun_apply, b, S4StereographicMetric.basis] using
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr' x

private theorem basis_eval {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : X →L[ℝ] Y) (x : X) : (∑ j : Fin 4, inner ℝ x (b j) • D (b j)) = D x := by
  conv_rhs => rw [← basis_read x]
  simp only [map_sum, map_smul]

private theorem test_mem {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) (hK : HasCompactSupport φ) :
    MemLp φ 2 μ ∧ ∀ j : Fin 4, MemLp (d φ j) 2 μ := by
  refine ⟨hφ.continuous.memLp_of_hasCompactSupport hK, fun j => ?_⟩
  have h : Continuous (d φ j) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  exact h.memLp_of_hasCompactSupport (HasCompactSupport.fderiv_apply ℝ hK (b j))

private theorem zero_off_tsupport {Y : Type} [Zero Y] {u : X → Y} {s : Set X}
    (h : tsupport u ⊆ s) {x : X} (hx : x ∉ s) : u x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun hx' => hx (h hx'))

private theorem plateau {A O : Set X} (hA : IsCompact A) (hO : IsOpen O) (hAO : A ⊆ O) :
    ∃ χ : X → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧
      ∀ z ∈ A, χ z = 1 ∧ ∀ i : Fin 4, d χ i z = 0 := by
  obtain ⟨K, hK, hAK, hKO⟩ := exists_compact_between hA hO hAO
  obtain ⟨ρ, hSupport, hρ, hRange⟩ := isOpen_interior.exists_contDiff_support_eq (E := X) (n := ⊤)
    (s := interior K)
  have hPositive (x : X) (hx : x ∈ A) : 0 < ρ x := by
    have hne : ρ x ≠ 0 := by
      have h := hAK hx
      rw [← hSupport] at h
      exact h
    exact lt_of_le_of_ne (hRange (Set.mem_range_self x)).1 hne.symm
  obtain ⟨ε, hε, hεA⟩ : ∃ ε > (0 : ℝ), ∀ x ∈ A, ε ≤ ρ x := by
    rcases eq_empty_or_nonempty A with h | h
    · exact ⟨1, zero_lt_one, fun x hx => by simp [h] at hx⟩
    · obtain ⟨a, ha, hmin⟩ := hA.exists_isMinOn h hρ.continuous.continuousOn
      exact ⟨ρ a, hPositive a ha, fun x hx => hmin hx⟩
  let arg (x : X) := 4 * ρ x / ε - 1
  let χ (x : X) := Real.smoothTransition (arg x)
  have hArg : ContDiff ℝ ∞ arg := ((contDiff_const.mul hρ).div_const ε).sub contDiff_const
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp hArg
  have hχK : tsupport χ ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hn
    have hρ0 : ρ x = 0 := Function.notMem_support.mp (by
      rw [hSupport]
      exact fun h => hn (interior_subset h))
    exact hx (Real.smoothTransition.zero_of_nonpos (by simp [arg, hρ0]))
  refine ⟨χ, hχ, hK.of_isClosed_subset (isClosed_tsupport χ) hχK, hχK.trans hKO, ?_⟩
  intro z hz
  have hOne (x : X) (hx : ε / 2 < ρ x) : χ x = 1 := by
    apply Real.smoothTransition.one_of_one_le
    dsimp [arg]
    have h := (le_div_iff₀ hε).mpr (show (2 : ℝ) * ε ≤ 4 * ρ x by linarith)
    linarith
  have hz' : ε / 2 < ρ z := lt_of_lt_of_le (half_lt_self hε) (hεA z hz)
  have hNear : χ =ᶠ[𝓝 z] Function.const X (1 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const hρ.continuous).mem_nhds hz'] with y hy
    exact hOne y hy
  refine ⟨hOne z hz', fun i => ?_⟩
  change fderiv ℝ χ z (b i) = 0
  rw [hNear.fderiv_eq, fderiv_const]
  rfl


private theorem integrable_of_restrict_of_zero {G : Type} [NormedAddCommGroup G]
    {f : X → G} {s : Set X} (hs : MeasurableSet s)
    (hi : Integrable f ((volume : Measure X).restrict s))
    (hz : ∀ x ∉ s, f x = 0) : Integrable f volume := by
  have hIndicator := (integrable_indicator_iff hs).2 hi
  exact hIndicator.congr (Eventually.of_forall fun x => by
    by_cases hx : x ∈ s
    · simp [hx]
    · simp [hx, hz x hx])


private def coordinate : Fin 2 × Fin 2 := (0, 0)

private def unitC : CX := EuclideanSpace.single coordinate 1

private def embed : ℝ →L[ℝ] CX := (ContinuousLinearMap.id ℝ ℝ).smulRight unitC

private def readComplex : CX →L[ℝ] ℂ :=
  (PiLp.proj 2 (fun _ : Fin 2 × Fin 2 => ℂ) (𝕜 := ℂ) coordinate).restrictScalars ℝ

private def readReal : CX →L[ℝ] ℝ := Complex.reCLM.comp readComplex

private def readImag : CX →L[ℝ] ℝ := Complex.imCLM.comp readComplex

private theorem embed_pairing (u : ℝ) (v : CX) :
    inner ℂ (embed u) v = (u : ℂ) * readComplex v := by
  change inner ℂ (u • unitC) v = _
  rw [← algebraMap_smul ℂ u unitC]
  change inner ℂ ((u : ℂ) • unitC) v = _
  rw [inner_smul_left (𝕜 := ℂ) unitC v (u : ℂ)]
  simp [unitC, EuclideanSpace.inner_single_left, readComplex]

private theorem read_embed (u : ℝ) : readReal (embed u) = u := by
  change Complex.re (readComplex (u • unitC)) = u
  rw [map_smul]
  simp [unitC, readComplex, Algebra.smul_def]

private theorem d_comp_clm {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : X → G} (hf : ContDiff ℝ ∞ f) (L : G →L[ℝ] H) (i : Fin 4) (x : X) :
    d (L ∘ f) i x = L (d f i x) := by
  have hdf : HasFDerivAt f (fderiv ℝ f x) x :=
    (hf.differentiable (by simp) x).hasFDerivAt
  exact congrArg (fun T : X →L[ℝ] H => T (S4StereographicMetric.basis i))
    (L.hasFDerivAt.comp x hdf).fderiv

private theorem split_complex_tests {O : Set X} {f : X → ℝ} {w : Fin 4 → X → ℝ}
    (hReal : ∀ (i : Fin 4) (φ : X → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ O → Integrable (fun x => w i x * φ x) volume ∧
      Integrable (fun x => f x * d φ i x) volume ∧
      (∫ x, w i x * φ x) = -(∫ x, f x * d φ i x)) :
    ∀ (i : Fin 4) (φ : X → CX), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      Integrable (fun x => inner ℂ (embed (w i x)) (φ x)) volume ∧
      Integrable (fun x => inner ℂ (embed (f x)) (d φ i x)) volume ∧
      (∫ x, inner ℂ (embed (w i x)) (φ x)) = -(∫ x, inner ℂ (embed (f x)) (d φ i x)) := by
  intro i φ hφ hc hs
  let re := readReal ∘ φ
  let im := readImag ∘ φ
  obtain ⟨hLRe, hRRe, hRe⟩ := hReal i re (readReal.contDiff.comp hφ)
    (hc.comp_left readReal.map_zero) ((tsupport_comp_subset readReal.map_zero φ).trans hs)
  obtain ⟨hLIm, hRIm, hIm⟩ := hReal i im (readImag.contDiff.comp hφ)
    (hc.comp_left readImag.map_zero) ((tsupport_comp_subset readImag.map_zero φ).trans hs)
  have hExpand (u : ℝ) (v : CX) :
      inner ℂ (embed u) v = (↑(u * readReal v) : ℂ) + Complex.I * ↑(u * readImag v) := by
    rw [embed_pairing]
    apply Complex.ext <;>
      simp [readReal, readImag, Complex.mul_re, Complex.mul_im]
  have hLeft : (fun x => inner ℂ (embed (w i x)) (φ x)) =
      fun x => (↑(w i x * re x) : ℂ) + Complex.I * ↑(w i x * im x) := by
    funext x
    exact hExpand _ _
  have hRight : (fun x => inner ℂ (embed (f x)) (d φ i x)) =
      fun x => (↑(f x * d re i x) : ℂ) + Complex.I * ↑(f x * d im i x) := by
    funext x
    rw [d_comp_clm hφ readReal, d_comp_clm hφ readImag]
    exact hExpand _ _
  rw [hLeft, hRight]
  have hLReC : Integrable (fun x => (↑(w i x * re x) : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hLRe
  have hLImC : Integrable (fun x => Complex.I * ↑(w i x * im x)) volume :=
    (Complex.ofRealCLM.integrable_comp hLIm).const_mul Complex.I
  have hRReC : Integrable (fun x => (↑(f x * d re i x) : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hRRe
  have hRImC : Integrable (fun x => Complex.I * ↑(f x * d im i x)) volume :=
    (Complex.ofRealCLM.integrable_comp hRIm).const_mul Complex.I
  refine ⟨hLReC.add hLImC, hRReC.add hRImC, ?_⟩
  rw [integral_add hLReC hLImC, integral_add hRReC hRImC,
    integral_const_mul, integral_const_mul]
  simp only [integral_complex_ofReal, hRe, hIm, Complex.ofReal_neg]
  ring


private theorem weak_full_tests {O : Set X} (hO : IsOpen O) {f : X → ℝ} {g : Fin 4 → X → ℝ}
    (hf : MemLp f 2 (res O)) (hg : ∀ i, MemLp (g i) 2 (res O)) (hW : Weak O f g) :
    ∀ (i : Fin 4) (φ : X → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ O → Integrable (fun x => g i x * φ x) vol ∧
      Integrable (fun x => f x * d φ i x) vol ∧
      (∫ x, g i x * φ x ∂vol) = -(∫ x, f x * d φ i x ∂vol) := by
  intro i φ hφ hK hSupp
  have hφD : tsupport (d φ i) ⊆ O := (tsupport_fderiv_apply_subset ℝ (b i)).trans hSupp
  have hzL (x : X) (hx : x ∉ O) : g i x * φ x = 0 := by rw [zero_off_tsupport hSupp hx, mul_zero]
  have hzR (x : X) (hx : x ∉ O) : f x * d φ i x = 0 := by rw [zero_off_tsupport hφD hx, mul_zero]
  obtain ⟨hL, hR⟩ := test_mem (μ := res O) hφ hK
  refine ⟨integrable_of_restrict_of_zero hO.measurableSet ((hg i).integrable_mul hL) hzL,
    integrable_of_restrict_of_zero hO.measurableSet (hf.integrable_mul (hR i)) hzR, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzL, ← setIntegral_eq_integral_of_forall_compl_eq_zero hzR]
  exact hW φ hφ hK hSupp i

private abbrev L2Approx (μ : Measure X) (a : ℕ → X → ℝ) (f : X → ℝ) : Prop :=
  (∀ k, MemLp (a k) 2 μ) ∧ MemLp f 2 μ ∧
    Tendsto (fun k => eLpNorm (fun x => a k x - f x) 2 μ) atTop (𝓝 0)

private theorem read_real_approx (A : ℕ → Lp CX 2 vol) (T : Lp CX 2 vol)
    (hLim : Tendsto A atTop (𝓝 T)) (a : ℕ → X → CX) (f : X → CX)
    (ha : ∀ k, (A k : X → CX) =ᵐ[vol] a k) (hf : (T : X → CX) =ᵐ[vol] f) :
    L2Approx vol (fun k x => readReal (a k x)) (fun x => readReal (f x)) := by
  let l := readReal.compLpL (p := (2 : ℝ≥0∞)) (μ := vol)
  have hT : Tendsto (fun n => l (A n)) atTop (𝓝 (l T)) := (l.continuous.tendsto T).comp hLim
  have hFa : ∀ k, (l (A k) : X → ℝ) =ᵐ[vol] fun x => readReal (a k x) := fun k =>
    (readReal.coeFn_compLp' (A k)).trans ((ha k).mono (fun x hx => congrArg readReal hx))
  have hFf : (l T : X → ℝ) =ᵐ[vol] fun x => readReal (f x) :=
    (readReal.coeFn_compLp' T).trans (hf.mono (fun x hx => congrArg readReal hx))
  refine ⟨fun k => MemLp.ae_eq (hFa k) (Lp.memLp _), MemLp.ae_eq hFf (Lp.memLp _), ?_⟩
  have hEq (k : ℕ) : eLpNorm (fun x => readReal (a k x) - readReal (f x)) 2 vol =
      edist (l (A k)) (l T) := by
    rw [Lp.edist_def]
    exact eLpNorm_congr_ae ((hFa k).symm.sub hFf.symm)
  simpa only [hEq] using tendsto_iff_edist_tendsto_0.mp hT

private theorem local_real_approx {O : Set X} (hO : IsOpen O) {f : X → ℝ} {g : Fin 4 → X → ℝ}
    (hf : MemLp f 2 (res O)) (hg : ∀ i, MemLp (g i) 2 (res O)) (hW : Weak O f g)
    (χ : X → ℝ) (hχ : ContDiff ℝ ∞ χ) (hK : HasCompactSupport χ) (hSupp : tsupport χ ⊆ O) :
    ∃ a : ℕ → X → ℝ, (∀ n, ContDiff ℝ ∞ (a n)) ∧
      L2Approx vol a (fun x => χ x * f x) ∧
      ∀ i : Fin 4, L2Approx vol (fun n => d (a n) i)
        (fun x => χ x * g i x + d χ i x * f x) := by
  have hLocal (i : Fin 4) (K : Set X) (_ : IsCompact K) (hKO : K ⊆ O) :
      MemLp (embed ∘ f) 2 (res K) ∧ MemLp (embed ∘ g i) 2 (res K) := by
    have h := Measure.restrict_mono (μ := vol) hKO le_rfl
    exact ⟨(hf.mono_measure h).continuousLinearMap_comp embed,
      ((hg i).mono_measure h).continuousLinearMap_comp embed⟩
  obtain ⟨hu,hv,A,Av,Ag,δ,_,hA,_,hV,hG⟩ :=
    S4FourCoordinateSmoothGraphApproximation.four_coordinate_compact_localized_weak_graph_has_smooth_approximation
      O (embed ∘ f) (fun i => embed ∘ g i) hO hLocal
      (split_complex_tests (weak_full_tests hO hf hg hW)) χ hχ hK hSupp
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have hεT : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let a (n : ℕ) (x : X) := readReal (A (ε n) x)
  have hsA (n : ℕ) := (hA (ε n) (hε n)).1
  have hDA (n : ℕ) (i : Fin 4) (x : X) : d (a n) i x = readReal (d (A (ε n)) i x) :=
    d_comp_clm (hsA n) readReal i x
  refine ⟨a, fun n => readReal.contDiff.comp (hsA n), ?_, fun i => ?_⟩
  · have hBase := read_real_approx (fun n => Av (ε n)) (hu.toLp _)
      (hV.comp hεT) (fun n => A (ε n)) _ (fun n => (hA (ε n) (hε n)).2.2.2.1)
      hu.coeFn_toLp
    simpa only [a, Function.comp_apply, map_smul, read_embed, smul_eq_mul] using hBase
  · have hBase := read_real_approx (fun n => Ag i (ε n)) ((hv i).toLp _)
      ((hG i).comp hεT) (fun n => d (A (ε n)) i) _
      (fun n => (hA (ε n) (hε n)).2.2.2.2 i) (hv i).coeFn_toLp
    have hDfun : (fun n => d (a n) i) = (fun n x => readReal (d (A (ε n)) i x)) :=
      funext (fun n => funext (hDA n i))
    rw [hDfun]
    simpa only [Function.comp_apply, map_add, map_smul,
      read_embed, smul_eq_mul] using hBase


private theorem squeeze_zero {f g : ℕ → ℝ≥0∞} (hg : Tendsto g atTop (𝓝 0)) (h : ∀ n, f n ≤ g n) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg (fun _ => zero_le) h

private theorem scale_zero {f : ℕ → ℝ≥0∞} (hf : Tendsto f atTop (𝓝 0)) (c : ℝ) :
    Tendsto (fun n => ENNReal.ofReal c * f n) atTop (𝓝 0) := by
  simpa only [mul_zero] using ENNReal.Tendsto.const_mul hf
    (a := ENNReal.ofReal c) (Or.inr ENNReal.ofReal_ne_top)

private theorem bounded_product {m : Measure X} {f a : X → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : MemLp f 2 m) (ha : AEStronglyMeasurable a m)
    (hBound : ∀ᵐ z ∂m, |a z| ≤ C) :
    MemLp (fun z => f z * a z) 2 m ∧
      eLpNorm (fun z => f z * a z) 2 m ≤ ENNReal.ofReal C * eLpNorm f 2 m := by
  have hMeas := hf.aestronglyMeasurable.mul ha
  have hb : ∀ᵐ z ∂m, ‖f z * a z‖ ≤ ‖(C • f) z‖ := by
    filter_upwards [hBound] with z hz
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC, norm_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
  have hN := eLpNorm_mono_ae (p := 2) hMeas hb
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hC] at hN
  exact ⟨(hf.const_smul C).mono hMeas hb, hN⟩


private theorem pairing_value {m : Measure X} {f a : X → ℝ}
    (hf : MemLp f 2 m) (ha : MemLp a 2 m) :
    inner ℝ (ha.toLp a) (hf.toLp f) = ∫ x, f x * a x ∂m := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, ha.coeFn_toLp] with x hx hy
  change hf.toLp f x * ha.toLp a x = _
  rw [hx, hy]

private theorem pairing_limit {m : Measure X} {g : ℕ → X → ℝ} {f a : X → ℝ}
    (hg : ∀ k, MemLp (g k) 2 m) (hf : MemLp f 2 m) (ha : MemLp a 2 m)
    (h : Tendsto (fun k => eLpNorm (fun x => g k x - f x) 2 m) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, g k x * a x ∂m) atTop (𝓝 (∫ x, f x * a x ∂m)) := by
  let G (k : ℕ) := (hg k).toLp (g k)
  let F := hf.toLp f
  have hEdist : (fun k => edist (G k) F) =
      (fun k => eLpNorm (fun x => g k x - f x) 2 m) := by
    funext k
    exact Lp.edist_toLp_toLp (g k) f (hg k) hf
  have hLp : Tendsto G atTop (𝓝 F) := by
    apply tendsto_iff_edist_tendsto_0.mpr
    rw [hEdist]
    exact h
  have hPair := ((innerSL ℝ (ha.toLp a)).continuous.tendsto F).comp hLp
  change Tendsto (fun k => inner ℝ (ha.toLp a) (G k)) atTop
    (𝓝 (inner ℝ (ha.toLp a) F)) at hPair
  simpa only [F, G, pairing_value] using hPair


private abbrev onb := EuclideanSpace.basisFun (Fin 4) ℝ
private theorem onb_apply (i : Fin 4) : onb i = b i := by
  rw [onb, EuclideanSpace.basisFun_apply]
  rfl

private theorem b_norm (i : Fin 4) : ‖b i‖ = 1 := by
  rw [← onb_apply]
  exact onb.orthonormal.norm_eq_one i

private theorem inner_b (i j : Fin 4) :
    inner ℝ (b i) (b j) = if i = j then 1 else 0 := by
  simpa only [onb_apply] using orthonormal_iff_ite.mp onb.orthonormal i j


private theorem classical_weak {Q V : Set X} (hQ : IsOpen Q) (hV : IsOpen V) (hPU : Q ⊆ V) {f : X → ℝ}
    (hf : ContDiffOn ℝ ∞ f V) (hLf : MemLp f 2 (res Q))
    (hLd : ∀ j : Fin 4, MemLp (d f j) 2 (res Q)) : Weak Q f (d f) := by
  intro φ hφ hComp hSupp j
  let q (z : X) := f z * φ z
  have hqSupport : Function.support q ⊆ tsupport φ := by
    intro x hx
    by_contra h
    have hφ0 : φ x = 0 := Function.notMem_support.mp (fun he => h (subset_closure he))
    exact hx (show f x * φ x = 0 by rw [hφ0, mul_zero])
  have hqTs : tsupport q ⊆ tsupport φ := closure_minimal hqSupport (isClosed_tsupport _)
  have hqDiff : ContDiff ℝ ∞ q := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ V
    · exact ((hf x hx).contDiffAt (hV.mem_nhds hx)).mul hφ.contDiffAt
    · have hx' : x ∈ (tsupport φ)ᶜ := fun h => hx (hPU (hSupp h))
      have he : q =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx'] with y hy
        exact Function.notMem_support.mp (fun h => hy (hqSupport h))
      exact contDiffAt_const.congr_of_eventuallyEq he
  let Z (z : X) := q z • b j
  have hZ : ContDiff ℝ 1 Z := (hqDiff.smul contDiff_const).of_le (by simp)
  have hZComp : HasCompactSupport Z := by
    apply hComp.mono'
    intro x hx
    by_contra h
    have hq0 : q x = 0 := Function.notMem_support.mp (fun he => h (hqSupport he))
    exact hx (show q x • b j = 0 by rw [hq0, zero_smul])
  have hDiv (x : X) :
      (∑ i : Fin 4, inner ℝ (fderiv ℝ Z x (b i)) (b i)) = d q j x := by
    have hZ' := ((hqDiff.differentiable (by simp) x).hasFDerivAt.smul_const (b j)).fderiv
    change (∑ i : Fin 4,
      inner ℝ (fderiv ℝ (fun z => q z • b j) x (b i)) (b i)) = _
    rw [hZ']
    simp only [ContinuousLinearMap.smulRight_apply, real_inner_smul_left, inner_b, mul_ite, mul_one,
      mul_zero, Fintype.sum_ite_eq, d]
  have hIntegral : (∫ x, d q j x ∂vol) = 0 := by
    simpa only [hDiv] using S4ChartCompactlySupportedDivergence.chart_integral_divergence_eq_zero_of_compactSupport Z hZ hZComp
  have hZero (x : X) (hx : x ∉ Q) : d q j x = 0 := by
    have hn : x ∉ tsupport q := fun h => hx (hSupp (hqTs h))
    rw [d, fderiv_of_notMem_tsupport ℝ hn, zero_apply]
  have hLocal : (∫ x, d q j x ∂(res Q)) = 0 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hZero).trans hIntegral
  have hProd : (fun x => d q j x) =ᵐ[res Q] (fun x => d f j x * φ x + f x * d φ j x) := by
    filter_upwards [ae_restrict_mem hQ.measurableSet] with x hx
    have hfx := ((hf x (hPU hx)).contDiffAt (hV.mem_nhds (hPU hx))).differentiableAt (by simp)
    change fderiv ℝ (fun z => f z * φ z) x (b j) = _
    rw [fderiv_fun_mul hfx (hφ.differentiable (by simp) x)]
    simp only [d, add_apply, smul_apply, smul_eq_mul]
    ring
  have hTests := test_mem (μ := res Q) hφ hComp
  rw [integral_congr_ae hProd] at hLocal
  change (∫ x, (d f j * φ) x + (f * d φ j) x ∂(res Q)) = 0 at hLocal
  rw [integral_add ((hLd j).integrable_mul hTests.1)
    (hLf.integrable_mul (hTests.2 j))] at hLocal
  exact eq_neg_of_add_eq_zero_left hLocal


private theorem inv_map_bound {F J : X → X} {P Q : Set X} {C : ℝ} {w : X → ℝ}
    (hP : MeasurableSet P) (hF : Measurable F) (hJ : Measurable J)
    (hInv : ∀ z ∈ P, J (F z) = z) (hC : ∀ z ∈ P, w z ≤ C)
    (hMap : Measure.map F ((res P).withDensity (fun z => ENNReal.ofReal (w z))) = res Q) :
    Measure.map J (res Q) ≤ ENNReal.ofReal C • res P := by
  let wd := (res P).withDensity (fun z => ENNReal.ofReal (w z))
  have hinv : (J ∘ F) =ᵐ[wd] id :=
    ((ae_restrict_mem (μ := vol) hP).mono (fun z hz => hInv z hz)).filter_mono
      (withDensity_absolutelyContinuous (res P) _).ae_le
  calc
    _ = Measure.map (J ∘ F) wd := by rw [← Measure.map_map hJ hF]; exact congrArg (Measure.map J) hMap.symm
    _ = wd := (Measure.map_congr hinv).trans Measure.map_id
    _ ≤ _ := by
      rw [← withDensity_const]
      exact withDensity_mono ((ae_restrict_mem (μ := vol) hP).mono
        (fun z hz => ENNReal.ofReal_le_ofReal (hC z hz)))

private theorem transport {μ ν : Measure X} {J : X → X} {C : ℝ} (hC : 1 ≤ C)
    (hJ : Measurable J) (hMap : Measure.map J μ ≤ ENNReal.ofReal C • ν)
    {f : X → ℝ} (hf : MemLp f 2 ν) :
    MemLp (f ∘ J) 2 μ ∧ eLpNorm (f ∘ J) 2 μ ≤ ENNReal.ofReal C * eLpNorm f 2 ν := by
  let c := ENNReal.ofReal C
  have hOn : MemLp f 2 (Measure.map J μ) :=
    (hf.smul_measure ENNReal.ofReal_ne_top).mono_measure hMap
  refine ⟨hOn.comp_of_map hJ.aemeasurable, ?_⟩
  rw [← eLpNorm_map_measure (p := 2) hOn.aestronglyMeasurable hJ.aemeasurable]
  have hOne : 1 ≤ c := ENNReal.ofReal_one.symm.trans_le (ENNReal.ofReal_le_ofReal hC)
  have hPow : c ^ (1 / (2 : ℝ≥0∞)).toReal ≤ c := by
    calc
      _ ≤ c ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le hOne (by norm_num)
      _ = c := ENNReal.rpow_one _
  calc
    _ ≤ eLpNorm f 2 (c • ν) := eLpNorm_mono_measure _ hMap
    _ ≤ c ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm f 2 ν := eLpNorm_smul_measure_le _ _ _ _
    _ ≤ _ := mul_le_mul' hPow le_rfl

private theorem approximation_transport {μ ν : Measure X} {J : X → X} {C : ℝ}
    (hC : 1 ≤ C) (hJ : Measurable J) (hMap : Measure.map J μ ≤ ENNReal.ofReal C • ν)
    {a : ℕ → X → ℝ} {f : X → ℝ} (h : L2Approx ν a f) :
    L2Approx μ (fun n => a n ∘ J) (f ∘ J) := by
  have hM {f : X → ℝ} (hf : MemLp f 2 ν) := transport hC hJ hMap hf
  refine ⟨fun n => (hM (h.1 n)).1, (hM h.2.1).1, ?_⟩
  exact squeeze_zero (scale_zero h.2.2 C) (fun n => (hM ((h.1 n).sub h.2.1)).2)

private theorem L2Approx.restrict {μ ν : Measure X} (hμν : μ ≤ ν)
    {a : ℕ → X → ℝ} {f : X → ℝ} (h : L2Approx ν a f) : L2Approx μ a f :=
  ⟨fun n => (h.1 n).mono_measure hμν, h.2.1.mono_measure hμν,
    squeeze_zero h.2.2 (fun _ => eLpNorm_mono_measure _ hμν)⟩

private theorem bounded_coeff {Q K : Set X} (hQ : MeasurableSet Q) (hQK : Q ⊆ K)
    (hK : IsCompact K) {c : X → ℝ} (hc : ContinuousOn c K) :
    ∃ M : ℝ, 0 ≤ M ∧ AEStronglyMeasurable c (res Q) ∧ ∀ᵐ x ∂res Q, |c x| ≤ M := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max M 0, le_max_right _ _, (hc.mono hQK).aestronglyMeasurable hQ, ?_⟩
  filter_upwards [ae_restrict_mem (μ := vol) hQ] with x hx
  exact (hM x (hQK hx)).trans (le_max_left _ _)

private theorem L2Approx.mul_coeff {μ : Measure X} {a : ℕ → X → ℝ} {f c : X → ℝ} {M : ℝ}
    (h : L2Approx μ a f) (hM : 0 ≤ M) (hc : AEStronglyMeasurable c μ)
    (hBound : ∀ᵐ x ∂μ, |c x| ≤ M) :
    L2Approx μ (fun n x => c x * a n x) (fun x => c x * f x) := by
  have hProd {g : X → ℝ} (hg : MemLp g 2 μ) := bounded_product hM hg hc hBound
  refine ⟨fun n => by simpa only [mul_comm] using (hProd (h.1 n)).1,
    by simpa only [mul_comm] using (hProd h.2.1).1, ?_⟩
  apply squeeze_zero (scale_zero h.2.2 M)
  intro n
  have he : (fun x => c x * a n x - c x * f x) = fun x => (a n x - f x) * c x := by
    funext x
    ring
  rw [he]
  exact (hProd ((h.1 n).sub h.2.1)).2

private theorem L2Approx.add {μ : Measure X} {a a' : ℕ → X → ℝ} {f f' : X → ℝ}
    (h : L2Approx μ a f) (h' : L2Approx μ a' f') :
    L2Approx μ (fun n x => a n x + a' n x) (fun x => f x + f' x) := by
  refine ⟨fun n => (h.1 n).add (h'.1 n), h.2.1.add h'.2.1, ?_⟩
  apply squeeze_zero (by simpa only [add_zero] using h.2.2.add h'.2.2)
  intro n
  have he : (fun x => a n x + a' n x - (f x + f' x)) =
      (fun x => a n x - f x) + (fun x => a' n x - f' x) := by
    funext x
    simp only [Pi.add_apply]
    ring
  rw [he]
  exact eLpNorm_add_le (by norm_num)

private theorem L2Approx.sum {μ : Measure X} {a : Fin 4 → ℕ → X → ℝ} {f : Fin 4 → X → ℝ}
    (h : ∀ i, L2Approx μ (a i) (f i)) :
    L2Approx μ (fun n x => ∑ i, a i n x) (fun x => ∑ i, f i x) := by
  refine ⟨fun n => memLp_finsetSum Finset.univ (fun i _ => (h i).1 n),
    memLp_finsetSum Finset.univ (fun i _ => (h i).2.1), ?_⟩
  have ht := tendsto_finsetSum Finset.univ (fun i _ => (h i).2.2)
  apply squeeze_zero (by simpa only [Finset.sum_const_zero] using ht)
  intro n
  have he : (fun x => (∑ i, a i n x) - ∑ i, f i x) =
      ∑ i : Fin 4, (fun x => a i n x - f i x) := by
    funext x
    simp only [Finset.sum_apply, Finset.sum_sub_distrib]
  rw [he]
  exact eLpNorm_sum_le (by norm_num)

private theorem L2Approx.congr {μ : Measure X} {a a' : ℕ → X → ℝ} {f : X → ℝ}
    (h : L2Approx μ a f) (he : ∀ n, a n =ᵐ[μ] a' n) : L2Approx μ a' f := by
  refine ⟨fun n => MemLp.ae_eq (he n) (h.1 n), h.2.1, ?_⟩
  have hw (n : ℕ) : eLpNorm (fun x => a n x - f x) 2 μ =
      eLpNorm (fun x => a' n x - f x) 2 μ := eLpNorm_congr_ae ((he n).sub EventuallyEq.rfl)
  simpa only [hw] using h.2.2


private abbrev invCoeff (J : X → X) (j i : Fin 4) (x : X) :=
  inner ℝ (fderiv ℝ J x (b i)) (b j)

private abbrev pushed (J : X → X) (c f : X → ℝ) (x : X) := c x * f (J x)

private abbrev pushedD (J : X → X) (c f : X → ℝ) (g : Fin 4 → X → ℝ) (k : Fin 4) (x : X) :=
  d c k x * f (J x) + ∑ l : Fin 4, (c x * invCoeff J l k x) * g l (J x)

private theorem chain_product {J : X → X} {c a : X → ℝ} {x : X}
    (hJ : DifferentiableAt ℝ J x) (hc : DifferentiableAt ℝ c x)
    (ha : Differentiable ℝ a) (k : Fin 4) :
    d (pushed J c a) k x = pushedD J c a (d a) k x := by
  have hChain := ((ha (J x)).hasFDerivAt.comp x hJ.hasFDerivAt).fderiv
  have hChainRead : d (a ∘ J) k x = ∑ l : Fin 4, invCoeff J l k x * d a l (J x) := by
    change fderiv ℝ (a ∘ J) x (b k) = _
    rw [hChain]
    exact (basis_eval (fderiv ℝ a (J x)) ((fderiv ℝ J x) (b k))).symm
  change fderiv ℝ (fun y => c y * (a ∘ J) y) x (b k) = _
  rw [fderiv_fun_mul hc ((ha (J x)).comp x hJ)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  change c x * d (a ∘ J) k x + a (J x) * d c k x = _
  rw [hChainRead, Finset.mul_sum]
  refine (add_comm _ _).trans (congrArg₂ (· + ·) (mul_comm _ _) ?_)
  apply Finset.sum_congr rfl
  intro l _
  exact (mul_assoc _ _ _).symm

private theorem weak_push_product {P Q K V : Set X} (hP : IsOpen P) (hQ : IsOpen Q)
    (hV : IsOpen V) (hQK : Q ⊆ K) (hKV : K ⊆ V) (hK : IsCompact K)
    {J : X → X} (hJ : ContDiffOn ℝ ∞ J V) (hJm : Measurable J) (hJQ : MapsTo J Q P)
    {C : ℝ} (hC : 1 ≤ C) (hMap : Measure.map J (res Q) ≤ ENNReal.ofReal C • res P)
    {c : X → ℝ} (hc : ContDiffOn ℝ ∞ c V) {f : X → ℝ} {g : Fin 4 → X → ℝ}
    (hf : MemLp f 2 (res P)) (hg : ∀ l, MemLp (g l) 2 (res P)) (hWeak : Weak P f g) :
    MemLp (pushed J c f) 2 (res Q) ∧ (∀ k, MemLp (pushedD J c f g k) 2 (res Q)) ∧
      Weak Q (pushed J c f) (pushedD J c f g) := by
  have hQV := hQK.trans hKV
  have hdc (k : Fin 4) : ContinuousOn (d c k) V :=
    (hc.continuousOn_fderiv_of_isOpen hV (by simp)).clm_apply continuousOn_const
  have hCJ (l k : Fin 4) : ContinuousOn (invCoeff J l k) V :=
    ((hJ.continuousOn_fderiv_of_isOpen hV (by simp)).clm_apply continuousOn_const).inner continuousOn_const
  have hCoeffMem {c' f' : X → ℝ} (hc' : ContinuousOn c' V) (hf' : MemLp f' 2 (res P)) :
      MemLp (pushed J c' f') 2 (res Q) := by
    obtain ⟨M,hM,hm,hB⟩ := bounded_coeff hQ.measurableSet hQK hK (hc'.mono hKV)
    have hF := (transport hC hJm hMap hf').1
    simpa only [pushed, Function.comp_apply, mul_comm] using (bounded_product hM hF hm hB).1
  have hValue := hCoeffMem hc.continuousOn hf
  have hDeriv (k : Fin 4) : MemLp (pushedD J c f g k) 2 (res Q) :=
    (hCoeffMem (hdc k) hf).add (memLp_finsetSum Finset.univ (fun l _ =>
      hCoeffMem (hc.continuousOn.mul (hCJ l k)) (hg l)))
  refine ⟨hValue,hDeriv,?_⟩
  intro φ hφ hφK hφQ k
  have hI : IsCompact (J '' tsupport φ) := hφK.image_of_continuousOn (hJ.continuousOn.mono (hφQ.trans hQV))
  have hIP : J '' tsupport φ ⊆ P := by
    rintro z ⟨x,hx,rfl⟩
    exact hJQ (hφQ hx)
  obtain ⟨χ,hχ,hχK,hχP,hOne⟩ := plateau hI hP hIP
  obtain ⟨a,ha,hApprox,hApproxD⟩ := local_real_approx hP hf hg hWeak χ hχ hχK hχP
  let fχ (z : X) := χ z * f z
  let gχ (l : Fin 4) (z : X) := χ z * g l z + d χ l z * f z
  have hCoeffApprox {c' f' : X → ℝ} {a' : ℕ → X → ℝ} (hc' : ContinuousOn c' V)
      (hA : L2Approx vol a' f') :
      L2Approx (res Q) (fun n => pushed J c' (a' n)) (pushed J c' f') := by
    obtain ⟨M,hM,hm,hB⟩ := bounded_coeff hQ.measurableSet hQK hK (hc'.mono hKV)
    exact L2Approx.mul_coeff (approximation_transport hC hJm hMap (L2Approx.restrict Measure.restrict_le_self hA)) hM hm hB
  let a' (n : ℕ) := pushed J c (a n)
  have hVclose : L2Approx (res Q) a' (pushed J c fχ) := hCoeffApprox hc.continuousOn hApprox
  have hDclose (j : Fin 4) : L2Approx (res Q) (fun n => d (a' n) j) (pushedD J c fχ gχ j) := by
    have hD₁ := hCoeffApprox (hdc j) hApprox
    have hD₂ := L2Approx.sum (fun l => hCoeffApprox (hc.continuousOn.mul (hCJ l j)) (hApproxD l))
    refine L2Approx.congr (L2Approx.add hD₁ hD₂) (fun n => ?_)
    filter_upwards [ae_restrict_mem (μ := vol) hQ.measurableSet] with x hx
    have hxV := hQV hx
    have hDx := (hJ.contDiffAt (hV.mem_nhds hxV)).differentiableAt (by simp)
    have hCx := (hc.contDiffAt (hV.mem_nhds hxV)).differentiableAt (by simp)
    exact (chain_product hDx hCx ((ha n).differentiable (by simp)) j).symm
  have hs (n : ℕ) : ContDiffOn ℝ ∞ (a' n) V := hc.mul ((ha n).comp_contDiffOn hJ)
  have hW (n : ℕ) : Weak Q (a' n) (d (a' n)) :=
    classical_weak hQ hV hQV (hs n) (hVclose.1 n) (fun j => (hDclose j).1 n)
  have hTest := test_mem (μ := res Q) hφ hφK
  have hLim₁ := pairing_limit (hDclose k).1 (hDclose k).2.1 hTest.1 (hDclose k).2.2
  have hLim₂ := pairing_limit hVclose.1 hVclose.2.1 (hTest.2 k) hVclose.2.2
  have hSeq : (fun n => ∫ x, d (a' n) k x * φ x ∂res Q) =
      (fun n => -(∫ x, a' n x * d φ k x ∂res Q)) :=
    funext fun n => hW n φ hφ hφK hφQ k
  rw [hSeq] at hLim₁
  have hLimit := tendsto_nhds_unique hLim₁ hLim₂.neg
  have hCutEq (x : X) (hx : x ∈ tsupport φ) :
      fχ (J x) = f (J x) ∧ ∀ l, gχ l (J x) = g l (J x) := by
    obtain ⟨h1,h0⟩ := hOne (J x) (mem_image_of_mem J hx)
    exact ⟨by simp only [fχ,h1,one_mul], fun l => by simp only [gχ,h1,h0,one_mul,zero_mul,add_zero]⟩
  have hl : (∫ x, pushedD J c fχ gχ k x * φ x ∂res Q) =
      ∫ x, pushedD J c f g k x * φ x ∂res Q := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => by
      by_cases hx : x ∈ tsupport φ
      · simp only [pushedD, (hCutEq x hx).1, (hCutEq x hx).2]
      · simp only [image_eq_zero_of_notMem_tsupport hx, mul_zero])
  have hr : (∫ x, pushed J c fχ x * d φ k x ∂res Q) =
      ∫ x, pushed J c f x * d φ k x ∂res Q := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => by
      by_cases hx : x ∈ tsupport φ
      · simp only [pushed, (hCutEq x hx).1]
      · have hd := fderiv_of_notMem_tsupport ℝ hx
        simp only [d,hd,zero_apply,mul_zero])
  exact hl.symm.trans (hLimit.trans (congrArg Neg.neg hr))

run_cmd recordBoundary "SAME_COMPACT_TEST_WEAK_PUSHFORWARD"

private abbrev n : Fin 4 := 3
private abbrev Dir := {i : Fin 4 // i ≠ n}

private def normCount (w : List (Fin 4)) : ℕ :=
  (w.filter (fun i => decide (i = n))).length

private def tangWord (w : List (Fin 4)) : List Dir :=
  w.filterMap (fun i => if hi : i ≠ n then some (⟨i,hi⟩ : Dir) else none)

private theorem norm_tang_length (w : List (Fin 4)) :
    normCount w + (tangWord w).length = w.length := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    by_cases hi : i = n
    · subst i
      simp [normCount, tangWord] at ih ⊢
      omega
    · simp [normCount, tangWord, hi] at ih ⊢
      omega

private theorem append_normal (w : List (Fin 4)) :
    normCount (w ++ [n]) = normCount w + 1 ∧ tangWord (w ++ [n]) = tangWord w := by
  simp [normCount, tangWord, List.filter_append, List.filterMap_append]

private theorem append_tangential (w : List (Fin 4)) (i : Dir) :
    normCount (w ++ [i.val]) = normCount w ∧ tangWord (w ++ [i.val]) = tangWord w ++ [i] := by
  simp [normCount, tangWord, List.filter_append, List.filterMap_append, i.property]

private abbrev WD (P : Set X) (u v : X → ℝ) (i : Fin 4) : Prop :=
  ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ P →
    (∫ x, v x * φ x ∂res P) = -(∫ x, u x * d φ i x ∂res P)

private abbrev SourceTable := ℕ → List Dir → X → ℝ

private abbrev readWord (Z : SourceTable) (w : List (Fin 4)) : X → ℝ :=
  Z (normCount w) (tangWord w)

private theorem word_mem {P : Set X} {N : ℕ} {Z : SourceTable}
    (hZ : ∀ j w, j + w.length ≤ N → MemLp (Z j w) 2 (res P)) (w : List (Fin 4)) (hw : w.length ≤ N) :
    MemLp (readWord Z w) 2 (res P) :=
  hZ (normCount w) (tangWord w) ((norm_tang_length w).trans_le hw)

private theorem word_weak {P : Set X} {N : ℕ} {Z : SourceTable}
    (hZ : ∀ j w, j+w.length < N → WD P (Z j w) (Z (j+1) w) n ∧
      ∀ ℓ : Dir, WD P (Z j w) (Z j (w ++ [ℓ])) ℓ.val)
    (w : List (Fin 4)) (hw : w.length < N) :
    Weak P (readWord Z w) (fun i => readWord Z (w ++ [i])) := by
  have hs := hZ (normCount w) (tangWord w) ((norm_tang_length w).trans_lt hw)
  intro φ hφ hK hSupp i
  by_cases hi : i = n
  · subst i
    have he := append_normal w
    exact (show WD P (readWord Z w) (readWord Z (w ++ [n])) n by
      simp only [readWord, he.1,he.2]
      exact hs.1) φ hφ hK hSupp
  · let ℓ : Dir := ⟨i,hi⟩
    have he := append_tangential w ℓ
    have h : WD P (readWord Z w) (readWord Z (w ++ [ℓ.val])) ℓ.val := by
      simp only [readWord, he.1,he.2]
      exact hs.2 ℓ
    exact h φ hφ hK hSupp

private abbrev Term := (X → ℝ) × List (Fin 4)

private def stepTerm (J : X → X) (i : Fin 4) (term : Term) : List Term :=
  [(d term.1 i, term.2)] ++ List.ofFn
    (fun j : Fin 4 => ((fun x : X => term.1 x * invCoeff J j i x), term.2 ++ [j]))

private def expression (J : X → X) (w : List (Fin 4)) : List Term :=
  w.foldl (fun terms i => terms.flatMap (stepTerm J i)) [((fun _ => 1), [])]

private theorem expression_append (J : X → X) (w : List (Fin 4)) (i : Fin 4) :
    expression J (w ++ [i]) = (expression J w).flatMap (stepTerm J i) := by
  simp only [expression, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem coefficients_smooth {V : Set X} (hV : IsOpen V) {J : X → X}
    (hJ : ContDiffOn ℝ ∞ J V) (i j : Fin 4) : ContDiffOn ℝ ∞ (invCoeff J i j) V :=
  ((hJ.fderiv_of_isOpen hV (by simp)).clm_apply contDiffOn_const).inner ℝ contDiffOn_const

private theorem term_bounds {V : Set X} (hV : IsOpen V) {J : X → X} (hJ : ContDiffOn ℝ ∞ J V)
    (w : List (Fin 4)) :
    ∀ term ∈ expression J w, ContDiffOn ℝ ∞ term.1 V ∧ term.2.length ≤ w.length := by
  induction w using List.reverseRecOn with
  | nil =>
    intro term ht
    change term ∈ [((fun _ : X => (1 : ℝ)), [])] at ht
    rcases List.mem_singleton.mp ht with rfl
    exact ⟨contDiffOn_const, le_rfl⟩
  | append_singleton w i ih =>
    intro term ht
    rw [expression_append] at ht
    obtain ⟨old,hOld,hTerm⟩ := List.mem_flatMap.mp ht
    obtain ⟨hs,hl⟩ := ih old hOld
    rcases List.mem_append.mp hTerm with h | h
    · change term ∈ [(d old.1 i, old.2)] at h
      rcases List.mem_singleton.mp h with rfl
      exact ⟨(hs.fderiv_of_isOpen hV (by simp)).clm_apply contDiffOn_const,
        hl.trans (by simp)⟩
    · change term ∈ List.ofFn _ at h
      obtain ⟨j,rfl⟩ := (List.mem_ofFn' _ _).mp h
      exact ⟨hs.mul (coefficients_smooth hV hJ j i),
        by simpa only [List.length_append, List.length_singleton] using Nat.add_le_add_right hl 1⟩

private abbrev evaluate (J : X → X) (f : List (Fin 4) → X → ℝ) (ts : List Term) (x : X) : ℝ :=
  (ts.map (fun term => pushed J term.1 (f term.2) x)).sum

private theorem evaluate_stepTerm (J : X → X) (f : List (Fin 4) → X → ℝ) (i : Fin 4)
    (term : Term) (x : X) :
    evaluate J f (stepTerm J i term) x =
      pushedD J term.1 (f term.2) (fun j => f (term.2 ++ [j])) i x := by
  simp only [evaluate, stepTerm, List.singleton_append, List.map_cons, List.sum_cons,
    List.map_ofFn, List.sum_ofFn, pushedD, pushed]
  rfl

private theorem evaluate_step (J : X → X) (f : List (Fin 4) → X → ℝ) (i : Fin 4)
    (terms : List Term) (x : X) :
    evaluate J f (terms.flatMap (stepTerm J i)) x =
      (terms.map (fun term =>
        pushedD J term.1 (f term.2) (fun j => f (term.2 ++ [j])) i x)).sum := by
  induction terms with
  | nil => rfl
  | cons term terms ih =>
    simp only [List.flatMap_cons, evaluate, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons]
    change evaluate J f (stepTerm J i term) x + evaluate J f (terms.flatMap (stepTerm J i)) x = _
    exact congrArg₂ (· + ·) (evaluate_stepTerm J f i term x) ih

private theorem list_mem {α : Type} {Q : Set X} (terms : List α) (f : α → X → ℝ)
    (hf : ∀ p ∈ terms, MemLp (f p) 2 (res Q)) :
    MemLp (fun x => (terms.map (fun p => f p x)).sum) 2 (res Q) := by
  induction terms with
  | nil => exact MemLp.zero
  | cons a terms ih =>
    exact (hf a (List.mem_cons_self)).add
      (ih (fun p hp => hf p (List.mem_cons_of_mem a hp)))

private theorem list_weak {α : Type} {Q : Set X} (terms : List α)
    (f : α → X → ℝ) (g : α → Fin 4 → X → ℝ)
    (hf : ∀ p ∈ terms, MemLp (f p) 2 (res Q))
    (hg : ∀ p ∈ terms, ∀ i, MemLp (g p i) 2 (res Q))
    (hw : ∀ p ∈ terms, Weak Q (f p) (g p)) :
    Weak Q (fun x => (terms.map (fun p => f p x)).sum)
      (fun i x => (terms.map (fun p => g p i x)).sum) := by
  induction terms with
  | nil =>
    intro φ hφ hK hφQ i
    simp
  | cons a terms ih =>
    have hFa := hf a List.mem_cons_self
    have hFt := list_mem terms f (fun p hp => hf p (List.mem_cons_of_mem a hp))
    have hGa (i : Fin 4) := hg a List.mem_cons_self i
    have hGt (i : Fin 4) := list_mem terms (fun p => g p i) (fun p hp => hg p (List.mem_cons_of_mem a hp) i)
    have hWa := hw a List.mem_cons_self
    have hWt := ih (fun p hp => hf p (List.mem_cons_of_mem a hp))
      (fun p hp => hg p (List.mem_cons_of_mem a hp))
      (fun p hp => hw p (List.mem_cons_of_mem a hp))
    intro φ hφ hK hφQ i
    have ht := test_mem (μ := res Q) hφ hK
    simp only [List.map_cons, List.sum_cons, add_mul]
    have hL : (∫ x, g a i x * φ x + (terms.map (fun p => g p i x)).sum * φ x ∂res Q) =
        (∫ x, g a i x * φ x ∂res Q) + ∫ x, (terms.map (fun p => g p i x)).sum * φ x ∂res Q :=
      integral_add ((hGa i).integrable_mul ht.1) ((hGt i).integrable_mul ht.1)
    have hR : (∫ x, f a x * d φ i x + (terms.map (fun p => f p x)).sum * d φ i x ∂res Q) =
        (∫ x, f a x * d φ i x ∂res Q) + ∫ x, (terms.map (fun p => f p x)).sum * d φ i x ∂res Q :=
      integral_add (hFa.integrable_mul (ht.2 i)) (hFt.integrable_mul (ht.2 i))
    rw [hL, hR, hWa φ hφ hK hφQ i, hWt φ hφ hK hφQ i, neg_add]

private theorem evaluate_mem {P Q K V : Set X} (hQ : IsOpen Q)
    (hQK : Q ⊆ K) (hKV : K ⊆ V) (hK : IsCompact K)
    {J : X → X} (hJm : Measurable J)
    {C : ℝ} (hC : 1 ≤ C) (hMap : Measure.map J (res Q) ≤ ENNReal.ofReal C • res P)
    {f : List (Fin 4) → X → ℝ} (w : List (Fin 4))
    (ht : ∀ p ∈ expression J w, ContinuousOn p.1 V ∧ MemLp (f p.2) 2 (res P)) :
    MemLp (evaluate J f (expression J w)) 2 (res Q) := by
  apply list_mem
  intro term hm
  obtain ⟨hc,hf⟩ := ht term hm
  obtain ⟨M,hM,hMeas,hBound⟩ := bounded_coeff hQ.measurableSet hQK hK (hc.mono hKV)
  have hF := (transport hC hJm hMap hf).1
  exact (bounded_product hM hF hMeas hBound).1.ae_eq
    (Eventually.of_forall fun x => mul_comm (f term.2 (J x)) (term.1 x))

private theorem evaluate_weak {Q : Set X}
    {J : X → X} {f : List (Fin 4) → X → ℝ} (w : List (Fin 4))
    (hPush : ∀ term ∈ expression J w,
      MemLp (pushed J term.1 (f term.2)) 2 (res Q) ∧
      (∀ i, MemLp (pushedD J term.1 (f term.2) (fun j => f (term.2 ++ [j])) i) 2 (res Q)) ∧
      Weak Q (pushed J term.1 (f term.2)) (pushedD J term.1 (f term.2) (fun j => f (term.2 ++ [j])))) :
    Weak Q (evaluate J f (expression J w)) (fun i => evaluate J f (expression J (w ++ [i]))) := by
  have hw := list_weak (expression J w) (fun p => pushed J p.1 (f p.2))
    (fun p => pushedD J p.1 (f p.2) (fun j => f (p.2 ++ [j])))
    (fun p hp => (hPush p hp).1) (fun p hp => (hPush p hp).2.1) (fun p hp => (hPush p hp).2.2)
  have he (i : Fin 4) (x : X) :=
    evaluate_step J f i (expression J w) x
  intro φ hφ hK hs i
  simpa only [expression_append, he i] using hw φ hφ hK hs i

private theorem evaluate_nil (J : X → X) (f : List (Fin 4) → X → ℝ) (x : X) :
    evaluate J f (expression J []) x = f [] (J x) := by
  simp [expression, evaluate, pushed]

private theorem evaluate_single (J : X → X) (f : List (Fin 4) → X → ℝ) (i : Fin 4) (x : X) :
    evaluate J f (expression J [i]) x = ∑ j : Fin 4, invCoeff J j i x * f [j] (J x) := by
  rw [show [i] = ([] : List (Fin 4)) ++ [i] from rfl, expression_append, evaluate_step]
  simp [expression, pushedD, d]

set_option linter.unusedVariables false in
set_option linter.unusedTactic false in
theorem same_physical_neumann_cartesian_jets_are_the_exact_collar_pushforwards :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let n : Fin 4 := 3;
  let t := fun z : E4 => inner ℝ z (b n);
  let tang := fun z : E4 => z - t z • b n;
  let U : Set E4 := {z | ‖tang z‖ < 1 ∧ t z < 1};
  let θ := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) =>
    O (tang z + Real.sqrt (1 - ‖tang z‖ ^ 2) • b n);
  let F := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) => (1 - t z) • θ O z;
  let D := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) => fderiv ℝ (F O) z;
  let G : (E4 ≃ₗᵢ[ℝ] E4) → E4 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun O z i j => inner ℝ (D O z (b i)) (D O z (b j));
  let d := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ u x (b i);
  let A : (E4 ≃ₗᵢ[ℝ] E4) → E4 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun O z i j =>
      Real.sqrt (Matrix.det (G O z)) *
        (@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (G O z)) i j;
  let fold := fun z : E4 => z - (t z - |t z|) • b n;
  let Ae : (E4 ≃ₗᵢ[ℝ] E4) → E4 → Matrix (Fin 4) (Fin 4) ℝ := fun O z => A O (fold z);
  let m : Measure E4 := volume;
  let B := Metric.ball (0 : E4) 1;
  let μ := m.restrict B;
  let LpB := Lp ℝ 2 μ;
  let T := PiLp 2 (fun _ : Fin 5 => LpB);
  let V := fun (a : T) => ((a 0 : LpB) : E4 → ℝ);
  let H := fun (a : T) (j : Fin 4) => ((a j.succ : LpB) : E4 → ℝ);
  let W := fun (Ω : Set E4) (v : E4 → ℝ) (g : Fin 4 → E4 → ℝ) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ j : Fin 4, (∫ x : E4, g j x * φ x ∂(m.restrict Ω)) =
        -(∫ x : E4, v x * d φ j x ∂(m.restrict Ω));
  let R := fun x : E4 => x - (2 * t x) • b n;
  let s := fun j : Fin 4 => if j = n then (-1 : ℝ) else 1;
  let E := fun (ε : ℝ) (v : E4 → ℝ) (x : E4) =>
    if 0 ≤ t x then v x else ε * v (R x);
  let Dir := {i : Fin 4 // i ≠ n};
  let sg := fun x : ℝ => if 0 < x then (1 : ℝ) else if x < 0 then -1 else 0;
  let vol := fun O z => Real.sqrt (Matrix.det (G O z));
  let q := fun (i j : Fin 4) => if i = n ∧ j = n then 3 else (1 : ℕ);
  let C := fun (O : E4 ≃ₗᵢ[ℝ] E4) (i j : Fin 4) (z : E4) =>
    if i = n ∧ j = n then vol O (tang z)
    else if i ≠ n ∧ j ≠ n then A O (tang z) i j
    else 0;
  let Q := fun r : ℝ => Metric.ball (0 : E4) r;
  let ν := fun r : ℝ => m.restrict (Q r);
  let L2 := fun r : ℝ => Lp ℝ 2 (ν r);
  let WD := fun (r : ℝ) (a b : E4 → ℝ) (i : Fin 4) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q r →
      (∫ x : E4, b x * φ x ∂(ν r)) = -(∫ x : E4, a x * d φ i x ∂(ν r));
  ∃ r : ℝ, 0 < r ∧ r < 1 ∧ Metric.closedBall (0 : E4) r ⊆ U ∧
    ∀ (O : E4 ≃ₗᵢ[ℝ] E4) (u₀ : T) (f₀ : LpB) (fSmooth : E4 → ℝ),
      ContDiff ℝ ∞ fSmooth → (fun x => f₀ x) =ᵐ[μ] fSmooth →
      W B (V u₀) (H u₀) →
      (∀ v : T, W B (V v) (H v) →
        (∑ i : Fin 4, ∫ x : E4, H u₀ i x * H v i x ∂μ) =
          -(∫ x : E4, f₀ x * V v x ∂μ)) →
      let J := fun (x : E4) =>
        tang (O.symm (‖x‖⁻¹ • x)) + (1 - ‖x‖) • b n;
      let c := fun (j i : Fin 4) (x : E4) =>
        inner ℝ (fderiv ℝ J x (b i)) (b j);
      let tangWord := fun (w : List (Fin 4)) =>
        w.filterMap (fun i => if hi : i ≠ n then some (⟨i,hi⟩ : Dir) else none);
      let normCount := fun (w : List (Fin 4)) =>
        (w.filter (fun i => decide (i = n))).length;
      let expression := fun (w : List (Fin 4)) =>
        w.foldl (fun (terms : List ((E4 → ℝ) × List (Fin 4))) (i : Fin 4) =>
          terms.flatMap (fun term =>
            [(d term.1 i, term.2)] ++ List.ofFn
              (fun j : Fin 4 => ((fun x : E4 => term.1 x * c j i x), term.2 ++ [j]))))
          [((fun _ : E4 => 1), [])];
      ∀ N : ℕ,
        let ρ := r/(4 : ℝ)^(N+3);
        let P := Metric.ball (0 : E4) ρ ∩ {x : E4 | 0 < t x};
        let Qp := F O '' P;
        let σ := m.restrict P;
        let ξ := m.restrict Qp;
        let weak := fun (v v' : E4 → ℝ) (i : Fin 4) =>
          ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ P →
          (∫ x : E4, v' x * φ x ∂σ) = -(∫ x : E4, v x * d φ i x ∂σ);
        IsOpen Qp ∧ Qp ⊆ B ∧
        (∀ z ∈ P, J (F O z) = z) ∧ (∀ x ∈ Qp, F O (J x) = x) ∧
        ∃ (Z : ℕ → List Dir → E4 → ℝ) (Vphys : List (Fin 4) → E4 → ℝ),
          Z 0 [] =ᵐ[σ] (fun z => V u₀ (F O z)) ∧
          (∀ j w, j+w.length ≤ N → MemLp (Z j w) 2 σ) ∧
          (∀ j w, j+w.length < N →
            weak (Z j w) (Z (j+1) w) n ∧
            ∀ ℓ : Dir, weak (Z j w) (Z j (w ++ [ℓ])) ℓ.val) ∧
          Vphys [] =ᵐ[ξ] (V u₀ : E4 → ℝ) ∧
          (∀ i : Fin 4, 1 ≤ N → Vphys [i] =ᵐ[ξ] (H u₀ i : E4 → ℝ)) ∧
          (∀ w : List (Fin 4), w.length ≤ N →
            Vphys w =ᵐ[ξ] fun x => ((expression w).map (fun term =>
              term.1 x * Z (normCount term.2) (tangWord term.2) (J x))).sum) ∧
          (∀ w : List (Fin 4), w.length ≤ N → MemLp (Vphys w) 2 ξ) ∧
          ∀ (w : List (Fin 4)), w.length < N → W Qp (Vphys w) (fun i => Vphys (w ++ [i])) := by
  intro E4 b₀ n₀ t tang U θ F D G d₀ A fold Ae m B μ LpB T V H W R s E Dir₀ sg
    vol₀ q C Q ν L2 WD₀
  obtain ⟨r,hr,hrOne,hrGeom,hBoundary⟩ :=
    OriginalUnitBallNeumannSolutionHasItsPhysicalMixedBoundaryJets.the_same_actual_ball_solution_has_all_finite_positive_half_mixed_weak_jets
  refine ⟨r,hr,hrOne,hrGeom,?_⟩
  intro O u₀ f₀ fSmooth hSmooth hf₀ hu₀ hNeumann J c tangWord₀ normCount₀ expression₀
    N ρ P Qp σ ξ weak
  have hρ : 0 < ρ := div_pos hr (by positivity)
  have hρr : ρ < r := div_lt_self hr (one_lt_pow₀ (by norm_num) (by omega))
  have hρGeom : Metric.closedBall (0 : E4) ρ ⊆ U :=
    (Metric.closedBall_subset_closedBall hρr.le).trans hrGeom
  obtain ⟨Z,hZ0,hZN,hZT,_,hZM,hZW⟩ := hBoundary O u₀ f₀ fSmooth hSmooth hf₀ hu₀ hNeumann N

  -- Use both actual smooth collar inverses and the same volume change on this half ball.
  have h954 :=
    OriginalUnitSphereNormalCollarHasActualMetricAndJacobian.the_original_unit_sphere_normal_collars_have_the_same_actual_metric_and_volume
  have hU : IsOpen U := h954.1
  let Vopen := {x : E4 | 0 < inner ℝ x (O (b₀ n₀))}
  obtain ⟨hV,hF,hJ,hFV,_,hLeftParent,hRightParent,_,_,_,_,_,_⟩ := h954.2.2.1 O
  obtain ⟨C₀,hC₀,h963⟩ :=
    OriginalUnitSphereCollarPullsBackTheSameWeakH1Jet.the_actual_normal_collar_pulls_back_the_same_unit_ball_weak_jet
      ρ hρ hρGeom
  obtain ⟨_,hQB,hWeight,hMeasure,_,_⟩ := h963 O
  have ht : Continuous t := continuous_id.inner continuous_const
  have hP : IsOpen P := Metric.isOpen_ball.inter (isOpen_lt continuous_const ht)
  have hPK : P ⊆ Metric.closedBall (0 : E4) ρ := inter_subset_left.trans Metric.ball_subset_closedBall
  have hPU := hPK.trans hρGeom
  have hLeft (z : E4) (hz : z ∈ U) : J (F O z) = z := hLeftParent z hz
  have hRight (x : E4) (hx : x ∈ Vopen) : F O (J x) = x := hRightParent x hx
  have hQV : Qp ⊆ Vopen := by
    rintro _ ⟨z,hz,rfl⟩
    exact hFV (hPU hz)
  have hJQ : MapsTo J Qp P := by
    rintro _ ⟨z,hz,rfl⟩
    rw [hLeft z (hPU hz)]
    exact hz
  have hQeq : Qp = Vopen ∩ J ⁻¹' P := by
    refine Subset.antisymm (fun x hx => ⟨hQV hx,hJQ hx⟩) ?_
    rintro x ⟨hx,hx'⟩
    exact ⟨J x,hx',hRight x hx⟩
  have hJs : ContDiffOn ℝ ∞ J Vopen := hJ
  have hVo : IsOpen Vopen := hV
  have hQ : IsOpen Qp := hQeq.symm ▸ hJs.continuousOn.isOpen_inter_preimage hVo hP
  let K := F O '' Metric.closedBall (0 : E4) ρ
  have hKc : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn (hF.continuousOn.mono hρGeom)
  have hKV : K ⊆ Vopen := by
    rintro _ ⟨z,hz,rfl⟩
    exact hFV (hρGeom hz)
  have hQK : Qp ⊆ K := Set.image_mono hPK
  have hTang : Continuous tang := continuous_id.sub (ht.smul continuous_const)
  have hFm : Measurable (F O) := by
    change Measurable (fun z : E4 => (1 - t z) • O (tang z + Real.sqrt (1 - ‖tang z‖ ^ 2) • b₀ n₀))
    exact ((continuous_const.sub ht).smul
      (O.continuous.comp (hTang.add (((continuous_const.sub (hTang.norm.pow 2)).sqrt).smul
        continuous_const)))).measurable
  have hJm : Measurable J := by
    change Measurable (fun x : E4 => tang (O.symm (‖x‖⁻¹ • x)) + (1 - ‖x‖) • b₀ n₀)
    have hNorm : Measurable (fun x : E4 => ‖x‖⁻¹ • x) := measurable_id.norm.inv.smul measurable_id
    exact (hTang.measurable.comp (O.symm.continuous.measurable.comp hNorm)).add
      (((continuous_const.sub continuous_norm).smul continuous_const).measurable)
  have hBound : Measure.map J ξ ≤ ENNReal.ofReal C₀ • σ :=
    inv_map_bound hP.measurableSet hFm hJm (fun z hz => hLeft z (hPU hz))
      (fun z hz => (hWeight z (hPK hz)).2.1) hMeasure
  have hMapAC : Measure.map J ξ ≪ σ := Measure.absolutelyContinuous_of_le_smul hBound
  run_tac liftM (recordBoundary "ACTUAL_COLLAR_INVERSE_AND_RESTRICTED_VOLUME")

  let first (j : Fin 4) (z : E4) :=
    ∑ i : Fin 4, H u₀ i (F O z) * inner ℝ (D O z (b₀ j)) (b₀ i)
  have hInv (x : E4) (hx : x ∈ Qp) (v : E4) :
      D O (J x) (fderiv ℝ J x v) = v := by
    have hxV := hQV hx
    have hF' := (hF.contDiffAt (hU.mem_nhds (hPU (hJQ hx)))).differentiableAt (by simp)
    have hJ' := (hJs.contDiffAt (hVo.mem_nhds hxV)).differentiableAt (by simp)
    have hCh := (hF'.hasFDerivAt.comp x hJ'.hasFDerivAt).fderiv
    have hNear : (F O ∘ J) =ᶠ[𝓝 x] id := by
      filter_upwards [hVo.mem_nhds hxV] with y hy
      exact hRight y hy
    have hEq := hNear.fderiv_eq (𝕜 := ℝ)
    rw [hCh, fderiv_id] at hEq
    exact congrArg (fun L : E4 →L[ℝ] E4 => L v) hEq
  have hRead (i : Fin 4) (x : E4) (hx : x ∈ Qp) :
      H u₀ i x = ∑ j : Fin 4, c j i x * first j (J x) := by
    let functional : E4 →L[ℝ] ℝ := ∑ l : Fin 4, H u₀ l x • innerSL ℝ (b₀ l)
    have hVal (v : E4) : functional v = ∑ l : Fin 4, H u₀ l x * inner ℝ v (b₀ l) := by
      simp only [functional,sum_apply,smul_apply,smul_eq_mul,innerSL_apply_apply]
      apply Finset.sum_congr rfl
      intro l _
      rw [real_inner_comm v (b₀ l)]
    have hValG (j : Fin 4) : first j (J x) = functional (D O (J x) (b₀ j)) := by
      rw [hVal]
      change (∑ l : Fin 4, H u₀ l (F O (J x)) * inner ℝ (D O (J x) (b₀ j)) (b₀ l)) = _
      rw [hRight x (hQV hx)]
    have hValB : functional (b₀ i) = H u₀ i x := by
      rw [hVal]
      change (∑ l : Fin 4, H u₀ l x * inner ℝ (b i) (b l)) = _
      simp [inner_b, mul_ite]
    calc
      _ = functional (b₀ i) := hValB.symm
      _ = functional (D O (J x) (fderiv ℝ J x (b₀ i))) := by rw [hInv x hx]
      _ = ∑ j : Fin 4, c j i x * functional (D O (J x) (b₀ j)) :=
        (basis_eval (functional.comp (D O (J x))) (fderiv ℝ J x (b₀ i))).symm
      _ = _ := by simp only [hValG]

  let z := readWord Z
  let vp (w : List (Fin 4)) := evaluate J z (expression J w)
  have hZMword (w : List (Fin 4)) (hw : w.length ≤ N) : MemLp (z w) 2 σ := word_mem hZM w hw
  have hZWword (w : List (Fin 4)) (hw : w.length < N) :
      Weak P (z w) (fun i => z (w ++ [i])) := word_weak hZW w hw
  have hFirstWord (i : Fin 4) : z [i] =ᵐ[σ] first i := by
    by_cases hi : i = n
    · subst i
      exact hZN
    · let ℓ : Dir := ⟨i,hi⟩
      have he := append_tangential [] ℓ
      change Z (normCount ([] ++ [ℓ.val])) (tangWord ([] ++ [ℓ.val])) =ᵐ[σ] first ℓ.val
      rw [he.1,he.2]
      exact hZT ℓ
  have hMem (w : List (Fin 4)) (hw : w.length ≤ N) : MemLp (vp w) 2 ξ := by
    apply evaluate_mem hQ hQK hKV hKc hJm hC₀ hBound
    intro p hp
    obtain ⟨hs,hl⟩ := term_bounds hVo hJs w p hp
    exact ⟨hs.continuousOn,hZMword p.2 (hl.trans hw)⟩
  have hWeak (w : List (Fin 4)) (hw : w.length < N) :
      Weak Qp (vp w) (fun i => vp (w ++ [i])) := by
    apply evaluate_weak
    intro p hp
    obtain ⟨hs,hl⟩ := term_bounds hVo hJs w p hp
    have hSmall := hl.trans_lt hw
    exact weak_push_product hP hQ hVo hQK hKV hKc hJs hJm hJQ hC₀ hBound hs
      (hZMword p.2 hSmall.le)
      (fun i => hZMword (p.2 ++ [i]) (by simp only [List.length_append, List.length_singleton]; omega))
      (hZWword p.2 hSmall)
  run_tac liftM (recordBoundary "EXACT_FINITE_CARTESIAN_CHAIN_EXPANSION")

  refine ⟨hQ,hQB,fun y hy => hLeft y (hPU hy),fun x hx => hRight x (hQV hx),
    Z,vp,hZ0,hZM,hZW,?_,?_,fun w _ => EventuallyEq.rfl,hMem,hWeak⟩
  · have hA : (fun x => z [] (J x)) =ᵐ[ξ] fun x => V u₀ (F O (J x)) :=
      ae_eq_comp' hJm.aemeasurable hZ0 hMapAC
    filter_upwards [hA, ae_restrict_mem hQ.measurableSet] with x hx hQx
    change evaluate J z (expression J []) x = V u₀ x
    rw [evaluate_nil,hx,hRight x (hQV hQx)]
  · intro i _
    have hAll : ∀ᵐ x ∂ξ, ∀ j : Fin 4, z [j] (J x) = first j (J x) :=
      eventually_all.mpr fun j => ae_eq_comp' hJm.aemeasurable (hFirstWord j) hMapAC
    filter_upwards [hAll, ae_restrict_mem hQ.measurableSet] with x hx hQx
    change evaluate J z (expression J [i]) x = H u₀ i x
    rw [evaluate_single,hRead i x hQx]
    exact Finset.sum_congr rfl fun j _ => congrArg (c j i x * ·) (hx j)

run_cmd recordBoundary "SAME_ORIGINAL_PHYSICAL_CARTESIAN_JETS"

end KnotHolonomy.ProofExecution20261113.OriginalNeumannBoundaryJetsReturnToTheSamePhysicalCartesianChart
