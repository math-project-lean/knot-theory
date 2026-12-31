import KnotHolonomy.ProofExecution20261113.OriginalNeumannSolutionHasAllGlobalCartesianWeakJets

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalNeumannSolutionHasItsCompatibleWordFamilyAndPoissonValues

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1021:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f29eb6f1b668_B1021_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B1021" then
    IO.FS.withFile "B1021_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

open OriginalNeumannSolutionHasAllGlobalCartesianWeakJets

private abbrev E := S4StereographicMetric.E4
private abbrev b := S4StereographicMetric.basis
private abbrev m : Measure E := volume
private abbrev B : Set E := Metric.ball (0 : E) 1
private abbrev rvol (Ω : Set E) := m.restrict Ω
private abbrev μ := rvol B
private abbrev LpB := Lp ℝ 2 μ
private abbrev T := PiLp 2 (fun _ : Fin 5 => LpB)
private abbrev d (φ : E → ℝ) (j : Fin 4) (x : E) := fderiv ℝ φ x (b j)
private abbrev value (v : T) : E → ℝ := (v 0 : LpB)
private abbrev gradient (v : T) (j : Fin 4) : E → ℝ := (v j.succ : LpB)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private def WeakOn (Ω : Set E) (u : E → ℝ) (g : Fin 4 → E → ℝ) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ j : Fin 4, (∫ x, g j x * φ x ∂(rvol Ω)) = -(∫ x, u x * d φ j x ∂(rvol Ω))

private theorem zero_outside {f : E → ℝ} {Ω : Set E} (hs : tsupport f ⊆ Ω)
    {x : E} (hx : x ∉ Ω) : f x = 0 := by
  by_contra h
  exact hx (hs (subset_closure h))

private theorem derivative_memLp {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (j : Fin 4) : MemLp (d φ j) 2 m := by
  have hd : Continuous (d φ j) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  exact hd.memLp_of_hasCompactSupport (hc.fderiv_apply ℝ (b j))

private theorem compact_test_jet (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hComp : HasCompactSupport φ)
    (hSupp : tsupport φ ⊆ B) :
    ∃ v : T, WeakOn B (value v) (gradient v) ∧ value v =ᵐ[μ] φ ∧
      ∀ i : Fin 4, gradient v i =ᵐ[μ] d φ i := by
  have hGlobal : MemLp φ 2 m := hφ.continuous.memLp_of_hasCompactSupport hComp
  have hDGlobal (j : Fin 4) : MemLp (d φ j) 2 m := derivative_memLp hφ hComp j
  have hf := hGlobal.restrict B
  have hg (i : Fin 4) := (hDGlobal i).restrict B
  let v : T := WithLp.toLp 2 (Fin.cases (hf.toLp φ) (fun j => (hg j).toLp (d φ j)))
  have hv : value v =ᵐ[μ] φ := hf.coeFn_toLp
  have hd (j : Fin 4) : gradient v j =ᵐ[μ] d φ j := (hg j).coeFn_toLp
  refine ⟨v, ?_, hv, hd⟩
  intro ψ hψ hψC _ j
  have hψGlobal : MemLp ψ 2 m := hψ.continuous.memLp_of_hasCompactSupport hψC
  have hψD : MemLp (d ψ j) 2 m := derivative_memLp hψ hψC j
  have hLeftRep : (∫ x, gradient v j x * ψ x ∂μ) = ∫ x, d φ j x * ψ x ∂μ :=
    integral_congr_ae ((hd j).mul (Filter.EventuallyEq.rfl : ψ =ᵐ[μ] ψ))
  have hRightRep : (∫ x, value v x * d ψ j x ∂μ) = ∫ x, φ x * d ψ j x ∂μ :=
    integral_congr_ae (hv.mul (Filter.EventuallyEq.rfl : d ψ j =ᵐ[μ] d ψ j))
  have hsD : tsupport (d φ j) ⊆ B := (tsupport_fderiv_apply_subset ℝ (b j)).trans hSupp
  have hLeft : (∫ x, d φ j x * ψ x ∂μ) = ∫ x, d φ j x * ψ x ∂m := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    change d φ j x * ψ x = 0
    rw [zero_outside hsD hx, zero_mul]
  have hRight : (∫ x, φ x * d ψ j x ∂μ) = ∫ x, φ x * d ψ j x ∂m := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    change φ x * d ψ j x = 0
    rw [zero_outside hSupp hx, zero_mul]
  have hIBP : (∫ x, φ x * d ψ j x ∂m) = -(∫ x, d φ j x * ψ x ∂m) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((hDGlobal j).integrable_mul hψGlobal) (hGlobal.integrable_mul hψD)
      (hGlobal.integrable_mul hψGlobal)
      (fun x _ => hφ.differentiable (by simp) x) (fun x _ => hψ.differentiable (by simp) x)
  rw [hLeftRep, hRightRep, hLeft, hRight, hIBP, neg_neg]

private theorem directional_smooth {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ ∞ (d f i) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem directional_second_symmetric {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (i j : Fin 4) (x : E) :
    d (d f i) j x = d (d f j) i x := by
  have hD : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have hEval (k l : Fin 4) :
      d (d f k) l x =
        fderiv ℝ (fderiv ℝ f) x (b l) (b k) := by
    let eval := ContinuousLinearMap.apply ℝ ℝ (b k)
    have hOuter : HasFDerivAt eval eval (fderiv ℝ f x) := eval.hasFDerivAt
    have hChain := hOuter.comp x (hD x).hasFDerivAt
    exact congrArg (fun L : E →L[ℝ] ℝ => L (b l)) hChain.fderiv
  have hSymm : IsSymmSndFDerivAt ℝ f x := hf.contDiffAt.isSymmSndFDerivAt (by simp)
  rw [hEval i j, hEval j i]
  exact hSymm.eq (b j) (b i)


private abbrev Flat (Q : Set E) (g : Fin 4 → E → ℝ) (f : E → ℝ) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q →
    (∑ i : Fin 4, ∫ x, g i x * d φ i x ∂(rvol Q)) = -(∫ x, f x * φ x ∂(rvol Q))

private theorem continuous_ball_mem {y : E} {r : ℝ} {f : E → ℝ} (hf : Continuous f) :
    MemLp f 2 (rvol (Metric.ball y r)) := by
  let _ : IsFiniteMeasure (rvol (Metric.ball y r)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  obtain ⟨M,hM⟩ := (isCompact_closedBall y r).exists_bound_of_continuousOn hf.continuousOn
  have hconst : MemLp (fun _ : E => M) 2 (rvol (Metric.ball y r)) := memLp_const M
  apply hconst.mono hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := m) Metric.isOpen_ball.measurableSet] with x hx
  exact (hM x (Metric.ball_subset_closedBall hx)).trans (le_abs_self M)

private theorem test_integrable_global {Q : Set E} (hQ : MeasurableSet Q)
    {f φ : E → ℝ} (h : Integrable (fun x => f x * φ x) (rvol Q)) (hs : tsupport φ ⊆ Q) :
    Integrable (fun x => f x * φ x) m := by
  have hi := (integrable_indicator_iff hQ).2 h
  apply hi.congr
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ Q
    · simp [hx]
    · simp [hx, zero_outside hs hx]

private theorem smooth_forcing_ibp {y : E} {r : ℝ} {f φ : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Metric.ball y r) (j : Fin 4) :
    (∫ x, f x * d φ j x ∂(rvol (Metric.ball y r))) =
      -(∫ x, d f j x * φ x ∂(rvol (Metric.ball y r))) := by
  let Q := Metric.ball y r
  have hQ : MeasurableSet Q := Metric.isOpen_ball.measurableSet
  have hDf := continuous_ball_mem (y := y) (r := r) (directional_smooth hf j).continuous
  have hF := continuous_ball_mem (y := y) (r := r) hf.continuous
  have hTest : MemLp φ 2 (rvol Q) := (hφ.continuous.memLp_of_hasCompactSupport (μ := m) hc).restrict Q
  have hDTest := (derivative_memLp hφ hc j).restrict Q
  have hsD : tsupport (d φ j) ⊆ Q := (tsupport_fderiv_apply_subset ℝ (b j)).trans hs
  have hGlobal : (∫ x, f x * d φ j x ∂m) = -(∫ x, d f j x * φ x ∂m) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (test_integrable_global hQ (hDf.integrable_mul hTest) hs)
      (test_integrable_global hQ (hF.integrable_mul hDTest) hsD)
      (test_integrable_global hQ (hF.integrable_mul hTest) hs)
      (fun x _ => hf.differentiable (by simp) x) (fun x _ => hφ.differentiable (by simp) x)
  have hFull (g : E → ℝ) {ψ : E → ℝ} (hS : tsupport ψ ⊆ Q) :
      (∫ x, g x * ψ x ∂(rvol Q)) = ∫ x, g x * ψ x ∂m :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [zero_outside hS hx, mul_zero])
  rw [hFull f hsD, hFull (d f j) hs]
  exact hGlobal

private theorem flat_derivative {y : E} {r : ℝ} {f : E → ℝ} {g : Fin 4 → E → ℝ}
    (G : Fin 4 → Fin 4 → E → ℝ) (hf : ContDiff ℝ ∞ f)
    (hEq : Flat (Metric.ball y r) g f)
    (hG : ∀ j, WeakOn (Metric.ball y r) (g j) (fun k => G k j))
    (hSymm : ∀ k j, G k j = G j k) (j : Fin 4) :
    Flat (Metric.ball y r) (fun k => G k j) (d f j) := by
  intro φ hφ hComp hSupp
  let Q := Metric.ball y r
  have hSuppD (k : Fin 4) : tsupport (d φ k) ⊆ Q :=
    (tsupport_fderiv_apply_subset ℝ (b k)).trans hSupp
  have hOld := hEq (d φ j) (directional_smooth hφ j) (hComp.fderiv_apply ℝ (b j)) (hSuppD j)
  calc
    _ = ∑ k : Fin 4, ∫ x, G j k x * d φ k x ∂(rvol Q) :=
      Finset.sum_congr rfl (fun k _ => integral_congr_ae (Eventually.of_forall fun x =>
        congrArg (fun p : E → ℝ => p x * d φ k x) (hSymm k j)))
    _ = ∑ k : Fin 4, -(∫ x, g k x * d (d φ k) j x ∂(rvol Q)) :=
      Finset.sum_congr rfl (fun k _ =>
        hG k (d φ k) (directional_smooth hφ k) (hComp.fderiv_apply ℝ (b k)) (hSuppD k) j)
    _ = ∑ k : Fin 4, -(∫ x, g k x * d (d φ j) k x ∂(rvol Q)) :=
      Finset.sum_congr rfl (fun k _ => by simp only [fun x => directional_second_symmetric hφ k j x])
    _ = -(∑ k : Fin 4, ∫ x, g k x * d (d φ j) k x ∂(rvol Q)) := Finset.sum_neg_distrib _
    _ = -(∫ x, d f j x * φ x ∂(rvol Q)) := by
      rw [hOld, neg_neg, smooth_forcing_ibp hf hφ hComp hSupp]

private abbrev Word := List (Fin 4)
private abbrev Family := Word → LpB

private def samePairing (f g : E → ℝ) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
    (∫ x, f x * φ x ∂μ) = ∫ x, g x * φ x ∂μ

private theorem testedEquality {f g : E → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hPair : samePairing f g) : f =ᵐ[μ] g := by
  let _ : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have hDiff : LocallyIntegrableOn (fun x => f x - g x) B μ :=
    ((hf.sub hg).integrable (by norm_num)).integrableOn.locallyIntegrableOn
  have hZero : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
      (∫ x, φ x • (f x - g x) ∂μ) = 0 := by
    intro φ hφ hK hSupp
    have hφL : MemLp φ 2 μ := (hφ.continuous.memLp_of_hasCompactSupport (μ := m) hK).restrict B
    have hLeft : Integrable (fun x => f x * φ x) μ := hf.integrable_mul hφL
    have hRight : Integrable (fun x => g x * φ x) μ := hg.integrable_mul hφL
    have hProduct : (fun x => φ x • (f x - g x)) = fun x => f x * φ x - g x * φ x := by
      funext x
      change φ x * (f x - g x) = _
      ring
    rw [hProduct, integral_sub hLeft hRight, hPair φ hφ hK hSupp, sub_self]
  have h := Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero hDiff hZero
  filter_upwards [h, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hxB
  exact sub_eq_zero.mp (hx hxB)

private def finiteArray (u : T) (N : ℕ) (Z : Family) : Prop :=
  Z [] = u 0 ∧ (∀ j : Fin 4, Z [j] = u j.succ) ∧
    ∀ w : Word, w.length ≤ N → WeakOn B (Z w) (fun j x => Z (w ++ [j]) x)

private theorem finiteArraysAgree {u : T} {M N : ℕ} {F G : Family}
    (hF : finiteArray u M F) (hG : finiteArray u N G)
    (w : Word) (hM : w.length ≤ M+1) (hN : w.length ≤ N+1) :
    F w = G w := by
  induction w using List.reverseRecOn with
  | nil => exact hF.1.trans hG.1.symm
  | append_singleton w j ih =>
    have hlen : (w ++ [j]).length = w.length + 1 := by simp
    have hwM : w.length ≤ M := by omega
    have hwN : w.length ≤ N := by omega
    have hPrev := ih (by omega) (by omega)
    apply Lp.ext
    apply testedEquality (Lp.memLp _) (Lp.memLp _)
    intro φ hφ hc hs
    rw [hF.2.2 w hwM φ hφ hc hs j, hG.2.2 w hwN φ hφ hc hs j, hPrev]

private theorem appendedWeakPairCommutes (Z : Family)
    (hW : ∀ w : Word, WeakOn B (Z w) (fun j x => Z (w ++ [j]) x)) (w : Word) (i j : Fin 4) :
    Z (w ++ [i,j]) = Z (w ++ [j,i]) := by
  apply Lp.ext
  apply testedEquality (Lp.memLp _) (Lp.memLp _)
  intro φ hφ hc hs
  have hSupp (k : Fin 4) : tsupport (d φ k) ⊆ B :=
    (tsupport_fderiv_apply_subset ℝ (b k)).trans hs
  have hi := hW (w ++ [i]) φ hφ hc hs j
  have hj := hW (w ++ [j]) φ hφ hc hs i
  have hji := hW w (d φ j) (directional_smooth hφ j) (hc.fderiv_apply ℝ (b j)) (hSupp j) i
  have hij := hW w (d φ i) (directional_smooth hφ i) (hc.fderiv_apply ℝ (b i)) (hSupp i) j
  calc
    _ = -(∫ x, Z (w ++ [i]) x * d φ j x ∂μ) := by
      simpa only [List.append_assoc, List.singleton_append] using hi
    _ = ∫ x, Z w x * d (d φ j) i x ∂μ := by rw [hji, neg_neg]
    _ = ∫ x, Z w x * d (d φ i) j x ∂μ := by
      simp only [fun x => directional_second_symmetric hφ j i x]
    _ = -(∫ x, Z (w ++ [j]) x * d φ i x ∂μ) := by rw [hij, neg_neg]
    _ = _ := by
      simpa only [List.append_assoc, List.singleton_append] using hj.symm

run_cmd recordBoundary "WEAK_TEST_UNIQUENESS_AND_MIXED_WORD_COMMUTATION"

private theorem flatOriginal (u : T) (f : LpB) (fSmooth : E → ℝ)
    (hf : (fun x => f x) =ᵐ[μ] fSmooth)
    (hVar : ∀ v : T, WeakOn B (value v) (gradient v) →
      (∑ i : Fin 4, ∫ x, gradient u i x * gradient v i x ∂μ) =
        -(∫ x, f x * value v x ∂μ)) :
    Flat B (gradient u) fSmooth := by
  intro φ hφ hc hs
  obtain ⟨v, hW, hv, hd⟩ := compact_test_jet φ hφ hc hs
  have h := hVar v hW
  have hSum :
      (∑ i : Fin 4, ∫ x, gradient u i x * gradient v i x ∂μ) =
        ∑ i : Fin 4, ∫ x, gradient u i x * d φ i x ∂μ := by
    apply Finset.sum_congr rfl
    intro i _
    exact integral_congr_ae ((EventuallyEq.rfl : gradient u i =ᵐ[μ] gradient u i).mul (hd i))
  have hBody : (∫ x, f x * value v x ∂μ) = ∫ x, fSmooth x * φ x ∂μ :=
    integral_congr_ae (hf.mul hv)
  rwa [hSum, hBody] at h

private abbrev forceWord (f : E → ℝ) (w : Word) : E → ℝ := w.foldl (fun g j => d g j) f

private theorem forceWord_append (f : E → ℝ) (w : Word) (j : Fin 4) :
    forceWord f (w ++ [j]) = d (forceWord f w) j := by
  simp only [forceWord, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem forceWord_smooth {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (w : Word) :
    ContDiff ℝ ∞ (forceWord f w) := by
  induction w using List.reverseRecOn with
  | nil => exact hf
  | append_singleton w j ih => rw [forceWord_append]; exact directional_smooth ih j

private theorem flatAllWords (Z : Family) (f : E → ℝ) (hf : ContDiff ℝ ∞ f)
    (hW : ∀ w : Word, WeakOn B (Z w) (fun j x => Z (w ++ [j]) x))
    (hSymm : ∀ (w : Word) (i j : Fin 4), Z (w ++ [i,j]) = Z (w ++ [j,i]))
    (hBase : Flat B (fun j x => Z [j] x) f) (w : Word) :
    Flat B (fun j x => Z (w ++ [j]) x) (forceWord f w) := by
  induction w using List.reverseRecOn with
  | nil => exact hBase
  | append_singleton w j ih =>
    let G (k l : Fin 4) (x : E) := Z ((w ++ [l]) ++ [k]) x
    have hG (l : Fin 4) : WeakOn B (Z (w ++ [l])) (fun k => G k l) := hW (w ++ [l])
    have hSym (k l : Fin 4) : G k l = G l k := by
      have he : Z ((w ++ [l]) ++ [k]) = Z ((w ++ [k]) ++ [l]) := by
        simpa only [List.append_assoc, List.singleton_append] using hSymm w l k
      exact congrArg (fun (a : LpB) => (a : E → ℝ)) he
    rw [forceWord_append]
    exact flat_derivative G (forceWord_smooth hf w) ih hG hSym j

private theorem poissonWordValue (Z : Family) (f : E → ℝ) (hf : ContDiff ℝ ∞ f)
    (hW : ∀ w : Word, WeakOn B (Z w) (fun j x => Z (w ++ [j]) x))
    (hF : ∀ w : Word, Flat B (fun j x => Z (w ++ [j]) x) (forceWord f w)) (w : Word) :
    (fun x => ∑ j : Fin 4, Z (w ++ [j,j]) x) =ᵐ[μ] forceWord f w := by
  have hLeft : MemLp (fun x => ∑ j : Fin 4, Z (w ++ [j,j]) x) 2 μ :=
    memLp_finsetSum Finset.univ (fun j _ => Lp.memLp (Z (w ++ [j,j])))
  have hRight : MemLp (forceWord f w) 2 μ := continuous_ball_mem (forceWord_smooth hf w).continuous
  apply testedEquality hLeft hRight
  intro φ hφ hc hs
  have hTest : MemLp φ 2 μ := (hφ.continuous.memLp_of_hasCompactSupport (μ := m) hc).restrict B
  have hProd (j : Fin 4) (_ : j ∈ (Finset.univ : Finset (Fin 4))) :
      Integrable (fun x => Z (w ++ [j,j]) x * φ x) μ :=
    (Lp.memLp (Z (w ++ [j,j]))).integrable_mul hTest
  have hD (j : Fin 4) :
      (∫ x, Z (w ++ [j,j]) x * φ x ∂μ) = -(∫ x, Z (w ++ [j]) x * d φ j x ∂μ) := by
    simpa only [List.append_assoc, List.singleton_append] using
      hW (w ++ [j]) φ hφ hc hs j
  calc
    _ = ∫ x, ∑ j : Fin 4, Z (w ++ [j,j]) x * φ x ∂μ := by
      simp only [Finset.sum_mul]
    _ = ∑ j : Fin 4, ∫ x, Z (w ++ [j,j]) x * φ x ∂μ :=
      integral_finsetSum Finset.univ hProd
    _ = -(∑ j : Fin 4, ∫ x, Z (w ++ [j]) x * d φ j x ∂μ) := by
      simp only [hD, Finset.sum_neg_distrib]
    _ = _ := by rw [hF w φ hφ hc hs, neg_neg]

run_cmd recordBoundary "SIGNED_FLAT_EQUATION_AND_ACTUAL_POISSON_VALUE_AT_EVERY_WORD"

set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
theorem same_original_neumann_solution_has_compatible_all_order_words_with_literal_body_forcing :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let d := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ u x (b i);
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
  ∀ (u : T) (f : LpB) (fSmooth : E4 → ℝ),
      ContDiff ℝ ∞ fSmooth → (fun x => f x) =ᵐ[μ] fSmooth →
      W B (V u) (H u) →
      (∀ v : T, W B (V v) (H v) →
        (∑ i : Fin 4, ∫ x : E4, H u i x * H v i x ∂μ) =
          -(∫ x : E4, f x * V v x ∂μ)) →
      let force := fun (w : List (Fin 4)) => w.foldl (fun g j => d g j) fSmooth;
      ∃ Z : List (Fin 4) → LpB,
        Z [] = u 0 ∧ (∀ j : Fin 4, Z [j] = u j.succ) ∧
        (∀ w, W B (Z w) (fun j x => Z (w ++ [j]) x)) ∧
        (∀ (w : List (Fin 4)) (i j : Fin 4), Z (w ++ [i,j]) = Z (w ++ [j,i])) ∧
        ∀ w : List (Fin 4),
          (fun x => ∑ j : Fin 4, Z (w ++ [j,j]) x) =ᵐ[μ] force w := by
  intro E4 b₀ d₀ m₀ B₀ μ₀ LpB₀ T₀ V₀ H₀ W₀ u f fSmooth hSmooth hf hWeak hNeumann force
  classical
  have hFinite (N : ℕ) : ∃ Z : Family, finiteArray u N Z :=
    same_original_neumann_solution_has_every_finite_global_cartesian_weak_order
      u f fSmooth hSmooth hf hWeak hNeumann N
  choose F hF using hFinite
  let Z (w : Word) := F w.length w
  have hBase : Z [] = u 0 := (hF 0).1
  have hFirst (j : Fin 4) : Z [j] = u j.succ := (hF 1).2.1 j
  have hGlobal (w : Word) : WeakOn B (Z w) (fun j x => Z (w ++ [j]) x) := by
    intro φ hφ hc hs j
    have hZ : Z (w ++ [j]) = F w.length (w ++ [j]) :=
      finiteArraysAgree (hF (w ++ [j]).length) (hF w.length) (w ++ [j])
        (by omega) (by simp)
    have hw := (hF w.length).2.2 w le_rfl φ hφ hc hs j
    change (∫ x, Z (w ++ [j]) x * φ x ∂μ) = -(∫ x, Z w x * d φ j x ∂μ)
    rw [hZ]
    exact hw
  run_tac liftM (recordBoundary "SAME_B1012_FINITE_ARRAYS_GIVE_ONE_COHERENT_FAMILY")
  have hMixed := appendedWeakPairCommutes Z hGlobal
  have hFlatBase : Flat B (fun j x => Z [j] x) fSmooth := by
    intro φ hφ hc hs
    simp only [hFirst]
    exact flatOriginal u f fSmooth hf hNeumann φ hφ hc hs
  have hFlat := flatAllWords Z fSmooth hSmooth hGlobal hMixed hFlatBase
  refine ⟨Z, hBase, hFirst, hGlobal, hMixed, ?_⟩
  exact poissonWordValue Z fSmooth hSmooth hGlobal hFlat

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalNeumannSolutionHasItsCompatibleWordFamilyAndPoissonValues
