import KnotHolonomy.ProofExecution20261113.OriginalASDSameNativeReadAndHaarRestoreAgreeInAllTwentyOneSlots
import KnotHolonomy.ProofExecution20261113.OriginalASDLocallyTransportedEndJetsHaveOneGlobalL2Representative
import KnotHolonomy.ProofExecution20261113.OriginalASDOneArclengthProfilePastesItsActualFourPhysicalWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDAffineH2InputUsesTheSameBoundedSixSlotTransfer

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 520000
set_option maxHeartbeats 28000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDOverlapBoundedLocalReturnsSummablyEnterTheNativeCompletion

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1317:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_4d92d1c2d9a1_B1317_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open scoped InnerProductSpace

universe a b c

private theorem two_norm_square_integral {P F : Type*}
    [MeasurableSpace P] [NormedAddCommGroup F] (μ : Measure P) (u : Lp F 2 μ) :
    ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  have hi : 0 ≤ ∫ x, ‖u x‖ ^ (2 : ℝ) ∂μ :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  rw [Lp.norm_def, (Lp.memLp u).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hi _), ← Real.rpow_natCast, ← Real.rpow_mul hi]
  norm_num

private theorem integrable_square {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F]
    {μ : Measure P} (u : Lp F 2 μ) : Integrable (fun x => ‖u x‖ ^ 2) μ :=
  (Lp.memLp u).integrable_norm_pow (p := 2) (by norm_num)

private theorem finite_overlap_values {P F : Type*} [NormedAddCommGroup F]
    (U : ℕ → Set P) (N : ℕ)
    (hCount : ∀ (I : Finset ℕ) (x : P),
      (@Finset.filter ℕ (fun m => x ∈ U m) (fun m => Classical.propDecidable (x ∈ U m)) I).card ≤ N)
    (I : Finset ℕ) (x : P) (f : ℕ → F) (hZero : ∀ m, x ∉ U m → f m = 0) :
    ‖∑ m ∈ I, f m‖ ^ 2 ≤ (N : ℝ) * ∑ m ∈ I, ‖f m‖ ^ 2 := by
  classical
  let A := I.filter (fun m => x ∈ U m)
  have hAI : A ⊆ I := Finset.filter_subset _ _
  have hAZ : ∀ m ∈ I, m ∉ A → f m = 0 := by
    intro m hm hn
    apply hZero m
    intro hx
    exact hn (Finset.mem_filter.mpr ⟨hm,hx⟩)
  have hSum : ∑ m ∈ A, f m = ∑ m ∈ I, f m := Finset.sum_subset hAI hAZ
  have hNm : (A.card : ℝ) ≤ N := by exact_mod_cast hCount I x
  have hSq : (∑ m ∈ A, ‖f m‖) ^ 2 ≤ (A.card : ℝ) * ∑ m ∈ A, ‖f m‖ ^ 2 := by
    simpa [mul_comm] using (Finset.sum_mul_sq_le_sq_mul_sq A
      (fun m => ‖f m‖) (fun _ => (1 : ℝ)))
  have hLe : ∑ m ∈ A, ‖f m‖ ^ 2 ≤ ∑ m ∈ I, ‖f m‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hAI (fun m _ _ => sq_nonneg ‖f m‖)
  rw [← hSum]
  calc
    ‖∑ m ∈ A, f m‖ ^ 2 ≤ (∑ m ∈ A, ‖f m‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (A.card : ℝ) * ∑ m ∈ A, ‖f m‖ ^ 2 := hSq
    _ ≤ (N : ℝ) * ∑ m ∈ I, ‖f m‖ ^ 2 := mul_le_mul hNm hLe
      (Finset.sum_nonneg (fun m _ => sq_nonneg ‖f m‖)) (Nat.cast_nonneg N)

private theorem finite_overlap_Lp {P F : Type*}
    [MeasurableSpace P] [NormedAddCommGroup F] (μ : Measure P)
    (U : ℕ → Set P) (N : ℕ)
    (hCount : ∀ (I : Finset ℕ) (x : P),
      (@Finset.filter ℕ (fun m => x ∈ U m) (fun m => Classical.propDecidable (x ∈ U m)) I).card ≤ N)
    (f : ℕ → Lp F 2 μ) (hZero : ∀ m, ∀ᵐ x ∂μ, x ∉ U m → f m x = 0)
    (I : Finset ℕ) :
    ‖∑ m ∈ I, f m‖ ^ 2 ≤ (N : ℝ) * ∑ m ∈ I, ‖f m‖ ^ 2 := by
  have hAll : ∀ᵐ x ∂μ, ∀ m, x ∉ U m → f m x = 0 := ae_all_iff.mpr hZero
  have hLhs := integrable_square (∑ m ∈ I, f m)
  have hRhs : Integrable (fun x => ∑ m ∈ I, ‖f m x‖ ^ 2) μ :=
    integrable_finsetSum I (fun m _ => integrable_square (f m))
  have hAE : ∀ᵐ x ∂μ, ‖(∑ m ∈ I, f m : Lp F 2 μ) x‖ ^ 2 ≤
      (N : ℝ) * ∑ m ∈ I, ‖f m x‖ ^ 2 := by
    filter_upwards [Lp.coeFn_fun_finsetSum I f,hAll] with x hs hx
    rw [hs]
    exact finite_overlap_values U N hCount I x (fun m => f m x) hx
  rw [two_norm_square_integral μ]
  calc
    _ ≤ ∫ x, (N : ℝ) * ∑ m ∈ I, ‖f m x‖ ^ 2 ∂μ :=
      integral_mono_ae hLhs (hRhs.const_mul _) hAE
    _ = _ := by
      rw [integral_const_mul,integral_finsetSum I (fun m _ => integrable_square (f m))]
      simp only [two_norm_square_integral μ]

run_cmd recordBoundary "FINITE_OVERLAP_CAUCHY_SCHWARZ_IN_ACTUAL_L2_SLOTS"

private theorem actual_summable_of_square_tail {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (f : ℕ → E) (N : ℕ) (h : Summable (fun m => ‖f m‖ ^ 2))
    (hFin : ∀ I : Finset ℕ, ‖∑ m ∈ I, f m‖ ^ 2 ≤ (N : ℝ) * ∑ m ∈ I, ‖f m‖ ^ 2) :
    Summable f := by
  refine summable_iff_vanishing_norm.mpr fun ε hε => ?_
  let K : ℝ := (N : ℝ) + 1
  have hK : 0 < K := by change 0 < (N : ℝ) + 1; positivity
  obtain ⟨I,hI⟩ := summable_iff_vanishing_norm.mp h (ε ^ 2 / K) (div_pos (sq_pos_of_pos hε) hK)
  refine ⟨I,fun J hJ => ?_⟩
  have hSum : 0 ≤ ∑ m ∈ J, ‖f m‖ ^ 2 :=
    Finset.sum_nonneg fun m _ => sq_nonneg ‖f m‖
  have hSmall : ∑ m ∈ J, ‖f m‖ ^ 2 < ε ^ 2 / K := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg hSum] using hI J hJ
  have hk : (N : ℝ) ≤ K := by dsimp [K]; linarith
  have hLt : ‖∑ m ∈ J, f m‖ ^ 2 < ε ^ 2 := by
    calc
      _ ≤ (N : ℝ) * ∑ m ∈ J, ‖f m‖ ^ 2 := hFin J
      _ ≤ K * ∑ m ∈ J, ‖f m‖ ^ 2 := mul_le_mul_of_nonneg_right hk hSum
      _ < _ := by
        have ht := mul_lt_mul_of_pos_left hSmall hK
        have hc : K * (ε ^ 2 / K) = ε ^ 2 := by field_simp
        rwa [hc] at ht
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hLt

set_option linter.style.haveILetI false in
private theorem active_set_finite {P : Type*} (U : ℕ → Set P) (N : ℕ)
    (hCount : ∀ (I : Finset ℕ) (x : P),
      (@Finset.filter ℕ (fun m => x ∈ U m) (fun m => Classical.propDecidable (x ∈ U m)) I).card ≤ N)
    (x : P) : {m : ℕ | x ∈ U m}.Finite := by
  classical
  by_contra hNot
  let A : Set ℕ := {m : ℕ | x ∈ U m}
  have hInf : A.Infinite := hNot
  letI : Infinite A := hInf.to_subtype
  obtain ⟨s,hs⟩ := Finset.exists_card_eq (α := A) (N + 1)
  let emb : A ↪ ℕ := ⟨Subtype.val,Subtype.val_injective⟩
  let I := s.map emb
  have hAll : ∀ m ∈ I, x ∈ U m := by
    intro m hm
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hm
    exact j.property
  have hf : I.filter (fun m => x ∈ U m) = I := Finset.filter_eq_self.mpr hAll
  have h := hCount I x
  rw [hf,show I.card = s.card from Finset.card_map _,hs] at h
  omega

private theorem ae_hasSum_of_supported_Lp {P F : Type*} [MeasurableSpace P]
    [NormedAddCommGroup F] {μ : Measure P} (U : ℕ → Set P) (N : ℕ)
    (hCount : ∀ (I : Finset ℕ) (x : P),
      (@Finset.filter ℕ (fun m => x ∈ U m) (fun m => Classical.propDecidable (x ∈ U m)) I).card ≤ N)
    (f : ℕ → Lp F 2 μ) (r : Lp F 2 μ) (hr : HasSum f r)
    (hZero : ∀ m, ∀ᵐ x ∂μ, x ∉ U m → f m x = 0) :
    ∀ᵐ x ∂μ, HasSum (fun m => f m x) (r x) := by
  classical
  have hAll : ∀ᵐ x ∂μ, ∀ m, x ∉ U m → f m x = 0 := ae_all_iff.mpr hZero
  have hMem : ∀ᵐ x ∂μ, ∀ n, (∑ m ∈ Finset.range n, f m : Lp F 2 μ) x =
      ∑ m ∈ Finset.range n, f m x :=
    ae_all_iff.mpr (fun n => Lp.coeFn_fun_finsetSum (Finset.range n) f)
  obtain ⟨ns,hns,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hr.tendsto_sum_nat).exists_seq_tendsto_ae
  filter_upwards [hAll,hMem,hlim] with x hx hs ht
  have hfinite := active_set_finite U N hCount x
  have hsummable : Summable (fun m => ‖f m x‖) := by
    apply (hasSum_sum_of_ne_finset_zero (s := hfinite.toFinset) ?_).summable
    intro m hm
    rw [hx m (fun h => hm (hfinite.mem_toFinset.mpr h)),norm_zero]
  apply hasSum_of_subseq_of_summable hsummable (tendsto_finset_range.comp hns.tendsto_atTop)
  simpa only [hs,Function.comp_def] using ht

run_cmd recordBoundary "FINITE_SUM_NET_AND_AE_POINTWISE_IDENTIFICATION"

set_option linter.style.haveILetI false in
private theorem sum_supported_jets {P : Type a} [MeasurableSpace P] (μ : Measure P)
    (F : Fin 3 → Type b) [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)]
    [∀ j, CompleteSpace (F j)]
    (X : Submodule ℝ (PiLp 2 (fun j => Lp (F j) 2 μ)))
    (hClosed : IsClosed (X : Set (PiLp 2 (fun j => Lp (F j) 2 μ))))
    (Y : Type c) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : ℕ → Set P) (Rloc : ℕ → Y →L[ℝ] X) (N : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hCount : ∀ (I : Finset ℕ) (x : P),
      (@Finset.filter ℕ (fun m => x ∈ U m) (fun m => Classical.propDecidable (x ∈ U m)) I).card ≤ N)
    (hZero : ∀ (m : ℕ) (y : Y) (j : Fin 3), ∀ᵐ x ∂μ,
      x ∉ U m → ((Rloc m y).val.ofLp j) x = 0)
    (hSquare : ∀ y : Y, Summable (fun m : ℕ => ‖Rloc m y‖ ^ 2) ∧
      (∑' m : ℕ, ‖Rloc m y‖ ^ 2) ≤ C ^ 2 * ‖y‖ ^ 2) :
    ∃ R : Y →L[ℝ] X, ‖R‖ ≤ Real.sqrt (N : ℝ) * C ∧
      (∀ y : Y, HasSum (fun m : ℕ => Rloc m y) (R y)) ∧
      ∀ (y : Y) (j : Fin 3), ∀ᵐ x ∂μ,
        HasSum (fun m : ℕ => ((Rloc m y).val.ofLp j) x) ((R y).val.ofLp j x) := by
  classical
  letI : CompleteSpace X := hClosed.isComplete.completeSpace_coe
  let proj (j : Fin 3) : X →L[ℝ] Lp (F j) 2 μ :=
    (PiLp.proj 2 (fun j => Lp (F j) 2 μ) j).comp X.subtypeL
  have hNorm (x : X) : ‖x‖ ^ 2 = ∑ j : Fin 3, ‖proj j x‖ ^ 2 :=
    PiLp.norm_sq_eq_of_L2 (fun j => Lp (F j) 2 μ) x.val
  have hFin (y : Y) (I : Finset ℕ) : ‖∑ m ∈ I, Rloc m y‖ ^ 2 ≤
      (N : ℝ) * ∑ m ∈ I, ‖Rloc m y‖ ^ 2 := by
    rw [hNorm]
    calc
      _ ≤ ∑ j : Fin 3, (N : ℝ) * ∑ m ∈ I, ‖proj j (Rloc m y)‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        rw [map_sum]
        exact finite_overlap_Lp μ U N hCount (fun m => proj j (Rloc m y))
          (fun m => hZero m y j) I
      _ = (N : ℝ) * ∑ m ∈ I, ∑ j : Fin 3, ‖proj j (Rloc m y)‖ ^ 2 := by
        rw [← Finset.mul_sum,Finset.sum_comm]
      _ = _ := by simp_rw [← hNorm]
  have hS (y : Y) : Summable (fun m : ℕ => Rloc m y) :=
    actual_summable_of_square_tail (fun m => Rloc m y) N (hSquare y).1 (hFin y)
  let A : Y →ₗ[ℝ] X := {
    toFun := fun y => ∑' m : ℕ, Rloc m y
    map_add' := fun y z => (hS (y+z)).hasSum.unique (by
      simpa only [map_add] using ((hS y).hasSum.add (hS z).hasSum))
    map_smul' := fun r y => (hS (r • y)).hasSum.unique (by
      simpa only [map_smul, RingHom.id_apply] using (HasSum.const_smul r (hS y).hasSum)) }
  have hCb : 0 ≤ Real.sqrt (N : ℝ) * C := mul_nonneg (Real.sqrt_nonneg _) hC
  have hBd (y : Y) : ‖A y‖ ≤ (Real.sqrt (N : ℝ) * C) * ‖y‖ := by
    have hEvery (I : Finset ℕ) : ‖∑ m ∈ I, Rloc m y‖ ≤
        Real.sqrt (N : ℝ) * C * ‖y‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hCb (norm_nonneg y))).mp
      have hSumLe := ((hSquare y).1.sum_le_tsum I (fun m _ => sq_nonneg ‖Rloc m y‖)).trans
        (hSquare y).2
      have hMul := (hFin y I).trans (mul_le_mul_of_nonneg_left hSumLe (Nat.cast_nonneg N))
      rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg N),mul_assoc]
      exact hMul
    exact le_of_tendsto ((continuous_norm.tendsto _).comp (hS y).hasSum)
      (Eventually.of_forall hEvery)
  let R : Y →L[ℝ] X := A.mkContinuous (Real.sqrt (N : ℝ) * C) hBd
  have hR (y : Y) : HasSum (fun m : ℕ => Rloc m y) (R y) := (hS y).hasSum
  refine ⟨R,A.mkContinuous_norm_le hCb hBd,hR,?_⟩
  intro y j
  exact ae_hasSum_of_supported_Lp U N hCount (fun m => proj j (Rloc m y))
    (proj j (R y)) ((proj j).hasSum (hR y)) (fun m => hZero m y j)

run_cmd recordBoundary "SAME_CLOSED_JET_SUBMODULE_AND_BOUNDED_REAL_LINEAR_RETURN"

set_option backward.isDefEq.respectTransparency false in
set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
theorem the_actual_countably_many_supported_native_H2_returns_sum_in_all_jet_slots :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  let Jnative := ASDDomains.JetSpace μ 0 2;
  let Xnative := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 2;
  ∀ (X : Submodule ℝ Jnative), (X : Set Jnative) = Xnative →
    ∀ (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y],
    ∀ (U : ℕ → Set P) (Rloc : ℕ → Y →L[ℝ] X) (N : ℕ) (C : ℝ),
      (∀ m, MeasurableSet (U m)) → 0 ≤ C →
      (∀ (I : Finset ℕ) (p : P),
        (@Finset.filter ℕ (fun m => p ∈ U m) (fun m => Classical.propDecidable (p ∈ U m)) I).card ≤ N) →
      (∀ (m : ℕ) (y : Y) (j : Fin 3), ∀ᵐ p ∂(μ : Measure P),
        p ∉ U m → ((Rloc m y).val.ofLp j) p = 0) →
      (∀ y : Y,
        Summable (fun m : ℕ => ‖Rloc m y‖ ^ 2) ∧
        (∑' m : ℕ, ‖Rloc m y‖ ^ 2) ≤ C ^ 2 * ‖y‖ ^ 2) →
      ∃ R : Y →L[ℝ] X,
        ‖R‖ ≤ Real.sqrt (N : ℝ) * C ∧
        (∀ y : Y, HasSum (fun m : ℕ => Rloc m y) (R y)) ∧
        ∀ (y : Y) (j : Fin 3), ∀ᵐ p ∂(μ : Measure P),
          HasSum (fun m : ℕ => ((Rloc m y).val.ofLp j) p) ((R y).val.ofLp j p)

:= by
  intro K disk ν omega S G P
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref b ad μ Jnative Xnative
  intro X hX Y _ _ U Rloc N C hMeas hC hCount hZero hSquare
  have hClosed : IsClosed (X : Set Jnative) := by
    rw [hX]
    exact isClosed_closure
  exact sum_supported_jets (μ : Measure P)
    (fun j : Fin 3 => CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 j.val)
    X hClosed Y U Rloc N C hC hCount hZero hSquare

run_cmd recordBoundary "DECLARATION_DONE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDOverlapBoundedLocalReturnsSummablyEnterTheNativeCompletion
