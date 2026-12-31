import KnotHolonomy.ProofExecution20261113.OriginalASDScalarHigherJetRestrictsToTheSameLowerPhysicalDomain
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeCovariantJetSupportIsDeterminedByItsZeroRead
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeReferenceOperatorsHaveTheSamePointwisePhysicalCoreAndClosedDomains

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 520000
set_option maxHeartbeats 28000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDLocallyFiniteNativeJetPatchesSumInTheSameClosedDomain

universe u

open scoped InnerProductSpace

private def phase (stage : String) : IO Unit := do
  let msg := s!"B1430:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn msg
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_51f0511285ab_B1430_BOUNDARIES.log" .append fun out => do
      out.putStrLn msg
      out.flush

run_cmd phase "ACTUAL_IMPORTS_READY"

private theorem active_finite {P : Type*} (patch : ℕ → Set P) (M : ℕ)
    (hOverlap : ∀ q (I : Finset ℕ), (∀ n ∈ I, q ∈ patch n) → I.card ≤ M)
    (q : P) : {n | q ∈ patch n}.Finite := by
  by_contra h
  obtain ⟨I,hI,hCard⟩ := (show {n | q ∈ patch n}.Infinite from h).exists_subset_card_eq (M + 1)
  have hle := hOverlap q I fun n hn => hI hn
  omega

private theorem finite_square_bound {F : Type*} [NormedAddCommGroup F]
    (I : Finset ℕ) (active : Set ℕ) (M : ℕ)
    (hOverlap : ∀ J : Finset ℕ, (↑J : Set ℕ) ⊆ active → J.card ≤ M)
    (f : ℕ → F) (hzero : ∀ n, n ∉ active → f n = 0) :
    ‖∑ n ∈ I, f n‖ ^ 2 ≤ (M : ℝ) * ∑ n ∈ I, ‖f n‖ ^ 2 := by
  classical
  let J := I.filter fun n => n ∈ active
  have hJI : J ⊆ I := Finset.filter_subset _ _
  have hJ : (↑J : Set ℕ) ⊆ active := fun n hn => (Finset.mem_filter.mp hn).2
  have hCard : (J.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hOverlap J hJ
  have hSum : (∑ n ∈ J, f n) = ∑ n ∈ I, f n :=
    Finset.sum_subset hJI fun n hn hnJ => hzero n fun hp => hnJ (Finset.mem_filter.mpr ⟨hn,hp⟩)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq J (fun _ => (1 : ℝ)) (fun n => ‖f n‖)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hCS
  have hNorm := norm_sum_le J f
  have hSq : ‖∑ n ∈ J, f n‖ ^ 2 ≤ (∑ n ∈ J, ‖f n‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hNorm _
  rw [← hSum]
  exact hSq.trans (hCS.trans (mul_le_mul hCard
    (Finset.sum_le_sum_of_subset_of_nonneg hJI fun n _ _ => sq_nonneg ‖f n‖)
    (Finset.sum_nonneg fun n _ => sq_nonneg ‖f n‖) (Nat.cast_nonneg _)))

run_cmd phase "FINITE_ACTIVE_SQUARE_BOUND"

section ActualMeasure

variable {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {μ : Measure P}

private theorem square_norm_integral (f : Lp F 2 μ) :
    ‖f‖ ^ 2 = ∫ q, ‖f q‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private theorem lp_finite_square_bound
    (patch : ℕ → Set P) (M : ℕ)
    (hOverlap : ∀ q (I : Finset ℕ), (∀ n ∈ I, q ∈ patch n) → I.card ≤ M)
    (f : ℕ → Lp F 2 μ) (hzero : ∀ n, ∀ᵐ q ∂μ, q ∉ patch n → f n q = 0)
    (I : Finset ℕ) :
    ‖∑ n ∈ I, f n‖ ^ 2 ≤ (M : ℝ) * ∑ n ∈ I, ‖f n‖ ^ 2 := by
  have hInt (z : Lp F 2 μ) : Integrable (fun q => ‖z q‖ ^ 2) μ :=
    (Lp.memLp z).integrable_norm_pow (by norm_num)
  have hAll : ∀ᵐ q ∂μ, ∀ n, q ∉ patch n → f n q = 0 := ae_all_iff.2 hzero
  have hAE : ∀ᵐ q ∂μ,
      ‖(∑ n ∈ I, f n) q‖ ^ 2 ≤ (M : ℝ) * ∑ n ∈ I, ‖f n q‖ ^ 2 := by
    filter_upwards [Lp.coeFn_fun_finsetSum I f,hAll] with q hsum hq
    change (∑ n ∈ I, f n) q = ∑ n ∈ I, f n q at hsum
    rw [hsum]
    exact finite_square_bound I {n | q ∈ patch n} M
      (fun J hJ => hOverlap q J fun n hn => hJ hn) (fun n => f n q) hq
  have hIntegrable : Integrable (fun q => ∑ n ∈ I, ‖f n q‖ ^ 2) μ :=
    integrable_finsetSum I fun n _ => hInt (f n)
  rw [square_norm_integral]
  calc
    (∫ q, ‖(∑ n ∈ I, f n) q‖ ^ 2 ∂μ) ≤
        ∫ q, (M : ℝ) * ∑ n ∈ I, ‖f n q‖ ^ 2 ∂μ :=
      integral_mono_ae (hInt _) (hIntegrable.const_mul _) hAE
    _ = (M : ℝ) * ∑ n ∈ I, ‖f n‖ ^ 2 := by
      rw [integral_const_mul,integral_finsetSum I (fun n _ => hInt (f n))]
      simp only [square_norm_integral]

omit [InnerProductSpace ℝ F] in
private theorem lp_sum_read
    (patch : ℕ → Set P) (M : ℕ)
    (hOverlap : ∀ q (I : Finset ℕ), (∀ n ∈ I, q ∈ patch n) → I.card ≤ M)
    (f : ℕ → Lp F 2 μ) (v : Lp F 2 μ)
    (hzero : ∀ n, ∀ᵐ q ∂μ, q ∉ patch n → f n q = 0) (hsum : HasSum f v) :
    (fun q => v q) =ᵐ[μ] fun q => ∑' n, f n q := by
  classical
  have hL2 : Tendsto (fun N => ∑ n ∈ Finset.range N, f n) atTop (𝓝 v) :=
    hsum.tendsto_sum_nat
  obtain ⟨φ,hφ,hLimit⟩ := (tendstoInMeasure_of_tendsto_Lp hL2).exists_seq_tendsto_ae
  have hAll : ∀ᵐ q ∂μ, ∀ n, q ∉ patch n → f n q = 0 := ae_all_iff.2 hzero
  have hRead : ∀ᵐ q ∂μ, ∀ N, (∑ n ∈ Finset.range N, f n) q = ∑ n ∈ Finset.range N, f n q :=
    ae_all_iff.2 fun N => Lp.coeFn_fun_finsetSum (Finset.range N) f
  filter_upwards [hLimit,hAll,hRead] with q hLim hz hq
  let hActive := active_finite patch M hOverlap q
  have hZero (n : ℕ) (hn : n ∉ hActive.toFinset) : f n q = 0 :=
    hz n (fun hp => hn (hActive.mem_toFinset.mpr hp))
  have hs : HasSum (fun n => f n q) (∑' n, f n q) :=
    (hasSum_sum_of_ne_finset_zero hZero).summable.hasSum
  have hPt := hs.tendsto_sum_nat.comp hφ.tendsto_atTop
  have hAE : Tendsto (fun N => ∑ n ∈ Finset.range (φ N), f n q) atTop (𝓝 (v q)) := by
    refine hLim.congr fun N => ?_
    exact hq (φ N)
  exact tendsto_nhds_unique hAE hPt

end ActualMeasure

run_cmd phase "ACTUAL_L2_FINITE_AND_POINTWISE_COUNTABLE_READ"

private theorem square_bound_hasSum {F : Type*} [NormedAddCommGroup F] [CompleteSpace F]
    (f : ℕ → F) (M : ℕ)
    (hBound : ∀ I : Finset ℕ, ‖∑ n ∈ I, f n‖ ^ 2 ≤ (M : ℝ) * ∑ n ∈ I, ‖f n‖ ^ 2)
    (hSq : Summable (fun n => ‖f n‖ ^ 2)) :
    ∃ v, HasSum f v ∧ ‖v‖ ^ 2 ≤ (M : ℝ) * ∑' n, ‖f n‖ ^ 2 := by
  have hCauchy := cauchySeq_finset_iff_sum_vanishing.mp hSq.hasSum.cauchySeq
  have hSummable : Summable f := by
    rw [summable_iff_cauchySeq_finset,cauchySeq_finset_iff_sum_vanishing]
    intro E hE
    obtain ⟨ε,hε,hεE⟩ := Metric.mem_nhds_iff.mp hE
    let δ := ε ^ 2 / ((M : ℝ) + 1)
    have hDen : 0 < (M : ℝ) + 1 := by positivity
    have hδ : 0 < δ := div_pos (pow_pos hε _) hDen
    obtain ⟨s,hs⟩ := hCauchy (Metric.ball 0 δ) (Metric.ball_mem_nhds _ hδ)
    refine ⟨s, fun t ht => hεE ?_⟩
    have hNonneg : 0 ≤ ∑ n ∈ t, ‖f n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hTail : ∑ n ∈ t, ‖f n‖ ^ 2 < δ := by
      simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hNonneg] using hs t ht
    have hLT : ‖∑ n ∈ t, f n‖ ^ 2 < ε ^ 2 := by
      calc
        ‖∑ n ∈ t, f n‖ ^ 2 ≤ (M : ℝ) * ∑ n ∈ t, ‖f n‖ ^ 2 := hBound t
        _ ≤ ((M : ℝ) + 1) * ∑ n ∈ t, ‖f n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hNonneg
        _ < ((M : ℝ) + 1) * δ := mul_lt_mul_of_pos_left hTail hDen
        _ = ε ^ 2 := by dsimp only [δ]; field_simp
    change dist (∑ n ∈ t, f n) 0 < ε
    rw [dist_zero_right]
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hLT
  let v := ∑' n, f n
  have hv : HasSum f v := hSummable.hasSum
  refine ⟨v,hv,?_⟩
  have hLeft : Tendsto (fun I : Finset ℕ => ‖∑ n ∈ I, f n‖ ^ 2) atTop (𝓝 (‖v‖ ^ 2)) := by
    have hv' : Tendsto (fun I : Finset ℕ => ∑ n ∈ I, f n) atTop (𝓝 v) := hv
    exact hv'.norm.pow 2
  have hRight : Tendsto (fun I : Finset ℕ => (M : ℝ) * ∑ n ∈ I, ‖f n‖ ^ 2) atTop
      (𝓝 ((M : ℝ) * ∑' n, ‖f n‖ ^ 2)) := by
    have hs' : Tendsto (fun I : Finset ℕ => ∑ n ∈ I, ‖f n‖ ^ 2) atTop (𝓝 (∑' n, ‖f n‖ ^ 2)) :=
      hSq.hasSum
    exact tendsto_const_nhds.mul hs'
  exact le_of_tendsto_of_tendsto' hLeft hRight hBound

run_cmd phase "EXACT_UNCONDITIONAL_SUM_FROM_SQUARE_TAILS"

private theorem sum_in_same_product {P J : Type*} [MeasurableSpace P] [Fintype J]
    {F : J → Type*} [∀ j, NormedAddCommGroup (F j)] [∀ j, InnerProductSpace ℝ (F j)]
    {μ : Measure P}
    (X : Submodule ℝ (PiLp 2 fun j => Lp (F j) 2 μ)) [CompleteSpace X]
    (patch : ℕ → Set P) (M : ℕ)
    (hOverlap : ∀ q (I : Finset ℕ), (∀ n ∈ I, q ∈ patch n) → I.card ≤ M)
    (f : ℕ → X) (hzero : ∀ n j, ∀ᵐ q ∂μ, q ∉ patch n → (f n).val.ofLp j q = 0)
    (hSq : Summable (fun n => ‖f n‖ ^ 2)) :
    (∀ I : Finset ℕ, ‖∑ n ∈ I, f n‖ ^ 2 ≤ (M : ℝ) * ∑ n ∈ I, ‖f n‖ ^ 2) ∧
    ∃ v : X, HasSum f v ∧ ‖v‖ ^ 2 ≤ (M : ℝ) * ∑' n, ‖f n‖ ^ 2 ∧
      ∀ j, (fun q => v.val.ofLp j q) =ᵐ[μ] fun q => ∑' n, (f n).val.ofLp j q := by
  let eval (j : J) : X →L[ℝ] Lp (F j) 2 μ := (PiLp.proj _ _ j).comp X.subtypeL
  have heval (j : J) (z : X) : eval j z = z.val.ofLp j := rfl
  have hSqNorm (z : X) : ‖z‖ ^ 2 = ∑ j : J, ‖eval j z‖ ^ 2 :=
    PiLp.norm_sq_eq_of_L2 _ z.val
  have hFinite (I : Finset ℕ) : ‖∑ n ∈ I, f n‖ ^ 2 ≤ (M : ℝ) * ∑ n ∈ I, ‖f n‖ ^ 2 := by
    simp_rw [hSqNorm, map_sum]
    calc
      (∑ j : J, ‖∑ n ∈ I, eval j (f n)‖ ^ 2) ≤ ∑ j : J, (M : ℝ) * ∑ n ∈ I, ‖eval j (f n)‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => lp_finite_square_bound patch M hOverlap
          (fun n => eval j (f n)) (fun n => by simpa only [heval] using hzero n j) I
      _ = (M : ℝ) * ∑ n ∈ I, ∑ j : J, ‖eval j (f n)‖ ^ 2 := by
        rw [← Finset.mul_sum,Finset.sum_comm]
  obtain ⟨v,hs,hBound⟩ := square_bound_hasSum f M hFinite hSq
  refine ⟨hFinite,v,hs,hBound,fun j => ?_⟩
  have hSumSlot : HasSum (fun n => eval j (f n)) (eval j v) := hs.mapL (eval j)
  simpa only [heval] using lp_sum_read patch M hOverlap (fun n => eval j (f n)) (eval j v)
    (fun n => by simpa only [heval] using hzero n j) hSumSlot

run_cmd phase "FINITE_NATIVE_PI_L2_AND_EXACT_MEASURE_READ_ALL_SLOTS"
set_option linter.unusedVariables false in
set_option linter.unusedTactic false in
theorem the_actual_bounded_overlap_native_jet_patches_sum_to_the_same_global_completed_tensor :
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
  S.GeometryConditions →
    ∀ (p k : ℕ),
    let Jet := ASDDomains.JetSpace μ p k;
    let Native := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
    ∀ (X : Submodule ℝ Jet), (X : Set Jet) = Native →
    ∀ (patch : ℕ → Set P), (∀ n, MeasurableSet (patch n)) →
    ∀ (M : ℕ),
      (∀ (q : P) (I : Finset ℕ), (∀ n ∈ I, q ∈ patch n) → I.card ≤ M) →
    ∀ pieces : ℕ → X,
      (∀ n (j : Fin (k + 1)), ∀ᵐ q ∂μ,
        q ∉ patch n → (pieces n).val.ofLp j q = 0) →
      Summable (fun n => ‖pieces n‖ ^ 2) →
      (∀ I : Finset ℕ,
        ‖∑ n ∈ I, pieces n‖ ^ 2 ≤ (M : ℝ) * ∑ n ∈ I, ‖pieces n‖ ^ 2) ∧
      ∃ value : X,
        HasSum pieces value ∧
        ‖value‖ ^ 2 ≤ (M : ℝ) * (∑' n, ‖pieces n‖ ^ 2) ∧
        ∀ j : Fin (k + 1),
          (fun q : P => value.val.ofLp j q) =ᵐ[μ] fun q => ∑' n, (pieces n).val.ofLp j q := by
  intro K disk ν omega S G P E J g Aref Dref b ad μ _ p k Jet Native X hX
    patch _ M hOverlap pieces hzero hSq
  let : MeasurableSpace P := borel P
  have hClosed : IsClosed (X : Set Jet) := by
    rw [hX]
    exact isClosed_closure
  let : CompleteSpace X := IsClosed.completeSpace_coe (hs := hClosed)
  run_tac liftM (phase "SAME_NATIVE_CLOSED_SUBMODULE_COMPLETE")
  let F (j : Fin (k + 1)) := CovariantSobolev.JetValue (n := 4)
    (r := ASDDomains.coefficientDimension) p j.val
  have hSupport (n : ℕ) (j : Fin (k + 1)) : ∀ᵐ q ∂μ,
      q ∉ patch n → (pieces n).val.ofLp j q = 0 := hzero n j
  exact sum_in_same_product (F := F) X patch M hOverlap pieces hSupport hSq

run_cmd phase "SOURCE_EOF"
#print axioms the_actual_bounded_overlap_native_jet_patches_sum_to_the_same_global_completed_tensor

end KnotHolonomy.ProofExecution20261113.OriginalASDLocallyFiniteNativeJetPatchesSumInTheSameClosedDomain
