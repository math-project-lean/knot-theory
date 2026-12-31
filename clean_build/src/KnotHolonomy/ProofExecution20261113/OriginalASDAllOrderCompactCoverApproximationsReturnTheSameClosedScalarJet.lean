import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedNativeTensorsHaveTheirActualFiniteFullCoverWeakCoordinateJets
import KnotHolonomy.ProofExecution20261113.OriginalASDFullCoverCovariantJetsAreTheirSameFiniteCoordinateOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisDescentsEnterEveryMeasuredNativeCore
import KnotHolonomy.ProofExecution20261113.OriginalASDAllOrderWeakCoverReadIdentifiesItsExactPhysicalZeroSlot

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDAllOrderCompactCoverApproximationsReturnTheSameClosedScalarJet

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1437:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_41570aee0cd1_B1437_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open OriginalASDCompletedNativeTensorsHaveTheirActualFiniteFullCoverWeakCoordinateJets
open OriginalASDFullCoverCovariantJetsAreTheirSameFiniteCoordinateOperators
open OriginalASDScalarFullAxisDescentsEnterEveryMeasuredNativeCore
open OriginalASDAllOrderWeakCoverReadIdentifiesItsExactPhysicalZeroSlot
open OriginalASDScalarFullAxisCutoffsDescendAcrossTheActualAtlas

private abbrev V4 := Model 4
private abbrev Ad := ASDAdjoint.AdjointModel
private abbrev Cf0 := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => V4) Ad

private abbrev step {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : V4 → F) (x : V4) := fderiv ℝ f x (EuclideanSpace.single i 1)

private abbrev ordered {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (word : List (Fin 4)) (f : V4 → F) := word.foldr step f

private theorem ordered_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (word : List (Fin 4)) {f : V4 → F} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (ordered word f) := by
  induction word with
  | nil => exact h
  | cons i word ih =>
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

private theorem ordered_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : V4 → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (word : List (Fin 4)) :
    ordered word (f - g) = ordered word f - ordered word g := by
  induction word with
  | nil => rfl
  | cons i word ih =>
    change step i (ordered word (f - g)) = step i (ordered word f) - step i (ordered word g)
    rw [ih]
    funext x
    exact congrArg (fun L : V4 →L[ℝ] F => L (EuclideanSpace.single i 1))
      (fderiv_sub ((ordered_smooth word hf).differentiable (by simp) x)
        ((ordered_smooth word hg).differentiable (by simp) x))

private theorem ordered_zero_on_open {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {O : Set V4} (hO : IsOpen O) {f : V4 → F} (hf : EqOn f 0 O)
    (word : List (Fin 4)) : EqOn (ordered word f) 0 O := by
  induction word with
  | nil => exact hf
  | cons i word ih =>
    intro x hx
    have hN : ∀ᶠ z in 𝓝 x, z ∈ O := hO.mem_nhds hx
    have h : ordered word f =ᶠ[𝓝 x] (0 : V4 → F) := hN.mono fun z hz => ih hz
    change fderiv ℝ (ordered word f) x (EuclideanSpace.single i 1) = 0
    rw [h.fderiv_eq, fderiv_zero]
    rfl

private theorem jet_sum_mono {k l : ℕ} (h : l ≤ k)
    (p : (j : ℕ) → (Fin j → Fin 4) → ℝ) (hp : ∀ j i, 0 ≤ p j i) :
    (∑ j : Fin (l+1), ∑ i : Fin j.val → Fin 4, p j.val i) ≤
      ∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4, p j.val i := by
  let f := fun j : ℕ => ∑ i : Fin j → Fin 4, p j i
  change (∑ j : Fin (l+1), f j.val) ≤ ∑ j : Fin (k+1), f j.val
  rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ h)) (fun j _ _ => Finset.sum_nonneg fun i _ => hp j i)

private theorem piLp_two_norm_le_sum {ι : Type*} [Fintype ι]
    {β : ι → Type*} [∀ i, NormedAddCommGroup (β i)] (v : PiLp 2 β) :
    ‖v‖ ≤ ∑ i, ‖v i‖ := by
  classical
  have hv : v = ∑ i, PiLp.single 2 i (v i) := by
    apply WithLp.ofLp_injective 2
    funext i
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  calc
    ‖v‖ = ‖∑ i, PiLp.single 2 i (v i)‖ := congrArg norm hv
    _ ≤ ∑ i, ‖PiLp.single 2 i (v i)‖ := norm_sum_le _ _
    _ = _ := Finset.sum_congr rfl fun i _ => PiLp.norm_single 2 β i _

private def lpDominated {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ ν : Measure X} (h : ν ≤ μ) :
    Lp F 2 μ →L[ℝ] Lp F 2 ν := by
  let restrictValue (f : Lp F 2 μ) := ((Lp.memLp f).mono_measure h).toLp f
  have hTo (f : Lp F 2 μ) : (restrictValue f : X → F) =ᵐ[ν] f :=
    ((Lp.memLp f).mono_measure h).coeFn_toLp
  let L : Lp F 2 μ →ₗ[ℝ] Lp F 2 ν :=
    { toFun := restrictValue
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [hTo (f+g), hTo f, hTo g, Lp.coeFn_add (restrictValue f) (restrictValue g),
          (Lp.coeFn_add f g).filter_mono (ae_mono h)] with x hfg hf hg hν hμ
        exact hfg.trans (hμ.trans ((congrArg₂ (·+·) hf hg).symm.trans hν.symm))
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [hTo (c • f), hTo f, Lp.coeFn_smul c (restrictValue f),
          (Lp.coeFn_smul c f).filter_mono (ae_mono h)] with x hcf hf hν hμ
        exact hcf.trans (hμ.trans ((congrArg (c • ·) hf).symm.trans hν.symm)) }
  refine L.mkContinuous 1 (fun f => ?_)
  change ‖restrictValue f‖ ≤ (1:ℝ) * ‖f‖
  rw [one_mul, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).ne (eLpNorm_mono_measure f h)

private theorem lpDominated_read {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ ν : Measure X} (h : ν ≤ μ) (f : Lp F 2 μ) :
    (lpDominated h f : X → F) =ᵐ[ν] f :=
  ((Lp.memLp f).mono_measure h).coeFn_toLp

private theorem lpDominated_zero_iff {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ ν : Measure X} (h : ν ≤ μ) (f : Lp F 2 μ) :
    lpDominated h f = 0 ↔ (f : X → F) =ᵐ[ν] 0 := by
  constructor
  · intro hf
    have hz : (lpDominated h f : X → F) =ᵐ[ν] 0 := by
      rw [hf]
      exact Lp.coeFn_zero F 2 ν
    exact (lpDominated_read h f).symm.trans hz
  · intro hf
    exact Lp.ext ((lpDominated_read h f).trans (hf.trans (Lp.coeFn_zero F 2 ν).symm))

private theorem supported_lp_of_norm_limit {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X}
    {A : Set X} (hA : MeasurableSet A) (f : ℕ → Lp F 2 μ) (g : Lp F 2 μ)
    (hLim : Tendsto f atTop (𝓝 g))
    (hf : ∀ n, ∀ᵐ q ∂μ, q ∈ A → f n q = 0) :
    ∀ᵐ q ∂μ, q ∈ A → g q = 0 := by
  let h : μ.restrict A ≤ μ := Measure.restrict_le_self
  let R : Lp F 2 μ →L[ℝ] Lp F 2 (μ.restrict A) := lpDominated h
  have hF (n : ℕ) : R (f n) = 0 := (lpDominated_zero_iff h (f n)).2 ((ae_restrict_iff' hA).2 (hf n))
  have hG : R g = 0 := tendsto_nhds_unique ((R.continuous.tendsto g).comp hLim)
    (by simpa only [Function.comp_def, hF] using (tendsto_const_nhds : Tendsto
      (fun _ : ℕ => 0) atTop (𝓝 (0 : Lp F 2 (μ.restrict A)))))
  exact (ae_restrict_iff' hA).1 ((lpDominated_zero_iff h g).1 hG)

private def decodeLp {X F G : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure X) (C : F ≃L[ℝ] G) : Lp G 2 μ →L[ℝ] Lp F 2 μ :=
  C.symm.toContinuousLinearMap.compLpL 2 μ

private theorem decodeLp_read {X F G : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure X) (C : F ≃L[ℝ] G) (u : Lp G 2 μ) :
    (decodeLp μ C u : X → F) =ᵐ[μ] fun q => C.symm (u q) :=
  ContinuousLinearMap.coeFn_compLpL C.symm.toContinuousLinearMap u

run_cmd recordBoundary "GENERIC_LP_DECODER_CHECKED"

private abbrev ScalarCoordinate := EuclideanSpace ℝ (TensorHSReadout.Index 4 (Module.finrank ℝ Ad) 0)

set_option maxHeartbeats 250000 in
private def scalarDecode (μ : Measure V4) (C : Cf0 ≃L[ℝ] ScalarCoordinate) :
    Lp ScalarCoordinate 2 μ →L[ℝ] Lp Cf0 2 μ :=
  @decodeLp V4 Cf0 ScalarCoordinate inferInstance inferInstance inferInstance inferInstance inferInstance μ C

run_cmd recordBoundary "FIXED_SCALAR_LP_DECODER_CHECKED"

private theorem lp_inverse_coordinate_repr {X F G : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μ : Measure X} (C : F ≃L[ℝ] G) (u : Lp G 2 μ) (f : X → F)
    (h : (u : X → G) =ᵐ[μ] C ∘ f) :
    (decodeLp μ C u : X → F) =ᵐ[μ] f := by
  have hCoe := decodeLp_read μ C u
  filter_upwards [hCoe, h] with q hq hu
  exact hq.trans (by rw [hu]; exact C.symm_apply_apply (f q))

set_option maxHeartbeats 250000 in
private theorem scalarDecode_read (μ : Measure V4) (C : Cf0 ≃L[ℝ] ScalarCoordinate)
    (u : Lp ScalarCoordinate 2 μ) :
    (scalarDecode μ C u : V4 → Cf0) =ᵐ[μ] fun q => C.symm (u q) :=
  @decodeLp_read V4 Cf0 ScalarCoordinate inferInstance inferInstance inferInstance inferInstance
    inferInstance μ C u

set_option maxHeartbeats 250000 in
private theorem scalarDecode_repr (μ : Measure V4) (C : Cf0 ≃L[ℝ] ScalarCoordinate)
    (u : Lp ScalarCoordinate 2 μ) (f : V4 → Cf0)
    (h : (u : V4 → ScalarCoordinate) =ᵐ[μ] C ∘ f) :
    (scalarDecode μ C u : V4 → Cf0) =ᵐ[μ] f :=
  @lp_inverse_coordinate_repr V4 Cf0 ScalarCoordinate inferInstance inferInstance inferInstance
    inferInstance inferInstance μ C u f h

run_cmd recordBoundary "FIXED_SCALAR_LP_INVERSE_REPRESENTATIVES_CHECKED"

private theorem eLpNorm_eq_of_lp_read {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] {μ : Measure X} {f : X → F} {x : Lp F 2 μ}
    (h : (x : X → F) =ᵐ[μ] f) :
    eLpNorm f 2 μ = ENNReal.ofReal ‖x‖ := by
  rw [← eLpNorm_congr_ae h, ← Lp.enorm_def, ← ofReal_norm]

private theorem sum_norm_limits {α ι : Type*} [Fintype ι] {F : Type*}
    [NormedAddCommGroup F] {b : Filter α} {f : ι → α → F} {v : ι → F}
    (h : ∀ i, Tendsto (f i) b (𝓝 (v i))) :
    Tendsto (fun a => ∑ i, ‖f i a‖) b (𝓝 (∑ i, ‖v i‖)) :=
  tendsto_finsetSum _ (fun i _ => (h i).norm)

private theorem ofReal_ordered_norm_sum {k : ℕ} {F : Type*}
    [NormedAddCommGroup F] (y : List (Fin 4) → F) :
    ENNReal.ofReal (∑ l : Fin (k+1), ∑ i : Fin l.val → Fin 4, ‖y (List.ofFn i)‖) =
      ∑ l : Fin (k+1), ∑ i : Fin l.val → Fin 4, ENNReal.ofReal ‖y (List.ofFn i)‖ := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun l _ => Finset.sum_nonneg fun i _ => norm_nonneg _)]
  apply Finset.sum_congr rfl
  intro l _
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg _)]

private theorem real_bound_of_measured_bound
    {a m : ℝ≥0∞} {c s : ℝ} (hm : m ≠ ⊤) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (h : a ≤ m * ENNReal.ofReal c * ENNReal.ofReal s) :
    a.toReal ≤ m.toReal * c * s := by
  have hFin : m * ENNReal.ofReal c * ENNReal.ofReal s ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hm ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hReal := ENNReal.toReal_mono hFin h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc,
    ENNReal.toReal_ofReal hs] at hReal

private theorem product_norm_le_card_mul {ι : Type*} [Fintype ι]
    {β : ι → Type*} [∀ i, NormedAddCommGroup (β i)]
    (v : PiLp 2 β) (c : ℝ) (h : ∀ i, ‖v i‖ ≤ c) :
    ‖v‖ ≤ (Fintype.card ι : ℝ) * c := by
  calc
    ‖v‖ ≤ ∑ i, ‖v i‖ := piLp_two_norm_le_sum v
    _ ≤ ∑ _ : ι, c := Finset.sum_le_sum fun i _ => h i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem tendsto_ordered_norm_sum {α F : Type*} [NormedAddCommGroup F]
    {k : ℕ} {b : Filter α} {f : List (Fin 4) → α → F} {v : List (Fin 4) → F}
    (h : ∀ w : List (Fin 4), w.length ≤ k → Tendsto (f w) b (𝓝 (v w))) :
    Tendsto (fun a => ∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4, ‖f (List.ofFn i) a‖) b
      (𝓝 (∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4, ‖v (List.ofFn i)‖)) := by
  apply tendsto_finsetSum
  intro j _
  exact sum_norm_limits (ι := Fin j.val → Fin 4)
    (fun i => h (List.ofFn i) (by rw [List.length_ofFn]; exact Nat.le_of_lt_succ j.isLt))

private theorem same_cauchy_limit_from_ordered_reads {H F : Type*}
    [NormedAddCommGroup H] [NormedAddCommGroup F] [CompleteSpace H]
    (k : ℕ) (D : ℝ) (x : ℕ → H) (y : List (Fin 4) → ℕ → F) (v : List (Fin 4) → F)
    (hy : ∀ w, w.length ≤ k → Tendsto (y w) atTop (𝓝 (v w)))
    (hB : ∀ n, ‖x n‖ ≤ D * ∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4, ‖y (List.ofFn i) n‖)
    (hD : ∀ n m, ‖x n - x m‖ ≤
      D * ∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4, ‖y (List.ofFn i) n - y (List.ofFn i) m‖) :
    ∃ z, Tendsto x atTop (𝓝 z) ∧
      ‖z‖ ≤ D * ∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4, ‖v (List.ofFn i)‖ := by
  have hPair (word : List (Fin 4)) (hw : word.length ≤ k) :
      Tendsto (fun p : ℕ × ℕ => y word p.1 - y word p.2) atTop (𝓝 0) := by
    have h := hy word hw
    have h1 : Tendsto (fun p : ℕ × ℕ => y word p.1) (atTop ×ˢ atTop) (𝓝 (v word)) :=
      h.comp Filter.tendsto_fst
    have h2 : Tendsto (fun p : ℕ × ℕ => y word p.2) (atTop ×ˢ atTop) (𝓝 (v word)) :=
      h.comp Filter.tendsto_snd
    simpa only [sub_self, prod_atTop_atTop_eq] using h1.sub h2
  have hsumPair : Tendsto (fun p : ℕ × ℕ =>
      D * ∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4, ‖y (List.ofFn i) p.1 - y (List.ofFn i) p.2‖)
      atTop (𝓝 0) := by
    have hn := tendsto_ordered_norm_sum (v := fun _ => (0 : F)) hPair
    simpa only [norm_zero, Finset.sum_const_zero, mul_zero] using tendsto_const_nhds.mul hn
  have hcauchy : CauchySeq x := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) hsumPair
    rw [dist_eq_norm]
    exact hD p.1 p.2
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨z, hz, ?_⟩
  exact le_of_tendsto_of_tendsto' hz.norm (tendsto_const_nhds.mul (tendsto_ordered_norm_sum hy)) hB


run_cmd recordBoundary "ORDERED_SMOOTH_GERMS_AND_BOUNDED_MEASURE_RESTRICTION"

private def nativeCoreLinearName (leaf : String) : Lean.Name :=
  (Lean.Name.mkNum `_private.KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace 0).append
    (Lean.Name.str `KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace leaf)

local macro "nativeWeightedJetAdd" : term =>
  pure (Lean.mkIdent (nativeCoreLinearName "weightedJet_add"))
local macro "nativeWeightedJetSmul" : term =>
  pure (Lean.mkIdent (nativeCoreLinearName "weightedJet_smul"))
local macro "nativeSmoothSmul" : term =>
  pure (Lean.mkIdent (nativeCoreLinearName "smooth_smul"))

set_option linter.unusedVariables false in
theorem the_same_compact_equivariant_all_order_approximations_return_the_actual_closed_native_scalar_jet :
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
  0 < ν →
  ∀ hGeom : S.GeometryConditions,
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let phi := ASDGeometry.uniformizingMap G ν C.chart;
    let V := Model 4;
    let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    let pc := fun z : Off => ASDAdjoint.coverPoint ν C.chart z;
    let r := Module.finrank ℝ ad;
    let I := TensorHSReadout.Index 4 r 0;
    let F := EuclideanSpace ℝ I;
    let bF := stdOrthonormalBasis ℝ ad;
    let Cf := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => V) ad;
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let δ := fun (i : Fin 4) (f : V → F) (x : V) => fderiv ℝ f x (dir i);
    let iter := fun (word : List (Fin 4)) (f : V → F) => word.foldr δ f;
    let Tensor := ASDAdjoint.CovariantTensor E 0;
    let nativeCoeff := fun (T : Tensor) (q : P) =>
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0)
        ad g q ASDDomains.coefficientBasis (T q);
    ∀ (q₀ : P) (k : ℕ),
      let ec := originalComplementAdaptedChart G C.chart q₀;
      let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 k;
      let Jet := ASDDomains.JetSpace μ 0 k;
      let Native := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
      let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 k;
      ∀ W : Set V, IsOpen W → IsCompact (closure W) → closure W ⊆ U →
        (∀ z : Off, z.val ∈ closure W → pc z ∈ ec.target) →
      ∀ Q : Set V, IsCompact Q → Q ⊆ W →
        let Phys := {q : P | q.val ∈ phi '' Q};
        Phys ⊆ ec.target →
        (∀ z : Off, pc z ∈ Phys ↔ z.val ∈ Q) →
        let mQ := (volume : Measure V).restrict Q;
        let mOff := Measure.comap (Subtype.val : Off → V) mQ;
        ∃ coord : Cf ≃L[ℝ] F,
          (∀ (v : Cf) (i : I), (coord v).ofLp i =
            bF.repr (v (fun j => dir (i.1 j))) i.2) ∧
          ∃ D > (0 : ℝ), ∀ (X : Submodule ℝ Jet), (X : Set Jet) = Native →
          ∃ read : List (Fin 4) → X →L[ℝ] Lp F 2 mQ,
            (∀ (a : Core) (x : X), x.val = coreJet a →
              ∀ θ : V → Cf, ContDiffOn ℝ ∞ θ U →
                (∀ (z : Off) (v : Fin 0 → V), θ z.val v = C.fiberIsometry z
                  (a.val.val (pc z) (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) →
                ∀ word, word.length ≤ k →
                  (fun z : V => read word x z) =ᵐ[mQ] iter word (coord ∘ θ)) ∧
            ∀ (θ : ℕ → V → Cf)
              (jets : List (Fin 4) → Lp F 2 mQ) (approx : List (Fin 4) → ℕ → Lp F 2 mQ),
              (∀ n, ContDiff ℝ ∞ (θ n) ∧ tsupport (θ n) ⊆ Q ∧
                ∀ (j : ℤ) (z : V) (v : Fin 0 → V),
                  θ n (ASDAdjoint.deckCoordinates ν j z)
                    (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (v i)) =
                  C.isotropy j (θ n z v)) →
              (∀ word, word.length ≤ k →
                (∀ n, (fun z : V => approx word n z) =ᵐ[mQ] iter word (coord ∘ θ n)) ∧
                Tendsto (approx word) atTop (𝓝 (jets word))) →
              ∃ (x : X) (a : ℕ → Core),
                (∀ n, (a n).val.val = actualOriginalCoverTensorDescend S hGeom s 0 (θ n)) ∧
                Tendsto (fun n => coreJet (a n)) atTop (𝓝 x.val) ∧
                ‖x‖ ≤ D * ∑ j : Fin (k + 1), ∑ i : Fin j.val → Fin 4, ‖jets (List.ofFn i)‖ ∧
                (∀ word, word.length ≤ k → read word x = jets word) ∧
                (∀ j : Fin (k + 1), ∀ᵐ q ∂μ, q ∉ Phys → x.val.ofLp j q = 0) ∧
                ∀ T : Tensor, MemLp (nativeCoeff T) 2 μ →
                  ((fun z : Off => (coord.symm (jets [] z.val)) 0) =ᵐ[mOff]
                    fun z => C.fiberIsometry z (T (pc z) 0)) →
                  (fun q : P => x.val.ofLp 0 q) =ᵐ[μ.restrict Phys] nativeCoeff T := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref b ad μ hν hGeom Adj Tan AdjMap TanMap hAdj hTan s
    C U phi V Off pc r I F bF Cf dir δ iter Tensor nativeCoeff q₀ k
    ec Core Jet Native coreJet W hW hWc hWU hWec Q hQ hQW Phys hPhysEc hPhysOff mQ mOff
  have hQU : Q ⊆ U := hQW.trans (subset_closure.trans hWU)
  obtain ⟨B, gc, coordinates, hConnection, hMetric, hCoord, hOperators⟩ :=
    the_original_full_cover_covariant_jets_are_the_literal_finite_ordered_coordinate_combinations
      S hGeom s
  let coord : Cf ≃L[ℝ] F := coordinates 0
  refine ⟨coord, hCoord 0, ?_⟩
  let Desc : (V → Cf) → Tensor := actualOriginalCoverTensorDescend S hGeom s 0
  let Jt := fun (T : Tensor) j =>
    CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T j
  let Deck (θ : V → Cf) : Prop :=
    ∀ (j : ℤ) (z : V) (v : Fin 0 → V),
      θ (ASDAdjoint.deckCoordinates ν j z)
        (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (v i)) =
      C.isotropy j (θ z v)
  let H (θ : V → Cf) (j : ℕ) (z : V) :=
    ∑ l : Fin (j+1), ∑ i : Fin l.val → Fin 4, ‖iter (List.ofFn i) (coord ∘ θ) z‖
  let NativeRead (θ : V → Cf) : Prop :=
    ∀ (z : Off) (v : Fin 0 → V), θ z.val v = C.fiberIsometry z
      (Desc θ (pc z) (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))
  have hEst (j : ℕ) (Q' : Set V) (hQ' : IsCompact Q') (hQ'U : Q' ⊆ U) :
      ∃ c > (0 : ℝ), ∀ (θ : V → Cf), ContDiff ℝ ∞ θ →
        CovariantSobolev.SmoothTensor ad (Desc θ) → NativeRead θ →
        ∀ z : Off, z.val ∈ Q' → ‖Jt (Desc θ) j (pc z)‖ ≤ c * H θ j z.val := by
    obtain ⟨coef, hSmooth, hExp, hc⟩ := hOperators 0 j
    obtain ⟨c, hc, hLinear, hFinal⟩ := hc Q' hQ' hQ'U
    exact ⟨c, hc, fun θ hθ hTs hθread => hFinal (Desc θ) hTs θ hθ.contDiffOn hθread⟩
  choose c hc hBound using fun j : Fin (k+1) => hEst j.val Q hQ hQU
  let A : ℝ := 1 + ∑ j, c j
  have hAc (j : Fin (k+1)) : c j ≤ A := by
    exact (Finset.single_le_sum (fun i _ => (hc i).le) (Finset.mem_univ j)).trans (by dsimp [A]; linarith)
  have hA : 0 < A := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ => (hc j).le)
  obtain ⟨mass, hm, hmTop, hMake⟩ :=
    the_actual_compact_full_axis_scalar_descents_enter_the_same_native_core_at_every_order
      S hGeom hAdj hTan s Q hQ hQU
  let SlotMass := fun (a : List (Fin 4) → Lp F 2 mQ) =>
    ∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4, ‖a (List.ofFn i)‖
  let D : ℝ := ((k+1 : ℕ) : ℝ) * (mass.toReal * A)
  have hD : 0 < D := mul_pos (by positivity)
    (mul_pos (ENNReal.toReal_pos hm.ne' hmTop) hA)
  run_tac liftM (recordBoundary "EXACT_COORDINATES_AND_ONE_FINITE_COEFFICIENT_BOUND")
  have hDesc (θ : V → Cf) (hs : ContDiff ℝ ∞ θ) (hS : tsupport θ ⊆ Q) (hd : Deck θ) :
      ∃ a : Core, a.val.val = Desc θ ∧ NativeRead θ ∧
        (∀ j : Fin (k+1), ∀ q : P, q ∉ Phys → Jt (Desc θ) j.val q = 0) ∧
        ∀ j : Fin (k+1), eLpNorm (Jt (Desc θ) j.val) 2 μ ≤
          mass * ENNReal.ofReal A *
            ∑ l : Fin (k+1), ∑ i : Fin l.val → Fin 4,
              eLpNorm (iter (List.ofFn i) (coord ∘ θ)) 2 mQ := by
    have hcompact : HasCompactSupport θ := hQ.of_isClosed_subset (isClosed_tsupport θ) hS
    obtain ⟨hImg, hOutside, hSmooth, hOrb, hAt⟩ :=
      the_same_full_axis_equivariant_scalar_cutoff_descends_and_is_smooth_in_the_actual_atlas
        S hGeom s θ hs hcompact (hS.trans hQU) hd
    have hRead : NativeRead θ := fun z v => (hAt z v).symm
    have hOff (j : Fin (k+1)) (z : Off) (hz : z.val ∉ Q) :
        Jt (Desc θ) j.val (pc z) = 0 := by
      have hZero : EqOn (coord ∘ θ) 0 Qᶜ := by
        intro x hx
        have hx0 : θ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hS h))
        change coord (θ x) = 0
        rw [hx0, map_zero]
      have hHZ : H θ j.val z.val = 0 := by
        dsimp only [H]
        apply Finset.sum_eq_zero
        intro l _
        apply Finset.sum_eq_zero
        intro i _
        rw [show iter (List.ofFn i) (coord ∘ θ) z.val = 0 from
          ordered_zero_on_open hQ.isClosed.isOpen_compl hZero (List.ofFn i) hz, norm_zero]
      obtain ⟨e, he, heBound⟩ := hEst j.val {z.val} isCompact_singleton
        (singleton_subset_iff.mpr z.property.1)
      have hle := heBound θ hs hSmooth hRead z (mem_singleton _)
      rw [hHZ, mul_zero] at hle
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    have hInside (j : Fin (k+1)) (z : Off) (hz : z.val ∈ Q) :
        ‖Jt (Desc θ) j.val (pc z)‖ ≤ A * H θ k z.val := by
      refine (hBound j θ hs hSmooth hRead z hz).trans (mul_le_mul (hAc j) ?_ ?_ hA.le)
      · exact jet_sum_mono (Nat.le_of_lt_succ j.isLt)
          (fun l i => ‖iter (List.ofFn i) (coord ∘ θ) z.val‖) (fun _ _ => norm_nonneg _)
      · exact Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ => norm_nonneg _
    obtain ⟨a, ha, _, hExterior, hUpper⟩ :=
      hMake k coord.toContinuousLinearMap θ hs hS hd hOff A hA.le hInside
    exact ⟨a, ha, hRead, hExterior, hUpper⟩
  run_tac liftM (recordBoundary "SAME_DESCENTS_AND_EACH_SLOT_EXACTLY_ZERO_OFF_THE_COMPACT_IMAGE")
  refine ⟨D, hD, ?_⟩
  intro X hX
  obtain ⟨dW, hdW, readW, _, hReadW, _, _, _⟩ :=
    the_same_completed_native_tensor_has_all_bounded_ordered_full_cover_weak_jets
      S hν hGeom s q₀ 0 k W hW hWc hWU hWec X hX
  let hRW : mQ ≤ (volume : Measure V).restrict W := Measure.restrict_mono_set volume hQW
  let read (word : List (Fin 4)) : X →L[ℝ] Lp F 2 mQ :=
    (lpDominated hRW).comp (readW word)
  have hCoordAs (θ : V → Cf) :
      (fun y : V => (WithLp.toLp 2 (fun i : I =>
        bF.repr (θ y (fun j => dir (i.1 j))) i.2) : F)) = coord ∘ θ := by
    funext y
    apply WithLp.ofLp_injective 2
    funext i
    exact (hCoord 0 (θ y) i).symm
  have hRead (a : Core) (x : X) (hx : x.val = coreJet a) (θ : V → Cf)
      (hs : ContDiffOn ℝ ∞ θ U)
      (hAt : ∀ (z : Off) (v : Fin 0 → V), θ z.val v = C.fiberIsometry z
        (a.val.val (pc z) (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))))
      (word : List (Fin 4)) (hw : word.length ≤ k) :
      (fun z : V => read word x z) =ᵐ[mQ] iter word (coord ∘ θ) := by
    have he := (hReadW a x hx θ hs hAt word hw).filter_mono (ae_mono hRW)
    change (fun z : V => readW word x z) =ᵐ[mQ] iter word _ at he
    rw [hCoordAs θ] at he
    exact (lpDominated_read hRW (readW word x)).trans he
  let invLp := scalarDecode mQ coord
  run_tac liftM (recordBoundary "ACTUAL_LITERAL_LP_INVERSE_COORDINATE_MAP")
  let R0 : X →L[ℝ] Lp Cf0 2 mQ := invLp.comp (read [])
  run_tac liftM (recordBoundary "ACTUAL_ZERO_SLOT_OPERATOR_IN_INVERSE_COORDINATES")
  have hR0 (a' : Core) (x' : X) (hx' : x'.val = coreJet a') (θ' : V → Cf)
      (hs : ContDiffOn ℝ ∞ θ' U)
      (hAt : ∀ (z : Off) (v : Fin 0 → V), θ' z.val v = C.fiberIsometry z
        (a'.val.val (pc z) (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) :
      (fun z : V => R0 x' z) =ᵐ[mQ] θ' := by
    let y : Lp ScalarCoordinate 2 mQ := read [] x'
    have hAt0 : (y : V4 → ScalarCoordinate) =ᵐ[mQ] coord ∘ θ' :=
      hRead a' x' hx' θ' hs hAt [] (Nat.zero_le k)
    run_tac liftM (recordBoundary "LITERAL_FORWARD_ZERO_COORDINATE_REPRESENTATIVE")
    have hInverse := scalarDecode_repr mQ coord y θ' hAt0
    run_tac liftM (recordBoundary "LITERAL_INVERSE_ZERO_COORDINATE_REPRESENTATIVE")
    exact hInverse
  run_tac liftM (recordBoundary "EXACT_INVERSE_COORDINATES_ON_ZERO_SLOT")
  obtain ⟨Change, hChange, hPhysical⟩ :=
    the_actual_all_order_completed_cover_read_identifies_the_same_physical_zero_jet
      S hGeom hν s k q₀ Q hQ hQU hPhysEc hPhysOff
  run_tac liftM (recordBoundary "ACTUAL_B1434_REGISTERED_PHYSICAL_ZERO_APPLIED")
  obtain ⟨_, hPhysicalIff⟩ := hPhysical X hX R0 hR0
  run_tac liftM (recordBoundary "ACTUAL_TWO_WAY_PHYSICAL_ZERO_IDENTIFICATION")
  refine ⟨read, hRead, ?_⟩
  intro θ jets approx hθ hApprox
  have hCS (n : ℕ) := hDesc (θ n) (hθ n).1 (hθ n).2.1 (hθ n).2.2
  choose a ha hAnRead hAnSupport hAnBound using hCS
  have hDiff (n m : ℕ) :
      ContDiff ℝ ∞ (θ n - θ m) ∧ tsupport (θ n - θ m) ⊆ Q ∧ Deck (θ n - θ m) := by
    refine ⟨(hθ n).1.sub (hθ m).1, ?_, ?_⟩
    · apply closure_minimal _ hQ.isClosed
      intro x hx
      by_contra hxQ
      have hn : θ n x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hxQ ((hθ n).2.1 h))
      have hm' : θ m x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hxQ ((hθ m).2.1 h))
      exact hx (by simp [Pi.sub_apply, hn, hm'])
    · intro j z v
      simp only [Pi.sub_apply, sub_apply, (hθ n).2.2 j z v,
        (hθ m).2.2 j z v, map_sub]
  have hDiffCore (n m : ℕ) := hDesc (θ n - θ m) (hDiff n m).1 (hDiff n m).2.1 (hDiff n m).2.2
  choose aDiff haDiff hDiffRead _ hDiffBound using hDiffCore
  have hTensorSub (n m : ℕ) : (aDiff n m).val.val = (a n).val.val - (a m).val.val := by
    rw [haDiff n m, ha n, ha m]
    funext q
    change Desc (θ n - θ m) q = Desc (θ n) q - Desc (θ m) q
    by_cases hq : ∃ z : Off, pc z = q
    · obtain ⟨z,rfl⟩ := hq
      change actualOriginalCoverTensorDescend S hGeom s 0 (θ n - θ m) (pc z) =
        actualOriginalCoverTensorDescend S hGeom s 0 (θ n) (pc z) -
          actualOriginalCoverTensorDescend S hGeom s 0 (θ m) (pc z)
      rw [actual_original_cover_tensor_descend_at_cover S hGeom s 0 _ (hDiff n m).2.2 z,
        actual_original_cover_tensor_descend_at_cover S hGeom s 0 _ (hθ n).2.2 z,
        actual_original_cover_tensor_descend_at_cover S hGeom s 0 _ (hθ m).2.2 z]
      apply ContinuousMultilinearMap.ext
      intro v
      let e := actualOriginalCoverNativeFrameEquiv S hGeom s z
      let w := fun i : Fin 0 => e.symm (v i)
      let L := (C.fiberIsometry z).symm
      change L ((θ n - θ m) z.val w) = L (θ n z.val w) - L (θ m z.val w)
      simp only [Pi.sub_apply, sub_apply, map_sub]
    · have hd : Desc (θ n - θ m) q = 0 :=
        actual_original_cover_tensor_descend_zero_off_image S hGeom s 0 (θ n - θ m) q hq
      have hn : Desc (θ n) q = 0 :=
        actual_original_cover_tensor_descend_zero_off_image S hGeom s 0 (θ n) q hq
      have hm' : Desc (θ m) q = 0 :=
        actual_original_cover_tensor_descend_zero_off_image S hGeom s 0 (θ m) q hq
      exact hd.trans (by rw [hn, hm', sub_zero])
  let orig j (a : Core) := (a.val.property.2 j).toLp (Jt a.val.val j.val)
  have hCoreRead (a : Core) (j : Fin (k+1)) :
      (orig j a : P → _) =ᵐ[μ] Jt a.val.val j.val := (a.val.property.2 j).coeFn_toLp
  have hJetSub (n m : ℕ) : coreJet (aDiff n m) = coreJet (a n) - coreJet (a m) := by
    apply WithLp.ofLp_injective 2
    funext j
    change orig j (aDiff n m) = orig j (a n) - orig j (a m)
    have hneg := nativeWeightedJetSmul E J g Aref Dref (a m).val.val (a m).val.property.1 (-1) j.val
    have hSmoothNeg : CovariantSobolev.SmoothTensor ad ((-1:ℝ) • (a m).val.val) :=
      nativeSmoothSmul E J (a m).val.val (a m).val.property.1 (-1)
    have hadd := nativeWeightedJetAdd E J g Aref Dref (a n).val.val ((-1:ℝ) • (a m).val.val)
      (a n).val.property.1 hSmoothNeg j.val
    apply Lp.ext
    filter_upwards [hCoreRead (aDiff n m) j, hCoreRead (a n) j, hCoreRead (a m) j,
      Lp.coeFn_sub (orig j (a n)) (orig j (a m))] with q hDq hn hm' hsub
    change orig j (aDiff n m) q = (orig j (a n) - orig j (a m)) q
    let tn : Tensor := (a n).val.val
    let tm : Tensor := (a m).val.val
    have hAdd' : Jt (tn + (-1:ℝ) • tm) j.val = Jt tn j.val + Jt ((-1:ℝ) • tm) j.val := hadd
    have hNeg' : Jt ((-1:ℝ) • tm) j.val = (-1:ℝ) • Jt tm j.val := hneg
    have hMinus : tn - tm = tn + (-1:ℝ) • tm :=
      (sub_eq_add_neg tn tm).trans (congrArg (fun x : Tensor => tn + x) (neg_one_smul ℝ tm).symm)
    have hT : (aDiff n m).val.val = tn + (-1:ℝ) • tm := (hTensorSub n m).trans hMinus
    calc
      _ = Jt (aDiff n m).val.val j.val q := hDq
      _ = Jt (tn + (-1:ℝ) • tm) j.val q := congrArg (fun U : Tensor => Jt U j.val q) hT
      _ = Jt tn j.val q + Jt ((-1:ℝ) • tm) j.val q := congrFun hAdd' q
      _ = Jt tn j.val q - Jt tm j.val q := by rw [congrFun hNeg' q, Pi.smul_apply, neg_one_smul, sub_eq_add_neg]
      _ = _ := (congrArg₂ (· - ·) hn.symm hm'.symm).trans hsub.symm
  run_tac liftM (recordBoundary "SAME_CORE_JET_DIFFERENCES_LINEAR_IN_THE_ORIGINAL_TENSOR")
  have hOrdDiff (n m : ℕ) (word : List (Fin 4)) :
      iter word (coord ∘ (θ n - θ m)) =
        iter word (coord ∘ θ n) - iter word (coord ∘ θ m) := by
    have hd : coord ∘ (θ n - θ m) = coord ∘ θ n - coord ∘ θ m := by
      funext z
      exact coord.map_sub (θ n z) (θ m z)
    run_tac liftM (recordBoundary "ACTUAL_SCALAR_COORDINATES_SUBTRACT")
    have hn : ContDiff ℝ ∞ (coord ∘ θ n) := coord.toContinuousLinearMap.contDiff.comp (hθ n).1
    have hm' : ContDiff ℝ ∞ (coord ∘ θ m) := coord.toContinuousLinearMap.contDiff.comp (hθ m).1
    change ordered word (coord ∘ (θ n - θ m)) = ordered word (coord ∘ θ n) - ordered word (coord ∘ θ m)
    exact (congrArg (ordered word) hd).trans (ordered_sub hn hm' word)
  run_tac liftM (recordBoundary "LITERAL_ORDERED_FINITE_DERIVATIVES_ARE_LINEAR")
  have hAeDiff (word : List (Fin 4)) (hw : word.length ≤ k) (n m : ℕ) :
      ((approx word n - approx word m : Lp F 2 mQ) : V → F) =ᵐ[mQ]
        iter word (coord ∘ (θ n - θ m)) := by
    rw [hOrdDiff n m word]
    exact (Lp.coeFn_sub _ _).trans (((hApprox word hw).1 n).sub ((hApprox word hw).1 m))
  run_tac liftM (recordBoundary "ORDERED_DERIVATIVE_DIFFERENCES_HAVE_EXACT_LP_VALUES")
  have hEstimate (v : Core) (f : V → Cf) (hv : v.val.val = Desc f)
      (y : List (Fin 4) → Lp F 2 mQ)
      (hy : ∀ word, word.length ≤ k → (y word : V → F) =ᵐ[mQ] iter word (coord ∘ f))
      (hb : ∀ j : Fin (k+1), eLpNorm (Jt (Desc f) j.val) 2 μ ≤
        mass * ENNReal.ofReal A * ∑ l : Fin (k+1), ∑ i : Fin l.val → Fin 4,
          eLpNorm (iter (List.ofFn i) (coord ∘ f)) 2 mQ) :
      ‖coreJet v‖ ≤ D * SlotMass y := by
    have hSum : (∑ l : Fin (k+1), ∑ i : Fin l.val → Fin 4,
          eLpNorm (iter (List.ofFn i) (coord ∘ f)) 2 mQ) = ENNReal.ofReal (SlotMass y) := by
      change _ = ENNReal.ofReal (∑ l : Fin (k+1), ∑ i : Fin l.val → Fin 4, ‖y (List.ofFn i)‖)
      rw [ofReal_ordered_norm_sum]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro i _
      exact eLpNorm_eq_of_lp_read (hy (List.ofFn i) (by
        rw [List.length_ofFn]; exact Nat.le_of_lt_succ l.isLt))
    run_tac liftM (recordBoundary "FINITE_ORDERED_SUM_EQUALS_REAL_LP_NORM_SUM")
    have hReal (j : Fin (k+1)) : ‖orig j v‖ ≤ mass.toReal * A * SlotMass y := by
      have hnonneg : 0 ≤ SlotMass y :=
        Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ => norm_nonneg (y (List.ofFn i))
      have hBoundReal : (eLpNorm (Jt (Desc f) j.val) 2 μ).toReal ≤ mass.toReal * A * SlotMass y := by
        apply real_bound_of_measured_bound hmTop hA.le hnonneg
        exact (hb j).trans_eq (congrArg (fun z => mass * ENNReal.ofReal A * z) hSum)
      change ‖(v.val.property.2 j).toLp (Jt v.val.val j.val)‖ ≤ _
      rw [Lp.norm_toLp, hv]
      exact hBoundReal
    run_tac liftM (recordBoundary "EACH_NATIVE_JET_SLOT_BOUNDED_IN_REAL_NORM")
    let B := mass.toReal * A
    have hTotal : ‖coreJet v‖ ≤ (Fintype.card (Fin (k+1)) : ℝ) * (B * SlotMass y) :=
      product_norm_le_card_mul (coreJet v) (B * SlotMass y) hReal
    run_tac liftM (recordBoundary "FINITE_NATIVE_PILP_NORM_BOUND")
    rw [Fintype.card_fin, ← mul_assoc] at hTotal
    exact hTotal
  run_tac liftM (recordBoundary "SAME_FINITE_NATIVE_PILP_NORM_BOUND")
  have hSeq (n : ℕ) : ‖coreJet (a n)‖ ≤ D * SlotMass (fun word => approx word n) := by
    let yn : List (Fin 4) → Lp F 2 mQ := fun word => approx word n
    have hReadN (word : List (Fin 4)) (hw : word.length ≤ k) :
        (yn word : V → F) =ᵐ[mQ] iter word (coord ∘ θ n) := (hApprox word hw).1 n
    have h := hEstimate (a n) (θ n) (ha n) yn
    run_tac liftM (recordBoundary "EXACT_NATIVE_NORM_BOUND_FIXED_READ_TELESCOPE")
    exact h hReadN (hAnBound n)
  run_tac liftM (recordBoundary "ROUTINE_SINGLE_EXACT_CORE_BOUND")
  have hDS (n m : ℕ) :
      ‖coreJet (a n) - coreJet (a m)‖ ≤ D * SlotMass (fun word => approx word n - approx word m) := by
    let yd : List (Fin 4) → Lp F 2 mQ := fun word => approx word n - approx word m
    have hReadD (word : List (Fin 4)) (hw : word.length ≤ k) :
        (yd word : V → F) =ᵐ[mQ] iter word (coord ∘ (θ n - θ m)) := hAeDiff word hw n m
    have h := hEstimate (aDiff n m) (θ n - θ m) (haDiff n m) yd
    have hB := h hReadD (hDiffBound n m)
    exact (congrArg norm (hJetSub n m)).symm.le.trans hB
  run_tac liftM (recordBoundary "ACTUAL_NATIVE_NORM_AND_DIFFERENCE_BOUNDED")
  letI : CompleteSpace Jet := inferInstanceAs
    (CompleteSpace (CovariantSobolev.JetL2 (n := 4) (r := ASDDomains.coefficientDimension) μ 0 k))
  obtain ⟨xx, hLim, hxBound⟩ :=
    same_cauchy_limit_from_ordered_reads k D (fun n => coreJet (a n)) approx jets
      (fun word hw => (hApprox word hw).2) hSeq hDS
  run_tac liftM (recordBoundary "ACTUAL_NATIVE_COMPLETE_LIMIT_IN_FINITE_REPRESENTATION")
  have hNative (n : ℕ) : coreJet (a n) ∈ Native := subset_closure ⟨a n, rfl⟩
  have hNativeClosed : IsClosed Native := isClosed_closure (s := Set.range coreJet)
  have hx : xx ∈ X := by
    rw [← SetLike.mem_coe, hX]
    exact hNativeClosed.mem_of_tendsto hLim (Eventually.of_forall hNative)
  let x : X := ⟨xx,hx⟩
  let ax (n : ℕ) : X := ⟨coreJet (a n), by rw [← SetLike.mem_coe, hX]; exact hNative n⟩
  have hlX : Tendsto ax atTop (𝓝 x) := tendsto_subtype_rng.mpr hLim
  have hxRead (word : List (Fin 4)) (hw : word.length ≤ k) : read word x = jets word := by
    have hr (n : ℕ) : read word (ax n) = approx word n := by
      apply Lp.ext
      have hAt (z : Off) (v : Fin 0 → V) : θ n z.val v = C.fiberIsometry z
          ((a n).val.val (pc z) (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) :=
        (hAnRead n z v).trans (congrArg
          (fun U : Tensor => C.fiberIsometry z (U (pc z)
            (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) (ha n).symm)
      exact (hRead (a n) (ax n) rfl (θ n) (hθ n).1.contDiffOn hAt word hw).trans
        ((hApprox word hw).1 n).symm
    have hRes := ((read word).continuous.tendsto x).comp hlX
    exact tendsto_nhds_unique (by simpa only [Function.comp_def, hr] using hRes) (hApprox word hw).2
  run_tac liftM (recordBoundary "ACTUAL_NATIVE_COMPLETE_LIMIT_AND_ITS_EXACT_ORDERED_CHART_READS")
  have hPhi : ContinuousOn phi U :=
    C.chart.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
      (fun _ hx' => hx')
  have hPhysClosed : IsClosed Phys :=
    (hQ.image_of_continuousOn (hPhi.mono hQU)).isClosed.preimage continuous_subtype_val
  have hPhysMeas : MeasurableSet Phys := hPhysClosed.measurableSet
  run_tac liftM (recordBoundary "ACTUAL_PHYSICAL_IMAGE_MEASURABLE")
  have hxSupport (j : Fin (k+1)) : ∀ᵐ q ∂μ, q ∉ Phys → x.val.ofLp j q = 0 := by
    let L := Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 j.val) 2 μ
    let proj : Jet →L[ℝ] L := PiLp.proj (𝕜 := ℝ) 2
      (fun i : Fin (k + 1) => Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 i.val) 2 μ) j
    let ss : ℕ → L := fun n => proj (coreJet (a n))
    have hl : Tendsto ss atTop (𝓝 (proj xx)) := (proj.continuous.tendsto xx).comp hLim
    have hs (n : ℕ) : ∀ᵐ q ∂μ, q ∈ Physᶜ → ss n q = 0 := by
      have hr : (ss n : P → _) =ᵐ[μ] Jt (a n).val.val j.val := hCoreRead (a n) j
      filter_upwards [hr] with q hq hOut
      exact hq.trans ((congrFun (congrArg (fun T : Tensor => Jt T j.val) (ha n)) q).trans
        (hAnSupport n j q hOut))
    exact supported_lp_of_norm_limit hPhysMeas.compl ss (proj xx) hl hs
  run_tac liftM (recordBoundary "EVERY_LIMITED_NATIVE_SLOT_HAS_THE_SAME_SUPPORT")
  refine ⟨x, a, ha, hLim, hxBound, hxRead, hxSupport, ?_⟩
  intro T hT hPull
  apply (hPhysicalIff x (nativeCoeff T) hT).1
  have hOffOpen := original_off_axis_source_isOpen G ν C.chart
  have hInc : MeasurableEmbedding (Subtype.val : Off → V) :=
    MeasurableEmbedding.subtype_coe hOffOpen.measurableSet
  have he : (fun z : V => R0 x z) =ᵐ[mQ] fun z => coord.symm (jets [] z) := by
    change (scalarDecode mQ coord (read [] x) : V4 → Cf0) =ᵐ[mQ] _
    rw [hxRead [] (Nat.zero_le k)]
    exact scalarDecode_read mQ coord (jets [])
  have hMeasDom : Measure.map (Subtype.val : Off → V) mOff ≤ mQ := by
    change Measure.map (Subtype.val : Off → V) (Measure.comap (Subtype.val : Off → V) mQ) ≤ mQ
    rw [hInc.map_comap]
    exact Measure.restrict_le_self
  have he' : (fun z : V => R0 x z) =ᵐ[Measure.map (Subtype.val : Off → V) mOff]
      fun z => coord.symm (jets [] z) := he.filter_mono (ae_mono hMeasDom)
  have hOffEq : (fun z : Off => R0 x z.val) =ᵐ[mOff] fun z => coord.symm (jets [] z.val) :=
    hInc.ae_map_iff.mp he'
  filter_upwards [hOffEq, hPull] with z hR hz
  change R0 x z.val 0 = Change z (nativeCoeff T (pc z))
  rw [hR, hz, hChange z T]

run_cmd recordBoundary "ALL_ORIGINAL_NATIVE_SUPPORT_AND_SAME_PHYSICAL_ZERO_SLOT"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDAllOrderCompactCoverApproximationsReturnTheSameClosedScalarJet
