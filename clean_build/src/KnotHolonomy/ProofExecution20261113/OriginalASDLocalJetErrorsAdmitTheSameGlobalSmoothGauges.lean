import KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakEndTensorsHaveTheirFullAxisCoverLp

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 65000
set_option maxHeartbeats 1600000

open KnotHolonomy.FullContracts20261013.ASDSectors

open Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold
namespace KnotHolonomy.ProofExecution20261113.OriginalASDLocalJetErrorsAdmitTheSameGlobalSmoothGauges
universe u

/-- Square the physical L² seminorm without requiring its finiteness. -/
private theorem l2_eq_sqrt_energy
    {α F : Type*} [MeasurableSpace α] [TopologicalSpace F] [ENorm F]
    {μ : Measure α} {f : α → F} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simpa only [h2] using eLpNorm_eq_lintegral_rpow_enorm_toReal
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hf

private theorem l2_bound_iff_energy
    {α F : Type*} [MeasurableSpace α] [TopologicalSpace F] [ENorm F]
    {μ : Measure α} {f : α → F} (hf : AEStronglyMeasurable f μ) (C : ℝ≥0∞) :
    eLpNorm f 2 μ ≤ C ↔ (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ≤ C ^ (2 : ℝ) := by
  constructor
  · intro h
    have hs := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2)
    have hexp : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    rwa [l2_eq_sqrt_energy hf, ← ENNReal.rpow_mul, hexp, ENNReal.rpow_one] at hs
  · intro h
    have hs := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hexp : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    rw [← ENNReal.rpow_mul, hexp, ENNReal.rpow_one] at hs
    rwa [l2_eq_sqrt_energy hf]

/-- On the finite physical window, comparison on bounded measurable cuts
suffices for the restriction of the very same coordinate function. -/
private theorem local_bound_from_bounded_cuts
    {α F : Type*} [MeasurableSpace α] [TopologicalSpace F] [ENorm F] [Zero F]
    (hContinuous : Continuous (enorm : F → ℝ≥0∞))
    (hZero : ‖(0 : F)‖ₑ = 0) (hFiniteNorm : ∀ x : F, ‖x‖ₑ ≠ ⊤)
    (μ : Measure α) (U : Set α) (hU : MeasurableSet U)
    [IsFiniteMeasure (μ.restrict U)] (f : α → F) (hf : AEStronglyMeasurable f μ)
    (C : ℝ≥0∞)
    (hCut : ∀ s : Set α, MeasurableSet s → MemLp (s.indicator f) 2 μ →
      eLpNorm (s.indicator f) 2 (μ.restrict U) ≤ C) :
    eLpNorm f 2 (μ.restrict U) ≤ C := by
  classical
  let f' := hf.mk f
  let s (N : ℕ) := U ∩ {x | ‖f' x‖ₑ ≤ ENNReal.ofReal (N : ℝ)}
  have hsm (N : ℕ) : MeasurableSet (s N) :=
    hU.inter (measurableSet_le (hContinuous.comp_stronglyMeasurable hf.stronglyMeasurable_mk).measurable measurable_const)
  have hSub (N : ℕ) : s N ⊆ U := inter_subset_left
  have hMono : Monotone s := by
    intro N P hNP x hx
    change x ∈ U ∧ ‖f' x‖ₑ ≤ ENNReal.ofReal (N : ℝ) at hx
    change x ∈ U ∧ ‖f' x‖ₑ ≤ ENNReal.ofReal (P : ℝ)
    exact ⟨hx.1, hx.2.trans (ENNReal.ofReal_le_ofReal (Nat.cast_le.mpr hNP))⟩
  have hLp (N : ℕ) : MemLp ((s N).indicator f) 2 μ := by
    have hInt : (∫⁻ x, ‖(s N).indicator f x‖ₑ ^ (2 : ℝ) ∂μ) ≤
        ENNReal.ofReal (N : ℝ) ^ (2 : ℝ) * μ U := by
      calc
        _ ≤ ∫⁻ x, U.indicator (fun _ => ENNReal.ofReal (N : ℝ) ^ (2 : ℝ)) x ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [hf.ae_eq_mk] with x hx
          by_cases hmem : x ∈ s N
          · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hSub N hmem), hx]
            exact ENNReal.rpow_le_rpow hmem.2 (by norm_num)
          · rw [Set.indicator_of_notMem hmem, hZero]
            simp
        _ = _ := lintegral_indicator_const hU _
    have hFinite : μ U < ⊤ := by
      rw [← Measure.restrict_apply_univ]
      exact measure_lt_top (μ.restrict U) Set.univ
    have hConst : ENNReal.ofReal (N : ℝ) ^ (2 : ℝ) ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top).ne
    rw [memLp_iff, l2_eq_sqrt_energy (hf.indicator (hsm N))]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (ne_of_lt (hInt.trans_lt (ENNReal.mul_lt_top hConst.lt_top hFinite)))
  let e (N : ℕ) (x : α) : ℝ≥0∞ := ‖(s N).indicator f x‖ₑ ^ (2 : ℝ)
  have he (N : ℕ) : AEMeasurable (e N) (μ.restrict U) :=
    (hContinuous.comp_aestronglyMeasurable (hf.restrict.indicator (hsm N))).aemeasurable.pow_const _
  have heMono : Monotone e := by
    intro N P hNP x
    by_cases hmem : x ∈ s N
    · simp only [e, Set.indicator_of_mem hmem, Set.indicator_of_mem (hMono hNP hmem), le_refl]
    · rw [show e N x = 0 by simp [e, Set.indicator_of_notMem hmem, hZero]]
      exact bot_le
  have heLim : (fun x => ⨆ N, e N x) =ᵐ[μ.restrict U] (fun x => ‖f x‖ₑ ^ (2 : ℝ)) := by
    filter_upwards [ae_restrict_mem hU] with x hx
    apply le_antisymm
    · refine iSup_le (fun N => ?_)
      by_cases hm : x ∈ s N
      · simp [e, Set.indicator_of_mem hm]
      · simp [e, Set.indicator_of_notMem hm, hZero]
    · obtain ⟨N, hN⟩ := exists_nat_ge (‖f' x‖ₑ.toReal)
      have hle : ‖f' x‖ₑ ≤ ENNReal.ofReal (N : ℝ) :=
        (ENNReal.ofReal_toReal (hFiniteNorm (f' x))).symm.le.trans (ENNReal.ofReal_le_ofReal hN)
      have hm : x ∈ s N := ⟨hx, hle⟩
      simpa only [e, Set.indicator_of_mem hm] using
        (le_iSup (fun N => e N x) N)
  apply (l2_bound_iff_energy hf.restrict C).2
  calc
    (∫⁻ x in U, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) = ∫⁻ x in U, ⨆ N, e N x ∂μ :=
      lintegral_congr_ae heLim.symm
    _ = ⨆ N, ∫⁻ x in U, e N x ∂μ := lintegral_iSup' he (.of_forall fun x _ _ h => heMono h x)
    _ ≤ C ^ (2 : ℝ) := iSup_le fun N =>
      (l2_bound_iff_energy (hf.restrict.indicator (hsm N)) C).1 (hCut (s N) (hsm N) (hLp N))

/-- The chart condition uses the actual map on its own measure, so a measurable
replacement is used only to justify measurability of the pulled-back cut. -/
private theorem pulled_cut_memLp_and_bound
    {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup F]
    (ν : Measure β) {q : β → α} (hq : AEMeasurable q ν)
    {s : Set α} (hs : MeasurableSet s) {f : β → F} (hf : MemLp f 2 ν) :
    MemLp ((q ⁻¹' s).indicator f) 2 ν ∧
      eLpNorm ((q ⁻¹' s).indicator f) 2 ν ≤ eLpNorm f 2 ν := by
  classical
  have hm : MeasurableSet (hq.mk q ⁻¹' s) := hs.preimage hq.measurable_mk
  have heq : (hq.mk q ⁻¹' s).indicator f =ᵐ[ν] (q ⁻¹' s).indicator f := by
    filter_upwards [hq.ae_eq_mk] with x hx
    simp only [Set.indicator, Set.mem_preimage, hx]
  refine ⟨MemLp.ae_eq heq (hf.indicator hm), ?_⟩
  rw [← eLpNorm_congr_ae heq]
  exact eLpNorm_indicator_le f hm

/-- The cover need not be disjoint. Its squared local budgets sum to
at most the square of the sum of the nonnegative budgets. -/
private theorem global_l2_of_local_budgets
    {α F : Type*} [MeasurableSpace α] [TopologicalSpace F] [ENorm F]
    (μ : Measure α) (U : ℕ → Set α) (hCover : (⋃ i, U i) = Set.univ)
    (f : α → F) (hf : AEStronglyMeasurable f μ)
    (c : ℝ) (hc : 0 ≤ c) (δ : ℕ → ℝ) (hδ0 : ∀ i, 0 ≤ δ i) (hδ : Summable δ)
    (hLoc : ∀ i, eLpNorm f 2 (μ.restrict (U i)) ≤ ENNReal.ofReal (c * δ i)) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (c * ∑' i, δ i) := by
  have hLocal (i : ℕ) :
      (∫⁻ x in U i, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ≤ ENNReal.ofReal ((c * δ i) ^ 2) := by
    have h := (l2_bound_iff_energy hf.restrict _).1 (hLoc i)
    rwa [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hc (hδ0 i)) (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_two] at h
  have hBudget :
      (∑' i, ENNReal.ofReal ((c * δ i) ^ 2)) ≤ ENNReal.ofReal ((c * ∑' i, δ i) ^ 2) := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun t => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hsq : ∑ i ∈ t, (c * δ i) ^ 2 ≤ (∑ i ∈ t, c * δ i) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ => mul_nonneg hc (hδ0 j)) hi)
        (mul_nonneg hc (hδ0 i))
    have hle : ∑ i ∈ t, c * δ i ≤ c * ∑' i, δ i := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hδ.sum_le_tsum t (fun i _ => hδ0 i)) hc
    exact hsq.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => mul_nonneg hc (hδ0 i)) hle 2)
  apply (l2_bound_iff_energy hf _).2
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hc (tsum_nonneg hδ0)) (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_two]
  calc
    (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) = (∫⁻ x in ⋃ i, U i, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) := by
      rw [hCover, Measure.restrict_univ]
    _ ≤ ∑' i, ∫⁻ x in U i, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := lintegral_iUnion_le _ _
    _ ≤ ∑' i, ENNReal.ofReal ((c * δ i) ^ 2) := ENNReal.tsum_le_tsum hLocal
    _ ≤ _ := hBudget

private theorem memLp_add_back {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    (μ : Measure α) (e f w : α → F) (h : e = f - w)
    (he : MemLp e 2 μ) (hw : MemLp w 2 μ) : MemLp f 2 μ := by
  have hadd := he.add hw
  simpa only [h, sub_add_cancel] using hadd

private abbrev slotFintype (k dim : ℕ) (eqFin : DecidableEq (Fin k)) :
    Fintype ((Fin k → Fin 4) × Fin dim) :=
  @instFintypeProd (Fin k → Fin 4) (Fin dim)
    (@Pi.instFintype (Fin k) (fun _ => Fin 4) eqFin
      (Fin.fintype k) (fun _ => Fin.fintype 4)) (Fin.fintype dim)

/-- The Euclidean space on a finite coordinate set has the same L² classes for
any enumeration supplied by a Fintype instance. -/
private theorem memLp_euclidean_change_fintype
    {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → EuclideanSpace ℝ ι)
    (old new : Fintype ι) (hf : letI := old; MemLp f 2 μ) :
    letI := new; MemLp f 2 μ := by
  have h : new = old := Subsingleton.elim _ _
  subst new
  exact hf


private theorem aeStronglyMeasurable_euclidean_change_fintype
    {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → EuclideanSpace ℝ ι)
    (old new : Fintype ι) (hf : letI := old; AEStronglyMeasurable f μ) :
    letI := new; AEStronglyMeasurable f μ := by
  have h : new = old := Subsingleton.elim _ _
  subst new
  exact hf

open scoped MatrixOrder

theorem the_same_original_smooth_gauges_enter_the_core_with_their_actual_positive_jet_errors :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  let E := S.bundle;
  let H := S.endGeometry;
  let V := SU2Model;
  let X := ASDWeightedGauge.EndModel;
  let Y := ASDWeightedGauge.EndFiber E;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q;
  letI : MeasurableSpace M := borel M;
  letI := Classical.propDecidable;
  let Z := Model 4;
  let g := S.metricData.metric;
  let μ := S.measure;
  let A := S.reference.val.val;
  let DE := S.nativeEnd;
  let m := S.order;
  let b := ASDWeightedGauge.endCoefficientBasis;
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := Y);
  let weight := fun (k : ℕ) (B : Tensor k) => CovariantWeakSobolev.weightedTensor X g b (fun _ => 1) B;
  let Gauge := ASDWeightedGauge.ContinuousGauge E;
  let J := ASDWeightedGauge.PositiveJetSpace μ m;
  let Core := ASDWeightedGauge.SmoothCore E H S.atlas g μ A DE m;
  let rank := fun j : Fin m => CovariantSobolev.tensorRank 0 j.succ.val;
  let Tan := TangentSpace (𝓡 4) (M := M);
  (∀ a : M, @Measurable M (Z →L[ℝ] Z) (borel M) (borel (Z →L[ℝ] Z))
    (fun p => ((trivializationAt Z Tan a).continuousLinearMapAt ℝ p).comp
      ((trivializationAt Z Tan p).symmL ℝ p))) →
  (∀ a : M, @Measurable M (X →L[ℝ] X) (borel M) (borel (X →L[ℝ] X))
    (fun p => ((trivializationAt X Y p).continuousLinearMapAt ℝ p).comp
      ((trivializationAt X Y a).symmL ℝ p))) →
  ∀ (U : ℕ → Set M) (phys : ℕ → Measure Z) (q : ℕ → Z → M),
    (⋃ i, U i) = Set.univ →
    (∀ i, IsOpen (U i) ∧ AEMeasurable (q i) (phys i) ∧
      Measure.map (q i) (phys i) = μ.restrict (U i) ∧ phys i Set.univ < (⊤ : ℝ≥0∞)) →
    ∀ (readAt : ∀ (i k : ℕ) (w : Fin k → Fin 4) (z : Z),
      ContinuousMultilinearMap ℝ (fun _ : Fin k => TangentSpace (𝓡 4) (q i z)) (Y (q i z)) →ₗ[ℝ] X),
    let read := fun (i k : ℕ) (B : Tensor k) (w : Fin k → Fin 4) (z : Z) =>
      readAt i k w z (B (q i z));
    ∀ (L : ℕ → ℝ), (∀ i, 0 < L i) →
    (∀ i (k : ℕ), 1 ≤ k → k ≤ m → ∀ B : Tensor k,
      MemLp (weight k B) 2 μ → (∀ w, MemLp (read i k B w) 2 (phys i)) →
      eLpNorm (weight k B) 2 (μ.restrict (U i)) ≤
        ENNReal.ofReal (L i) * ∑ w : Fin k → Fin 4, eLpNorm (read i k B w) 2 (phys i)) →
    ∀ (u : Gauge) (jets : J) (T : ASDWeightedGauge.WeakJets E m),
    ASDWeightedGauge.WeakJetRealization E H g μ A DE m u jets T →
    ∀ (v : ℕ → ASDConfiguration.SmoothGauge E),
      (∀ n, ASDWeightedGauge.OrbifoldSmoothGauge E S.atlas (v n)) →
    ∀ (hs : ∀ n, CovariantSobolev.SmoothTensor X
      (ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E (v n)))),
    let err : ℕ → (j : Fin m) → Tensor (rank j) := fun n j =>
      let B : Tensor (rank j) :=
        EndHigherCovariantJets.smoothEndJetTensor E H g A DE
          (ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E (v n)))
          (hs n) j.succ.val;
      let W : Tensor (rank j) := T j.succ;
      fun p : M => B p - W p;
    ∀ (ε δ : ℕ → ℝ), (∀ n, 0 ≤ ε n) → (∀ i, 0 ≤ δ i) → Summable δ →
      (∀ n i (j : Fin m) w, MemLp (read i (rank j) (err n j) w) 2 (phys i)) →
      (∀ n i (j : Fin m), ENNReal.ofReal (L i) *
        (∑ w : Fin (rank j) → Fin 4, eLpNorm (read i (rank j) (err n j) w) 2 (phys i)) ≤
        ENNReal.ofReal (ε n * δ i)) →
      ∃ vCore : ℕ → Core,
        (∀ n, (vCore n).val = v n) ∧
        (∀ n i (j : Fin m),
          eLpNorm (weight (rank j) (err n j)) 2 (μ.restrict (U i)) ≤ ENNReal.ofReal (ε n * δ i)) ∧
        (∀ n (j : Fin m),
          MemLp (weight (rank j) (err n j)) 2 μ ∧
          eLpNorm (weight (rank j) (err n j)) 2 μ ≤ ENNReal.ofReal (ε n * ∑' i, δ i))
:= by
  classical
  intro K disk ν omega S G M E H V X Y
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  let _ : ∀ q : M, NormedAddCommGroup (E.Fiber q) := ASDSectors.FramedSU2Bundle.normedFiber E
  let _ : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := ASDSectors.FramedSU2Bundle.hermitianFiber E
  let _ : ∀ q : M, NormedSpace ℝ (E.Fiber q) := ASDSectors.FramedSU2Bundle.realNormedFiber E
  let _ : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := ASDSectors.FramedSU2Bundle.scalarTower E
  let _ : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  let _ : ∀ q : M, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  intro Z g μ A DE m b Tensor weight Gauge J Core rank Tan hTan hEnd U phys q hCover
    hWindow readAt read L hL hCompare u jets T hReal v hOrb hs err ε δ hε hδ hSum hRead hBudget
  let a (n : ℕ) := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E (v n))
  let N (n : ℕ) (j : Fin m) : Tensor (rank j) :=
    EndHigherCovariantJets.smoothEndJetTensor E H g A DE (a n) (hs n) (j.val + 1)
  let SlotIndex (j : Fin m) :=
    (Fin (rank j) → Fin 4) × Fin ASDWeightedGauge.endCoefficientDimension
  let Slot (j : Fin m) := EuclideanSpace ℝ (SlotIndex j)
  let raw (n : ℕ) (j : Fin m) : M → Slot j :=
    CovariantSobolev.weightedJet X g DE.val b (fun _ => 1) (a n) (j.val + 1)
  let Ew (n : ℕ) (j : Fin m) := weight (rank j) (err n j)
  let Ww (j : Fin m) := weight (rank j) (T j.succ)
  let dense (n : ℕ) (j : Fin m) := weight (rank j) (N n j)
  have hWeights (n : ℕ) (j : Fin m) : dense n j = raw n j := by
    funext x
    apply PiLp.ext
    intro l
    simp only [dense, weight, raw, CovariantWeakSobolev.weightedTensor, CovariantSobolev.weightedJet,
      PiLp.toLp_apply, one_mul]
    exact congrArg (fun y => CovariantSobolev.metricFiberCoefficient X b x y l.2)
      (congrFun (EndHigherCovariantJets.smoothEndJetTensor_full_value
        E H g A DE (a n) (hs n) (j.val + 1) x) _)
  have hCoeffSub (x : M) (c : Fin ASDWeightedGauge.endCoefficientDimension)
      (p₁ p₂ : Y x) :
      CovariantSobolev.metricFiberCoefficient X b x (p₁ - p₂) c =
        CovariantSobolev.metricFiberCoefficient X b x p₁ c -
          CovariantSobolev.metricFiberCoefficient X b x p₂ c := by
    unfold CovariantSobolev.metricFiberCoefficient
    change (∑ i, CFC.sqrt (CovariantSobolev.fiberGram X b x) c i *
        (b.coord i) (CovariantSobolev.fiberCoordinates X x (p₁ - p₂))) =
      (∑ i, CFC.sqrt (CovariantSobolev.fiberGram X b x) c i *
        (b.coord i) (CovariantSobolev.fiberCoordinates X x p₁)) -
      ∑ i, CFC.sqrt (CovariantSobolev.fiberGram X b x) c i *
        (b.coord i) (CovariantSobolev.fiberCoordinates X x p₂)
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib]
  have hErr (n : ℕ) (j : Fin m) : Ew n j = dense n j - Ww j := by
    funext x
    apply PiLp.ext
    intro l
    simp only [Ew, dense, Ww, weight, err, N, a, Fin.val_succ, CovariantWeakSobolev.weightedTensor, one_mul, Pi.sub_apply, PiLp.toLp_apply,
      PiLp.sub_apply, sub_apply,
      hCoeffSub]
  have hWeakOriginal (j : Fin m) : MemLp (Ww j) 2 μ := by
    let weakSlot : Lp (Slot j) 2 μ := WithLp.ofLp jets j
    have hRep : Ww j =ᵐ[μ] MeasureTheory.AEEqFun.cast weakSlot.val := hReal.2.2 j
    exact MemLp.ae_eq hRep.symm (Lp.memLp weakSlot)
  have hOriginalMeas (n : ℕ) (j : Fin m) : AEStronglyMeasurable (raw n j) μ :=
    (OriginalASDNativeEndProductAndBorelJets.originalEnd_smoothJet_is_measurable_inItsPreferredSlots
      S hTan hEnd (a n) (hs n) (j.val + 1)).aestronglyMeasurable
  let _ : ∀ k : ℕ, DecidableEq (Fin k) :=
    fun _ a b => Classical.propDecidable (a = b)
  have hWeakLp (j : Fin m) : MemLp (Ww j) 2 μ :=
    memLp_euclidean_change_fintype μ (Ww j) (slotFintype (rank j) ASDWeightedGauge.endCoefficientDimension (instDecidableEqFin (rank j)))
      (slotFintype (rank j) ASDWeightedGauge.endCoefficientDimension (fun a b => Classical.propDecidable (a = b))) (hWeakOriginal j)
  have hRawMeas (n : ℕ) (j : Fin m) : AEStronglyMeasurable (dense n j) μ := by
    rw [hWeights n j]
    exact aeStronglyMeasurable_euclidean_change_fintype μ (raw n j) (slotFintype (rank j) ASDWeightedGauge.endCoefficientDimension (instDecidableEqFin (rank j)))
      (slotFintype (rank j) ASDWeightedGauge.endCoefficientDimension (fun a b => Classical.propDecidable (a = b))) (hOriginalMeas n j)
  have hErrMeas (n : ℕ) (j : Fin m) : AEStronglyMeasurable (Ew n j) μ := by
    rw [hErr n j]
    exact (hRawMeas n j).sub (hWeakLp j).aestronglyMeasurable
  have hRank (k : ℕ) : CovariantSobolev.tensorRank 0 k = k := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (fun t => t + 1) ih
  have hLocalErr (n i : ℕ) (j : Fin m) :
      eLpNorm (weight (rank j) (err n j)) 2 (μ.restrict (U i)) ≤
        ENNReal.ofReal (ε n * δ i) := by
    let k := rank j
    let B : Tensor k := err n j
    have hk : 1 ≤ k := by
      change 1 ≤ CovariantSobolev.tensorRank 0 (j.val + 1)
      rw [hRank]
      omega
    have hkm : k ≤ m := by
      change CovariantSobolev.tensorRank 0 (j.val + 1) ≤ m
      rw [hRank]
      exact j.isLt
    have hf : AEStronglyMeasurable (weight k B) μ := hErrMeas n j
    have hRd : ∀ w, MemLp (read i k B w) 2 (phys i) := hRead n i j
    obtain ⟨hU, hq, hMap, hFinite⟩ := hWindow i
    let _ : IsFiniteMeasure (μ.restrict (U i)) := ⟨by
      rw [← hMap, Measure.map_apply_of_aemeasurable hq MeasurableSet.univ, Set.preimage_univ]
      exact hFinite⟩
    apply local_bound_from_bounded_cuts continuous_enorm enorm_zero (fun _ => enorm_ne_top)
      μ (U i) hU.measurableSet (weight k B) hf
    intro s hMeas hLp
    let cut : Tensor k := fun x => if x ∈ s then B x else 0
    have hWC : weight k cut = s.indicator (weight k B) := by
      funext x
      by_cases hx : x ∈ s
      · simp only [weight, CovariantWeakSobolev.weightedTensor, cut, ite_eq_left hx,
          Set.indicator_of_mem hx]
      · simp only [weight, CovariantWeakSobolev.weightedTensor, cut, ite_eq_right hx,
          Set.indicator_of_notMem hx]
        apply PiLp.ext
        intro l
        simp [CovariantSobolev.metricFiberCoefficient]
    have hRC (w : Fin k → Fin 4) :
        read i k cut w = (q i ⁻¹' s).indicator (read i k B w) := by
      funext z
      by_cases hz : q i z ∈ s
      · simp only [read, cut, ite_eq_left hz, Set.indicator_of_mem (show z ∈ q i ⁻¹' s from hz)]
      · simp only [read, cut, ite_eq_right hz, map_zero,
          Set.indicator_of_notMem (show z ∉ q i ⁻¹' s from hz)]
    have hCutWeight : MemLp (weight k cut) 2 μ := by
      rw [hWC]
      exact hLp
    have hCutRead (w : Fin k → Fin 4) :
        MemLp (read i k cut w) 2 (phys i) ∧
          eLpNorm (read i k cut w) 2 (phys i) ≤ eLpNorm (read i k B w) 2 (phys i) := by
      rw [hRC w]
      exact pulled_cut_memLp_and_bound (phys i) hq hMeas (hRd w)
    have h := hCompare i k hk hkm cut hCutWeight (fun w => (hCutRead w).1)
    rw [hWC] at h
    refine h.trans ((mul_le_mul_of_nonneg_left ?_ (by positivity)).trans (hBudget n i j))
    exact Finset.sum_le_sum (fun w _ => (hCutRead w).2)
  have hGlobalErr (n : ℕ) (j : Fin m) :
      eLpNorm (Ew n j) 2 μ ≤ ENNReal.ofReal (ε n * ∑' i, δ i) :=
    global_l2_of_local_budgets μ U hCover (Ew n j) (hErrMeas n j)
      (ε n) (hε n) δ hδ hSum (fun i => hLocalErr n i j)
  have hErrLp (n : ℕ) (j : Fin m) : MemLp (Ew n j) 2 μ :=
    (hGlobalErr n j).trans_lt ENNReal.ofReal_lt_top
  have hDenseLp (n : ℕ) (j : Fin m) : MemLp (dense n j) 2 μ :=
    memLp_add_back μ (Ew n j) (dense n j) (Ww j) (hErr n j) (hErrLp n j) (hWeakLp j)
  have hRawOriginal (n : ℕ) (j : Fin m) :
      letI := slotFintype (rank j) ASDWeightedGauge.endCoefficientDimension (instDecidableEqFin (rank j)); MemLp (raw n j) 2 μ := by
    let _ : Fintype (SlotIndex j) := slotFintype (rank j) ASDWeightedGauge.endCoefficientDimension (instDecidableEqFin (rank j))
    rw [← hWeights n j]
    exact memLp_euclidean_change_fintype μ (dense n j) (slotFintype (rank j) ASDWeightedGauge.endCoefficientDimension (fun a b => Classical.propDecidable (a = b)))
      (slotFintype (rank j) ASDWeightedGauge.endCoefficientDimension (instDecidableEqFin (rank j))) (hDenseLp n j)
  let vCore : ℕ → Core := fun n => ⟨v n, hOrb n, hs n, hRawOriginal n⟩
  refine ⟨vCore, ?_, ?_, ?_⟩
  · intro n
    rfl
  · exact hLocalErr
  · intro n j
    exact ⟨hErrLp n j, hGlobalErr n j⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDLocalJetErrorsAdmitTheSameGlobalSmoothGauges
