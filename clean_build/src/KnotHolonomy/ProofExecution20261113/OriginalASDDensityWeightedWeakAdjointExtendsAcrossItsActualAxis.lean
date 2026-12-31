import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredWeakFirstJetsExtendAcrossTheActualDeletedAxis

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDDensityWeightedWeakAdjointExtendsAcrossItsActualAxis

universe u

open _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1265:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_87f473a75958_B1265_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
let V := Model 4;
let AX : Set V := {x | ASDGeometry.normalProjection x = 0};
let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
∀ (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F],
  let δ := fun (i : Fin 4) (v : V → F) x => fderiv ℝ v x (d i);
  ∀ (U : Set V), IsOpen U →
    let flat := (volume : Measure V).restrict U;
    let Test := fun (W : Set V) (v : V → F) =>
      ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ W;
    ∀ (ρ : V → ℝ) (a : Fin 4 → Fin 4 → V → ℝ)
      (b : Fin 4 → V → F →L[ℝ] F) (c : V → F →L[ℝ] F),
      ContDiffOn ℝ ∞ ρ U → (∀ x ∈ U, 0 < ρ x) →
      (∀ i j, ContDiffOn ℝ ∞ (a i j) U) →
      (∀ i, ContDiffOn ℝ ∞ (b i) U) → ContDiffOn ℝ ∞ c U →
      let phys := flat.withDensity (fun x => ENNReal.ofReal (ρ x));
      let A := fun (i j : Fin 4) (v : V → F) x => (ρ x * a i j x) • v x;
      let B := fun (i : Fin 4) (v : V → F) x => (ρ x) • (b i x).adjoint (v x);
      let C := fun (v : V → F) x => (ρ x) • (c x).adjoint (v x);
      let adj := fun (v : V → F) x =>
        -(∑ j : Fin 4, ∑ i : Fin 4, δ j (δ i (A i j v)) x) -
          (∑ i : Fin 4, δ i (B i v) x) + C v x;
      let Q := fun (v : V → F) x => (ρ x)⁻¹ • adj v x;
      ∀ (f g : V → F) (df : Fin 4 → V → F),
        MemLp f 2 flat → MemLp g 2 flat → (∀ i, MemLp (df i) 2 flat) →
        (∀ (i : Fin 4) (v : V → F), Test (U \ AX) v →
          (∫ x : V, inner ℝ (df i x) (v x) ∂flat) =
            -(∫ x : V, inner ℝ (f x) (δ i v x) ∂flat)) →
        (∀ (v : V → F), Test (U \ AX) v →
          (∫ x : V, inner ℝ (f x) (Q v x) ∂phys) =
            ∫ x : V, inner ℝ (g x) (v x) ∂phys) →
        (∀ (i : Fin 4) (v : V → F), Test U v →
          (∫ x : V, inner ℝ (df i x) (v x) ∂flat) =
            -(∫ x : V, inner ℝ (f x) (δ i v x) ∂flat)) ∧
        ∀ (v : V → F), Test U v →
          Integrable (fun x : V => inner ℝ (f x) (Q v x)) phys ∧
          Integrable (fun x : V => inner ℝ (g x) (v x)) phys ∧
          (∫ x : V, inner ℝ (f x) (Q v x) ∂phys) =
            (∫ x : V,
              (∑ j : Fin 4, ∑ i : Fin 4, inner ℝ (df j x) (δ i (A i j v) x)) +
              (∑ i : Fin 4, inner ℝ (df i x) (B i v x)) +
              inner ℝ (f x) (C v x) ∂flat) ∧
          (∫ x : V, inner ℝ (f x) (Q v x) ∂phys) =
            ∫ x : V, inner ℝ (g x) (v x) ∂phys


run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"


open KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredWeakFirstJetsExtendAcrossTheActualDeletedAxis
open KnotHolonomy.Dots.Development.SingularAnalysis.DiagonalCutoff

private abbrev V4 := Model 4
private abbrev measureOn (U : Set V4) : Measure V4 := volume.restrict U
private abbrev axis : Set V4 := {x | ASDGeometry.normalProjection x = 0}
private abbrev direction (i : Fin 4) : V4 := EuclideanSpace.single i (1 : ℝ)
private abbrev supported {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set V4) (v : V4 → F) : Prop :=
  ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ U

private abbrev diff {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (v : V4 → F) (x : V4) : F := fderiv ℝ v x (direction i)

private abbrev applyField {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : V4 → F →L[ℝ] F) (v : V4 → F) (x : V4) : F := D x (v x)

private theorem apply_support {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : V4 → F →L[ℝ] F) (v : V4 → F) :
    tsupport (applyField D v) ⊆ tsupport v := by
  apply closure_minimal _ (isClosed_tsupport v)
  intro x hx
  apply subset_tsupport v
  by_contra h
  exact hx (by simp [applyField,Function.notMem_support.mp h])

private theorem apply_test {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set V4} (hU : IsOpen U) {D : V4 → F →L[ℝ] F}
    (hD : ContDiffOn ℝ ∞ D U) {v : V4 → F} (hv : supported U v) :
    supported U (applyField D v) := by
  refine ⟨?_, hv.2.1.of_isClosed_subset (isClosed_tsupport _) (apply_support D v),
    (apply_support D v).trans hv.2.2⟩
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact ((hD x hx).contDiffAt (hU.mem_nhds hx)).clm_apply (hv.1.contDiffAt)
  · have hz := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hv.2.2 h))
    apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
    filter_upwards [hz] with y hy
    change v y = 0 at hy
    simp [applyField,hy]

private theorem diff_support {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (v : V4 → F) : tsupport (diff i v) ⊆ tsupport v :=
  tsupport_fderiv_apply_subset ℝ (direction i)

private theorem diff_test {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set V4} {v : V4 → F} (hv : supported U v) (i : Fin 4) :
    supported U (diff i v) :=
  ⟨(hv.1.fderiv_right (by simp)).clm_apply contDiff_const,
    hv.2.1.fderiv_apply ℝ (direction i), (diff_support i v).trans hv.2.2⟩

private theorem sub_test {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set V4} {v w : V4 → F} (hv : supported U v) (hw : supported U w) :
    supported U (v - w) :=
  ⟨hv.1.sub hw.1, hv.2.1.sub hw.2.1, (tsupport_sub _ _).trans (union_subset hv.2.2 hw.2.2)⟩

private theorem test_mem {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U W : Set V4} {v : V4 → F} (h : supported W v) : MemLp v 2 (measureOn U) :=
  h.1.continuous.memLp_of_hasCompactSupport h.2.1

private theorem apply_tends_zero {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U K : Set V4} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {D : V4 → F →L[ℝ] F} (hD : ContDiffOn ℝ ∞ D U)
    (w : ℕ → V4 → F) (hw : ∀ n, supported K (w n))
    (ht : Tendsto (fun n => eLpNorm (w n) 2 (measureOn U)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (applyField D (w n)) 2 (measureOn U)) atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := ((hK.image_of_continuousOn (hD.continuousOn.mono hKU)).isBounded).subset_closedBall
    (0 : F →L[ℝ] F)
  let T := max M 0
  have hb (n : ℕ) (x : V4) : ‖applyField D (w n) x‖ ≤ T * ‖w n x‖ := by
    by_cases hx : x ∈ K
    · have h := hM ⟨x,hx,rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at h
      exact ((D x).le_opNorm (w n x)).trans
        (mul_le_mul_of_nonneg_right (h.trans (le_max_left _ _)) (norm_nonneg _))
    · have hz : w n x = 0 := Function.notMem_support.mp
        (fun hy => hx ((hw n).2.2 (subset_tsupport _ hy)))
      simp [applyField,hz]
  have hTop : Tendsto (fun n => ENNReal.ofReal T * eLpNorm (w n) 2 (measureOn U))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).tendsto 0).comp ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTop (fun _ => zero_le)
  intro n
  have hn : supported U (w n) := ⟨(hw n).1,(hw n).2.1,(hw n).2.2.trans hKU⟩
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (apply_test hU hD hn).1.continuous.aestronglyMeasurable (Eventually.of_forall (hb n)) 2

private theorem weighted_derivative_eq {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set V4} (hU : IsOpen U) {D : V4 → F →L[ℝ] F}
    (hD : ContDiffOn ℝ ∞ D U) {v : V4 → F} (hv : ContDiff ℝ ∞ v)
    (i : Fin 4) {x : V4} (hx : x ∈ U) :
    diff i (applyField D v) x =
      applyField D (diff i v) x + applyField (diff i D) v x := by
  have hDx := ((hD x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hvx := hv.differentiable (by simp) x
  change fderiv ℝ (fun y => D y (v y)) x (direction i) = _
  rw [fderiv_clm_apply hDx hvx]
  rfl

private theorem weighted_derivative_tends_zero {F : Type u}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U K : Set V4} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {D : V4 → F →L[ℝ] F} (hD : ContDiffOn ℝ ∞ D U)
    (w : ℕ → V4 → F) (hw : ∀ n, supported K (w n))
    (ht : Tendsto (fun n => eLpNorm (w n) 2 (measureOn U)) atTop (𝓝 0))
    (i : Fin 4)
    (hd : Tendsto (fun n => eLpNorm (diff i (w n)) 2 (measureOn U)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (diff i (applyField D (w n))) 2 (measureOn U)) atTop (𝓝 0) := by
  have hDD : ContDiffOn ℝ ∞ (diff i D) U :=
    (hD.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  have hp := apply_tends_zero hU hK hKU hD (fun n => diff i (w n))
    (fun n => diff_test (hw n) i) hd
  have hq := apply_tends_zero hU hK hKU hDD w hw ht
  have hR : Tendsto (fun n => eLpNorm (applyField D (diff i (w n))) 2 (measureOn U) +
      eLpNorm (applyField (diff i D) (w n)) 2 (measureOn U)) atTop (𝓝 0) := by
    simpa only [zero_add] using hp.add hq
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR (fun _ => zero_le)
  intro n
  have he : diff i (applyField D (w n)) =ᵐ[measureOn U]
      applyField D (diff i (w n)) + applyField (diff i D) (w n) := by
    filter_upwards [ae_restrict_mem hU.measurableSet (μ := (volume : Measure V4))] with x hx
    exact weighted_derivative_eq hU hD (hw n).1 i hx
  change eLpNorm (diff i (applyField D (w n))) 2 (measureOn U) ≤ _
  rw [eLpNorm_congr_ae he]
  exact eLpNorm_add_le (by norm_num)

run_cmd recordBoundary "LOCAL_COEFFICIENT_TESTS_AND_MEASURED_FIRST_JET_LIMITS"


private theorem inner_L2 {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μ : Measure V4} {f g : V4 → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => inner ℝ (f x) (g x)) μ ∧
      (∫ x, inner ℝ (f x) (g x) ∂μ) = inner ℝ (hf.toLp f) (hg.toLp g) := by
  have he : (fun x => inner ℝ ((hf.toLp f) x) ((hg.toLp g) x)) =ᵐ[μ]
      (fun x => inner ℝ (f x) (g x)) := by
    filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
    rw [hx,hy]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr he, ?_⟩
  rw [L2.inner_def]
  exact integral_congr_ae he.symm

private theorem inner_tends {F : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {μ : Measure V4} {f : V4 → F} (hf : MemLp f 2 μ)
    (g : ℕ → V4 → F) (hg : ∀ n, MemLp (g n) 2 μ) {g₀ : V4 → F} (h₀ : MemLp g₀ 2 μ)
    (ht : Tendsto (fun n => eLpNorm (g n - g₀) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, inner ℝ (f x) (g n x) ∂μ) atTop
      (𝓝 (∫ x, inner ℝ (f x) (g₀ x) ∂μ)) := by
  have hL : Tendsto (fun n => (hg n).toLp (g n)) atTop (𝓝 (h₀.toLp g₀)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hg g₀ h₀).mpr ht
  have hp : Continuous (fun z : Lp F 2 μ => inner ℝ (hf.toLp f) z) :=
    continuous_const.inner continuous_id
  rw [(inner_L2 hf h₀).2]
  exact ((hp.tendsto (h₀.toLp g₀)).comp hL).congr fun n => (inner_L2 hf (hg n)).2.symm

private theorem measure_pairing {U : Set V4} (hU : IsOpen U) {ρ : V4 → ℝ}
    (hρ : ContinuousOn ρ U) (hp : ∀ x ∈ U, 0 < ρ x) {a b : V4 → ℝ}
    (he : ∀ x ∈ U, ρ x * a x = b x) (hb : Integrable b (measureOn U)) :
    Integrable a ((measureOn U).withDensity (fun x => ENNReal.ofReal (ρ x))) ∧
      (∫ x, a x ∂(measureOn U).withDensity (fun x => ENNReal.ofReal (ρ x))) =
      ∫ x, b x ∂measureOn U := by
  have hm := (hρ.aemeasurable hU.measurableSet (μ := (volume : Measure V4))).ennreal_ofReal
  have hfin : ∀ᵐ x ∂measureOn U, ENNReal.ofReal (ρ x) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hAE : (fun x => (ENNReal.ofReal (ρ x)).toReal • a x) =ᵐ[measureOn U] b := by
    filter_upwards [ae_restrict_mem hU.measurableSet (μ := (volume : Measure V4))] with x hx
    rw [ENNReal.toReal_ofReal (hp x hx).le, smul_eq_mul]
    exact he x hx
  refine ⟨(integrable_withDensity_iff_integrable_smul₀' hm hfin).mpr (hb.congr hAE.symm), ?_⟩
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm hfin]
  exact integral_congr_ae hAE

private abbrev threeTerms (p : Fin 4 → Fin 4 → V4 → ℝ) (q : Fin 4 → V4 → ℝ)
    (r : V4 → ℝ) (x : V4) : ℝ :=
  (∑ j : Fin 4, ∑ i : Fin 4, p i j x) + (∑ i : Fin 4, q i x) + r x

private theorem integrate_three_terms (μ : Measure V4)
    (p : Fin 4 → Fin 4 → V4 → ℝ) (q : Fin 4 → V4 → ℝ) (r : V4 → ℝ)
    (hp : ∀ i j, Integrable (p i j) μ) (hq : ∀ i, Integrable (q i) μ) (hr : Integrable r μ) :
    Integrable (threeTerms p q r) μ ∧
      (∫ x, threeTerms p q r x ∂μ) =
        (∑ j : Fin 4, ∑ i : Fin 4, ∫ x, p i j x ∂μ) +
          (∑ i : Fin 4, ∫ x, q i x ∂μ) + ∫ x, r x ∂μ := by
  have hP (j : Fin 4) : Integrable (fun x => ∑ i : Fin 4, p i j x) μ :=
    integrable_finsetSum Finset.univ fun i _ => hp i j
  have hP' : Integrable (fun x => ∑ j : Fin 4, ∑ i : Fin 4, p i j x) μ :=
    integrable_finsetSum Finset.univ fun j _ => hP j
  have hQ : Integrable (fun x => ∑ i : Fin 4, q i x) μ :=
    integrable_finsetSum Finset.univ fun i _ => hq i
  have hPQ : Integrable (fun x => (∑ j : Fin 4, ∑ i : Fin 4, p i j x) + (∑ i : Fin 4, q i x)) μ :=
    hP'.add hQ
  refine ⟨hPQ.add hr, ?_⟩
  change (∫ x, ((∑ j : Fin 4, ∑ i : Fin 4, p i j x) + (∑ i : Fin 4, q i x)) + r x ∂μ) = _
  rw [integral_add hPQ hr, integral_add hP' hQ,
    integral_finsetSum _ (fun j _ => hP j), integral_finsetSum _ (fun i _ => hq i)]
  have hInner (j : Fin 4) : (∫ x, ∑ i : Fin 4, p i j x ∂μ) = ∑ i : Fin 4, ∫ x, p i j x ∂μ :=
    integral_finsetSum _ (fun i _ => hp i j)
  simp_rw [hInner]

private theorem adjoint_integral_as_first_order {F : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {U : Set V4} {f : V4 → F} {df : Fin 4 → V4 → F}
    (hf : MemLp f 2 (measureOn U)) (hdf : ∀ i, MemLp (df i) 2 (measureOn U))
    (hWeak : ∀ i v, supported U v →
      (∫ x, inner ℝ (df i x) (v x) ∂measureOn U) =
        -(∫ x, inner ℝ (f x) (diff i v x) ∂measureOn U))
    {A : Fin 4 → Fin 4 → V4 → F} {B : Fin 4 → V4 → F} {C : V4 → F}
    (hA : ∀ i j, supported U (A i j)) (hB : ∀ i, supported U (B i)) (hC : supported U C) :
    let k := fun x => -(∑ j : Fin 4, ∑ i : Fin 4, diff j (diff i (A i j)) x) -
      (∑ i : Fin 4, diff i (B i) x) + C x
    let p := fun i j x => inner ℝ (df j x) (diff i (A i j) x)
    let q := fun i x => inner ℝ (df i x) (B i x)
    let r := fun x => inner ℝ (f x) (C x)
    Integrable (fun x => inner ℝ (f x) (k x)) (measureOn U) ∧
      (∫ x, inner ℝ (f x) (k x) ∂measureOn U) = ∫ x, threeTerms p q r x ∂measureOn U := by
  dsimp only
  let p (i j : Fin 4) (x : V4) := -(inner ℝ (f x) (diff j (diff i (A i j)) x))
  let q (i : Fin 4) (x : V4) := -(inner ℝ (f x) (diff i (B i) x))
  let P (i j : Fin 4) (x : V4) := inner ℝ (df j x) (diff i (A i j) x)
  let Q (i : Fin 4) (x : V4) := inner ℝ (df i x) (B i x)
  let r (x : V4) := inner ℝ (f x) (C x)
  have hp (i j : Fin 4) : Integrable (p i j) (measureOn U) :=
    (inner_L2 hf (test_mem (diff_test (diff_test (hA i j) i) j))).1.neg
  have hq (i : Fin 4) : Integrable (q i) (measureOn U) :=
    (inner_L2 hf (test_mem (diff_test (hB i) i))).1.neg
  have hP (i j : Fin 4) : Integrable (P i j) (measureOn U) :=
    (inner_L2 (hdf j) (test_mem (diff_test (hA i j) i))).1
  have hQ (i : Fin 4) : Integrable (Q i) (measureOn U) :=
    (inner_L2 (hdf i) (test_mem (hB i))).1
  have hr : Integrable r (measureOn U) := (inner_L2 hf (test_mem hC)).1
  have hval := integrate_three_terms (measureOn U) p q r hp hq hr
  have hfirst := integrate_three_terms (measureOn U) P Q r hP hQ hr
  have he : (fun x => inner ℝ (f x)
      (-(∑ j : Fin 4, ∑ i : Fin 4, diff j (diff i (A i j)) x) -
        (∑ i : Fin 4, diff i (B i) x) + C x)) = threeTerms p q r := by
    funext x
    simp only [threeTerms, inner_add_right, inner_neg_right, inner_sum,
      p, q, r, Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [he]
  refine ⟨hval.1, ?_⟩
  change (∫ x, threeTerms p q r x ∂measureOn U) = (∫ x, threeTerms P Q r x ∂measureOn U)
  rw [hval.2, hfirst.2]
  have ep (i j : Fin 4) : (∫ x, p i j x ∂measureOn U) = ∫ x, P i j x ∂measureOn U := by
    dsimp only [p,P]
    rw [integral_neg]
    exact (hWeak j _ (diff_test (hA i j) i)).symm
  have eq (i : Fin 4) : (∫ x, q i x ∂measureOn U) = ∫ x, Q i x ∂measureOn U := by
    dsimp only [q,Q]
    rw [integral_neg]
    exact (hWeak i _ (hB i)).symm
  simp only [ep, eq]

run_cmd recordBoundary "SAME_DENSITY_AND_GENUINE_FIRST_ORDER_PAIRING"


private theorem field_apply_sub {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : V4 → F →L[ℝ] F) (v w : V4 → F) :
    applyField D (v - w) = applyField D v - applyField D w := by
  funext x
  exact (D x).map_sub (v x) (w x)

private theorem chart_diff_sub {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v w : V4 → F} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (i : Fin 4) :
    diff i (v - w) = diff i v - diff i w := by
  funext x
  change fderiv ℝ (v - w) x (direction i) = _
  rw [fderiv_sub (hv.differentiable (by simp) x) (hw.differentiable (by simp) x)]
  rfl

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_actual_density_weighted_formal_adjoint_accepts_full_axis_tests : literalOriginalJudgment.{u} := by

  unfold literalOriginalJudgment
  dsimp only
  intro F _ _ _ U hU ρ a b c hρ hPos ha hb hc f g df hf hg hdf hWeak hAway
  let μ : Measure V4 := measureOn U
  let phys : Measure V4 := μ.withDensity fun x => ENNReal.ofReal (ρ x)
  let χ (n : ℕ) (x : V4) := planeCutoff ((n : ℝ) + 1) (ASDGeometry.normalProjection x)
  let cut (n : ℕ) (v : V4 → F) (x : V4) := χ n x • v x
  let R (x : V4) : F →L[ℝ] F := ρ x • ContinuousLinearMap.id ℝ F
  let A (i j : Fin 4) (x : V4) : F →L[ℝ] F :=
    (ρ x * a i j x) • ContinuousLinearMap.id ℝ F
  let B (i : Fin 4) (x : V4) : F →L[ℝ] F := ρ x • (b i x).adjoint
  let C (x : V4) : F →L[ℝ] F := ρ x • (c x).adjoint
  let adjointOp (v : V4 → F) (x : V4) :=
    -(∑ j : Fin 4, ∑ i : Fin 4, diff j (diff i (applyField (A i j) v)) x) -
      (∑ i : Fin 4, diff i (applyField (B i) v) x) + applyField C v x
  let Q (v : V4 → F) (x : V4) := (ρ x)⁻¹ • adjointOp v x
  let p (v : V4 → F) (i j : Fin 4) (x : V4) := inner ℝ (df j x) (diff i (applyField (A i j) v) x)
  let q (v : V4 → F) (i : Fin 4) (x : V4) := inner ℝ (df i x) (applyField (B i) v x)
  let r (v : V4 → F) (x : V4) := inner ℝ (f x) (applyField C v x)
  let first (v : V4 → F) := ∫ x, threeTerms (p v) (q v) (r v) x ∂μ
  let rhs (v : V4 → F) := ∫ x, inner ℝ (g x) (applyField R v x) ∂μ
  let adjCLM : (F →L[ℝ] F) →L[ℝ] (F →L[ℝ] F) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := F) (F := F)).toContinuousLinearEquiv.toContinuousLinearMap
  have hR : ContDiffOn ℝ ∞ R U := hρ.smul contDiffOn_const
  have hA (i j : Fin 4) : ContDiffOn ℝ ∞ (A i j) U := (hρ.mul (ha i j)).smul contDiffOn_const
  have hB (i : Fin 4) : ContDiffOn ℝ ∞ (B i) U :=
    hρ.smul (adjCLM.contDiff.comp_contDiffOn (hb i))
  have hC : ContDiffOn ℝ ∞ C U := hρ.smul (adjCLM.contDiff.comp_contDiffOn hc)
  have hBase := (the_actual_deleted_axis_does_not_change_the_measured_weak_first_chart_jets.{u}).2 F U hU
  have hFull (i : Fin 4) (v : V4 → F) (hv : supported U v) :
      (∫ x, inner ℝ (df i x) (v x) ∂μ) = -(∫ x, inner ℝ (f x) (diff i v x) ∂μ) :=
    (hBase.2 f df hf hdf hWeak i v hv).2.2
  have hInfo (v : V4 → F) (hv : supported U v) :
      Integrable (fun x => inner ℝ (f x) (Q v x)) phys ∧
      Integrable (fun x => inner ℝ (g x) (v x)) phys ∧
      (∫ x, inner ℝ (f x) (Q v x) ∂phys) = first v ∧
      (∫ x, inner ℝ (g x) (v x) ∂phys) = rhs v := by
    have hT := adjoint_integral_as_first_order hf hdf hFull
      (fun i j => apply_test hU (hA i j) hv) (fun i => apply_test hU (hB i) hv) (apply_test hU hC hv)
    have hLeft : Integrable (fun x => inner ℝ (f x) (adjointOp v x)) μ ∧
        (∫ x, inner ℝ (f x) (adjointOp v x) ∂μ) = first v := hT
    have hL := measure_pairing hU hρ.continuousOn hPos
      (a := fun x => inner ℝ (f x) (Q v x)) (b := fun x => inner ℝ (f x) (adjointOp v x))
      (fun x hx => by
        change ρ x * inner ℝ (f x) ((ρ x)⁻¹ • adjointOp v x) = _
        rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ (hPos x hx).ne', one_mul])
      hLeft.1
    have hRight := inner_L2 hg (test_mem (apply_test hU hR hv))
    have hG := measure_pairing hU hρ.continuousOn hPos
      (a := fun x => inner ℝ (g x) (v x)) (b := fun x => inner ℝ (g x) (applyField R v x))
      (fun x _ => (real_inner_smul_right (g x) (v x) (ρ x)).symm) hRight.1
    exact ⟨hL.1,hG.1,hL.2.trans hLeft.2,hG.2⟩
  refine ⟨fun i v hv => hFull i v hv, ?_⟩
  intro v hv'
  have hv : supported U v := hv'
  obtain ⟨hCut,hValue,hDiff⟩ := hBase.1 v hv
  let K := tsupport v
  let w (n : ℕ) := cut n v
  let e (n : ℕ) := w n - v
  have hwK (n : ℕ) : supported K (w n) := by
    have hwn : supported (U \ axis) (w n) := hCut n
    refine ⟨hwn.1,hwn.2.1,?_⟩
    exact apply_support (fun x => χ n x • ContinuousLinearMap.id ℝ F) v
  have hw (n : ℕ) : supported U (w n) :=
    ⟨(hwK n).1, (hwK n).2.1, (hwK n).2.2.trans hv.2.2⟩
  have hE (n : ℕ) : supported K (e n) := sub_test (hwK n) ⟨hv.1,hv.2.1,Subset.rfl⟩
  have hE0 : Tendsto (fun n => eLpNorm (e n) 2 μ) atTop (𝓝 0) := hValue
  have hE1 (i : Fin 4) : Tendsto (fun n => eLpNorm (diff i (e n)) 2 μ) atTop (𝓝 0) := by
    have ht : Tendsto (fun n => eLpNorm (diff i (w n) - diff i v) 2 μ) atTop (𝓝 0) := hDiff i
    exact ht.congr fun n => congrArg (fun s => eLpNorm s 2 μ) (chart_diff_sub (hw n).1 hv.1 i).symm
  have hApply (D : V4 → F →L[ℝ] F) (hD : ContDiffOn ℝ ∞ D U) :
      Tendsto (fun n => eLpNorm (applyField D (w n) - applyField D v) 2 μ) atTop (𝓝 0) := by
    have ht := apply_tends_zero hU hv.2.1 hv.2.2 hD e hE hE0
    exact ht.congr fun n => congrArg (fun s => eLpNorm s 2 μ) (field_apply_sub D (w n) v)
  have hDA (i j : Fin 4) :
      Tendsto (fun n => eLpNorm (diff i (applyField (A i j) (w n)) - diff i (applyField (A i j) v)) 2 μ)
        atTop (𝓝 0) := by
    have ht := weighted_derivative_tends_zero hU hv.2.1 hv.2.2 (hA i j) e hE hE0 i (hE1 i)
    apply ht.congr
    intro n
    apply congrArg (fun s => eLpNorm s 2 μ)
    change diff i (applyField (A i j) (w n - v)) = _
    rw [field_apply_sub]
    exact chart_diff_sub (apply_test hU (hA i j) (hw n)).1 (apply_test hU (hA i j) hv).1 i
  have hNormP (i j : Fin 4) (t : V4 → F) (ht : supported U t) :
      MemLp (diff i (applyField (A i j) t)) 2 μ :=
    test_mem (diff_test (apply_test hU (hA i j) ht) i)
  have hNormB (i : Fin 4) (t : V4 → F) (ht : supported U t) : MemLp (applyField (B i) t) 2 μ :=
    test_mem (apply_test hU (hB i) ht)
  have hNormC (t : V4 → F) (ht : supported U t) : MemLp (applyField C t) 2 μ :=
    test_mem (apply_test hU hC ht)
  have hP (i j : Fin 4) : Tendsto (fun n => ∫ x, p (w n) i j x ∂μ) atTop (𝓝 (∫ x, p v i j x ∂μ)) :=
    inner_tends (hdf j) _ (fun n => hNormP i j _ (hw n)) (hNormP i j v hv) (hDA i j)
  have hQ (i : Fin 4) : Tendsto (fun n => ∫ x, q (w n) i x ∂μ) atTop (𝓝 (∫ x, q v i x ∂μ)) :=
    inner_tends (hdf i) _ (fun n => hNormB i _ (hw n)) (hNormB i v hv) (hApply (B i) (hB i))
  have hZ : Tendsto (fun n => ∫ x, r (w n) x ∂μ) atTop (𝓝 (∫ x, r v x ∂μ)) :=
    inner_tends hf _ (fun n => hNormC _ (hw n)) (hNormC v hv) (hApply C hC)
  have hRV : Tendsto (fun n => rhs (w n)) atTop (𝓝 (rhs v)) :=
    inner_tends hg _ (fun n => test_mem (apply_test hU hR (hw n))) (test_mem (apply_test hU hR hv))
      (hApply R hR)
  have hFirstForm (t : V4 → F) (ht : supported U t) :
      first t = (∑ j : Fin 4, ∑ i : Fin 4, ∫ x, p t i j x ∂μ) +
        (∑ i : Fin 4, ∫ x, q t i x ∂μ) + ∫ x, r t x ∂μ :=
    (integrate_three_terms μ (p t) (q t) (r t)
      (fun i j => (inner_L2 (hdf j) (hNormP i j t ht)).1)
      (fun i => (inner_L2 (hdf i) (hNormB i t ht)).1) (inner_L2 hf (hNormC t ht)).1).2
  have hFirst : Tendsto (fun n => first (w n)) atTop (𝓝 (first v)) := by
    rw [hFirstForm v hv]
    have h1 := tendsto_finsetSum Finset.univ
      (fun (j : Fin 4) _ => tendsto_finsetSum Finset.univ (fun (i : Fin 4) _ => hP i j))
    have h2 := tendsto_finsetSum Finset.univ (fun (i : Fin 4) _ => hQ i)
    exact ((h1.add h2).add hZ).congr fun n => (hFirstForm (w n) (hw n)).symm
  have he (n : ℕ) : first (w n) = rhs (w n) :=
    ((hInfo (w n) (hw n)).2.2.1.symm.trans (hAway (w n) (hCut n))).trans (hInfo (w n) (hw n)).2.2.2
  have hAll : first v = rhs v := tendsto_nhds_unique hFirst (hRV.congr fun n => (he n).symm)
  obtain ⟨hL,hG,heL,heG⟩ := hInfo v hv
  exact ⟨hL,hG,heL,heL.trans (hAll.trans heG.symm)⟩

run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_actual_density_weighted_formal_adjoint_accepts_full_axis_tests

end KnotHolonomy.ProofExecution20261113.OriginalASDDensityWeightedWeakAdjointExtendsAcrossItsActualAxis
