import KnotHolonomy.ProofExecution20261113.OriginalScalarDerivativesAreBoundedInEveryMetricFrameOnCompacts
import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedSourceUsesItsActualFrames
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology Manifold ContDiff BigOperators InnerProductSpace Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 500000

namespace KnotHolonomy.ProofExecution20261113.OriginalARegularScalarProbePassesToOneActualSquareIntegrableLimit

universe u

section Chart

variable {P : Type u} [TopologicalSpace P] [ChartedSpace (Model 4) P]

/- A scalar on the chart is extended by zero before taking its manifold
derivative.  Only the scalar needs to be smooth, not the selected frame. -/
private def pullScalar (p : P) (ψ : Model 4 → ℝ) (q : P) : ℝ :=
  let c := extChartAt (𝓡 4) p
  if q ∈ c.source then ψ (c q) else 0

private theorem source_germ (p : P) (ψ : Model 4 → ℝ)
    (q : P) (hq : q ∈ (extChartAt (𝓡 4) p).source) :
    pullScalar p ψ =ᶠ[𝓝 q] ψ ∘ (extChartAt (𝓡 4) p) := by
  filter_upwards [(isOpen_extChartAt_source (I := 𝓡 4) p).mem_nhds hq] with w hw
  simp only [pullScalar, ite_eq_left hw, Function.comp_apply]

private theorem preimage_in_compact (p q : P) {K : Set (Model 4)}
    (hq : q ∈ (extChartAt (𝓡 4) p).source)
    (hK : (extChartAt (𝓡 4) p) q ∈ K) :
    q ∈ (extChartAt (𝓡 4) p).symm '' K :=
  ⟨_, hK, (extChartAt (𝓡 4) p).left_inv hq⟩

private theorem zero_germ [T2Space P] (p : P) (ψ : Model 4 → ℝ)
    {K : Set (Model 4)} (hψ : tsupport ψ ⊆ K)
    (hC : IsCompact ((extChartAt (𝓡 4) p).symm '' K))
    (q : P) (hq : q ∉ (extChartAt (𝓡 4) p).symm '' K) :
    pullScalar p ψ =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
  let c := extChartAt (𝓡 4) p
  filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hq] with w hw
  change (if w ∈ c.source then ψ (c w) else 0) = 0
  split_ifs with h
  · by_contra hn
    have hs : c w ∈ support ψ := hn
    exact hw (preimage_in_compact p w h (hψ (subset_tsupport ψ hs)))
  · rfl

variable [IsManifold (𝓡 4) ∞ P]

private theorem smooth_pullScalar [T2Space P] (p : P) (ψ : Model 4 → ℝ)
    (hd : ContDiff ℝ ∞ ψ) {K : Set (Model 4)} (hψ : tsupport ψ ⊆ K)
    (hC : IsCompact ((extChartAt (𝓡 4) p).symm '' K))
    (hsub : (extChartAt (𝓡 4) p).symm '' K ⊆ (extChartAt (𝓡 4) p).source) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (pullScalar p ψ) := by
  intro q
  by_cases hq : q ∈ (extChartAt (𝓡 4) p).symm '' K
  · have hs := hsub hq
    have hc : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (extChartAt (𝓡 4) p) q :=
      contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hs)
    have hψ' : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ := hd.contMDiff
    exact ((hψ' _).comp q hc).congr_of_eventuallyEq (source_germ p ψ q hs)
  · exact contMDiffAt_const.congr_of_eventuallyEq (zero_germ p ψ hψ hC q hq)

private theorem chart_derivative (p : P) (ψ : Model 4 → ℝ)
    (hd : ContDiff ℝ ∞ ψ) (q : P) (hq : q ∈ (extChartAt (𝓡 4) p).source)
    (v : TangentSpace (𝓡 4) q) :
    mvfderiv (𝓡 4) (pullScalar p ψ) q v =
      fderiv ℝ ψ ((extChartAt (𝓡 4) p) q)
        (mfderiv (𝓡 4) (𝓡 4) (extChartAt (𝓡 4) p) q v) := by
  let c := extChartAt (𝓡 4) p
  have hc : MDifferentiableAt (𝓡 4) (𝓡 4) c q :=
    mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using hq)
  have hψ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) ψ (c q) :=
    (hd.differentiable (by simp) _).mdifferentiableAt
  have hg := (source_germ p ψ q hq).mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ, ℝ))
  have he : mvfderiv (𝓡 4) (pullScalar p ψ) q v =
      mvfderiv (𝓡 4) (ψ ∘ c) q v :=
    congrArg (fun L : TangentSpace (𝓡 4) q →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) (pullScalar p ψ q) => L v) hg
  rw [he, mvfderiv_comp_apply q hψ hc, mvfderiv_eq_fderiv]
  rfl

private theorem four_entries (x : EuclideanSpace ℝ (Fin 4)) (b : ℝ)
    (hb : 0 ≤ b) (h : ∀ i, |x i| ≤ b) :
    ‖x‖ ≤ 2 * b := by
  have hs : ‖x‖ ^ 2 ≤ (2 * b) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _i : Fin 4, b ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [← sq_abs (x i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i) _
      _ = (2 * b) ^ 2 := by simp; ring
  exact le_of_sq_le_sq hs (mul_nonneg (by norm_num) hb)

private def chartProbe (g : SmoothMetric (n := 4) P) (p : P)
    (ψ : Model 4 → ℝ) (q : P) : EuclideanSpace ℝ (Fin 4) :=
  let c := extChartAt (𝓡 4) p
  let j : TangentSpace (𝓡 4) q →L[ℝ] Model 4 := mfderiv (𝓡 4) (𝓡 4) c q
  if q ∈ c.source then
    WithLp.toLp 2 (fun i => fderiv ℝ ψ (c q) (j (CovariantSobolev.metricFrame g q i)))
  else 0

private theorem chartProbe_support (g : SmoothMetric (n := 4) P) (p : P)
    (ψ : Model 4 → ℝ) {K : Set (Model 4)} (hψ : tsupport ψ ⊆ K) :
    support (chartProbe g p ψ) ⊆ (extChartAt (𝓡 4) p).symm '' K := by
  let c := extChartAt (𝓡 4) p
  intro q hq
  by_contra hout
  apply hq
  by_cases hs : q ∈ c.source
  · have hn : c q ∉ tsupport ψ :=
      fun h => hout (preimage_in_compact p q hs (hψ h))
    have hz : fderiv ℝ ψ (c q) = 0 := fderiv_of_notMem_tsupport ℝ hn
    unfold chartProbe
    dsimp only
    rw [ite_eq_left hs]
    apply PiLp.ext
    intro i
    change fderiv ℝ ψ (c q) _ = 0
    rw [hz, _root_.zero_apply]
  · unfold chartProbe
    dsimp only
    exact ite_eq_right hs

private theorem chartProbe_bound [T2Space P] (g : SmoothMetric (n := 4) P) (p : P)
    (ψ : Model 4 → ℝ) (hd : ContDiff ℝ ∞ ψ)
    {K : Set (Model 4)} (hψ : tsupport ψ ⊆ K)
    (hC : IsCompact ((extChartAt (𝓡 4) p).symm '' K))
    (hsub : (extChartAt (𝓡 4) p).symm '' K ⊆ (extChartAt (𝓡 4) p).source) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q, ‖chartProbe g p ψ q‖ ≤ B := by
  let C := (extChartAt (𝓡 4) p).symm '' K
  have hf := smooth_pullScalar p ψ hd hψ hC hsub
  obtain ⟨b, hb, hbq⟩ :=
    OriginalScalarDerivativesAreBoundedInEveryMetricFrameOnCompacts.smooth_scalar_first_derivatives_are_bounded_in_every_actual_metric_frame_on_compacts
      g (pullScalar p ψ) hf C hC
  have hB : 0 ≤ 2 * b := mul_nonneg (by norm_num) hb
  refine ⟨2 * b, hB, ?_⟩
  intro q
  by_cases hq : q ∈ C
  · apply four_entries _ b hb
    intro i
    have hs := hsub hq
    have hi := hbq q hq i
    rw [chart_derivative p ψ hd q hs] at hi
    unfold chartProbe
    dsimp only
    rw [ite_eq_left hs]
    exact hi
  · have hz : chartProbe g p ψ q = 0 := by
      by_contra hn
      exact hq (chartProbe_support g p ψ hψ hn)
    rwa [hz, norm_zero]

end Chart

section Pair

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/- Each known pairing is measurable.  Passing along an almost everywhere
convergent subsequence recovers precisely the missing limit pairing. -/
private theorem measurable_limit_pair (D : Ω → V) (Y : ℕ → Lp V 2 μ)
    (y : Lp V 2 μ) (hy : Tendsto Y atTop (𝓝 y))
    (hY : ∀ n, Integrable (fun q => ⟪D q, Y n q⟫_ℝ) μ) :
    AEStronglyMeasurable (fun q => ⟪D q, y q⟫_ℝ) μ := by
  obtain ⟨φ, _, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hy).exists_seq_tendsto_ae
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n q => ⟪D q, Y (φ n) q⟫_ℝ)
    (fun n => (hY (φ n)).aestronglyMeasurable) ?_
  filter_upwards [hφ] with q hq
  exact tendsto_const_nhds.inner hq

/- Apply Cauchy-Schwarz in the scalar L² space.  Its two factors are the
indicator bound and the norm of the error, both genuinely measurable. -/
omit [InnerProductSpace ℝ V] in
private theorem majorant_integral {w : Ω → ℝ} (hw : MemLp w 2 μ) (x : Lp V 2 μ) :
    (∫ q, w q * ‖x q‖ ∂μ) ≤ ‖hw.toLp w‖ * ‖x‖ := by
  let hX := (Lp.memLp x).norm
  let X := hX.toLp (fun q => ‖x q‖)
  have hnorm : ‖X‖ = ‖x‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable x), ← Lp.norm_def]
  have he : (∫ q, w q * ‖x q‖ ∂μ) = ⟪hw.toLp w, X⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hw.coeFn_toLp, hX.coeFn_toLp] with q h₁ h₂
    change X q = ‖x q‖ at h₂
    change w q * ‖x q‖ = ⟪hw.toLp w q, X q⟫_ℝ
    rw [h₁, h₂, Real.inner_apply]
  calc
    _ = ⟪hw.toLp w, X⟫_ℝ := he
    _ ≤ |⟪hw.toLp w, X⟫_ℝ| := le_abs_self _
    _ ≤ ‖hw.toLp w‖ * ‖X‖ := abs_real_inner_le_norm _ _
    _ = _ := by rw [hnorm]

omit [MeasurableSpace Ω] in
private theorem pair_dominated (D : Ω → V) {w : Ω → ℝ}
    (hD : ∀ q, ‖D q‖ ≤ w q) (q : Ω) (x : V) :
    ‖⟪D q, x⟫_ℝ‖ ≤ w q * ‖x‖ := by
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hD q) (norm_nonneg _))

private theorem integrable_limit_pair (D : Ω → V) {w : Ω → ℝ}
    (hw : MemLp w 2 μ) (hD : ∀ q, ‖D q‖ ≤ w q)
    (Y : ℕ → Lp V 2 μ) (y : Lp V 2 μ) (hy : Tendsto Y atTop (𝓝 y))
    (hY : ∀ n, Integrable (fun q => ⟪D q, Y n q⟫_ℝ) μ) :
    Integrable (fun q => ⟪D q, y q⟫_ℝ) μ := by
  have hb : Integrable (fun q => w q * ‖y q‖) μ :=
    hw.integrable_mul (Lp.memLp y).norm
  apply hb.mono' (measurable_limit_pair D Y y hy hY)
  exact Eventually.of_forall fun q => pair_dominated D hD q (y q)

private theorem pair_error (D : Ω → V) {w : Ω → ℝ}
    (hw : MemLp w 2 μ) (hD : ∀ q, ‖D q‖ ≤ w q) (x y : Lp V 2 μ)
    (hx : Integrable (fun q => ⟪D q, x q⟫_ℝ) μ)
    (hy : Integrable (fun q => ⟪D q, y q⟫_ℝ) μ) :
    ‖(∫ q, ⟪D q, x q⟫_ℝ ∂μ) - (∫ q, ⟪D q, y q⟫_ℝ ∂μ)‖ ≤
      ‖hw.toLp w‖ * ‖x - y‖ := by
  have hb : Integrable (fun q => w q * ‖(x - y) q‖) μ :=
    hw.integrable_mul (Lp.memLp (x - y)).norm
  rw [← integral_sub hx hy]
  refine le_trans (norm_integral_le_of_norm_le hb ?_) (majorant_integral hw (x - y))
  filter_upwards [Lp.coeFn_sub x y] with q hq
  change (x - y) q = x q - y q at hq
  rw [hq, ← inner_sub_right]
  exact pair_dominated D hD q (x q - y q)

private theorem pass_pair (D : Ω → V) {C : Set Ω}
    (hC : MeasurableSet C) (hμ : μ C < (⊤ : ENNReal)) (hs : support D ⊆ C)
    {B : ℝ} (hb : ∀ q, ‖D q‖ ≤ B)
    (Y : ℕ → Lp V 2 μ) (y : Lp V 2 μ) (hy : Tendsto Y atTop (𝓝 y))
    (hY : ∀ n, Integrable (fun q => ⟪D q, Y n q⟫_ℝ) μ ∧
      (∫ q, ⟪D q, Y n q⟫_ℝ ∂μ) = 0) :
    Integrable (fun q => ⟪D q, y q⟫_ℝ) μ ∧ (∫ q, ⟪D q, y q⟫_ℝ ∂μ) = 0 := by
  let w := C.indicator (fun _ => B)
  have hw : MemLp w 2 μ := memLp_indicator_const 2 hC B (Or.inr hμ.ne)
  have hD (q : Ω) : ‖D q‖ ≤ w q := by
    by_cases hq : q ∈ C
    · simpa only [w, Set.indicator_of_mem hq] using hb q
    · have hz : D q = 0 := by
        by_contra hn
        exact hq (hs hn)
      simp only [w, Set.indicator_of_notMem hq, hz, norm_zero, le_refl]
  have hi := integrable_limit_pair D hw hD Y y hy (fun n => (hY n).1)
  refine ⟨hi, norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))⟩
  have ht : Tendsto (fun n => ‖hw.toLp w‖ * ‖y - Y n‖) atTop (𝓝 0) := by
    have hd : Tendsto (fun n => y - Y n) atTop (𝓝 (y - y)) :=
      tendsto_const_nhds.sub hy
    simpa only [sub_self, norm_zero, mul_zero] using
      (tendsto_const_nhds (x := ‖hw.toLp w‖)).mul hd.norm
  apply ge_of_tendsto ht
  refine Eventually.of_forall fun n => ?_
  have h := pair_error D hw hD y (Y n) hi (hY n).1
  rwa [(hY n).2, sub_zero] at h

end Pair

theorem a_regular_scalar_probe_passes_to_one_actual_square_integrable_limit :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let V₁ := EuclideanSpace ℝ (Fin 4);
  let H₁ := Lp V₁ 2 μ;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
      fun q => mfderiv (𝓡 4) (𝓡 4) c q;
    ∀ K : Set (Model 4), IsCompact K → K ⊆ c.target →
      let C := c.symm '' K;
      IsCompact C → C ⊆ c.source → μ C < (⊤ : ENNReal) →
      ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ K →
        let Dψ := fun q : P => if q ∈ c.source then
          (WithLp.toLp 2 (fun i : Fin 4 => fderiv ℝ ψ (c q) (j q (e q i))) : V₁) else 0;
        ∃ B : ℝ, 0 ≤ B ∧ support Dψ ⊆ C ∧ (∀ q, ‖Dψ q‖ ≤ B) ∧
          ∀ (Y : ℕ → H₁) (y : H₁), Tendsto Y atTop (𝓝 y) →
            (∀ n, Integrable (fun q => ⟪Dψ q, Y n q⟫_ℝ) μ ∧
              (∫ q, ⟪Dψ q, Y n q⟫_ℝ ∂μ) = 0) →
            Integrable (fun q => ⟪Dψ q, y q⟫_ℝ) μ ∧ (∫ q, ⟪Dψ q, y q⟫_ℝ ∂μ) = 0 := by
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro g μ V₁ H₁ e _hS _hFrames p c j K₀ _hK _hKt C hC hCs hμ ψ hd _hc hs Dψ
  have hsupp : support Dψ ⊆ C := chartProbe_support g p ψ hs
  obtain ⟨B, hb, hB⟩ := chartProbe_bound g p ψ hd hs hC hCs
  refine ⟨B, hb, hsupp, hB, ?_⟩
  exact pass_pair Dψ hC.isClosed.measurableSet hμ hsupp hB

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let V₁ := EuclideanSpace ℝ (Fin 4);
  let H₁ := Lp V₁ 2 μ;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
      fun q => mfderiv (𝓡 4) (𝓡 4) c q;
    ∀ K : Set (Model 4), IsCompact K → K ⊆ c.target →
      let C := c.symm '' K;
      IsCompact C → C ⊆ c.source → μ C < (⊤ : ENNReal) →
      ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ K →
        let Dψ := fun q : P => if q ∈ c.source then
          (WithLp.toLp 2 (fun i : Fin 4 => fderiv ℝ ψ (c q) (j q (e q i))) : V₁) else 0;
        ∃ B : ℝ, 0 ≤ B ∧ support Dψ ⊆ C ∧ (∀ q, ‖Dψ q‖ ≤ B) ∧
          ∀ (Y : ℕ → H₁) (y : H₁), Tendsto Y atTop (𝓝 y) →
            (∀ n, Integrable (fun q => ⟪Dψ q, Y n q⟫_ℝ) μ ∧
              (∫ q, ⟪Dψ q, Y n q⟫_ℝ ∂μ) = 0) →
            Integrable (fun q => ⟪Dψ q, y q⟫_ℝ) μ ∧ (∫ q, ⟪Dψ q, y q⟫_ℝ ∂μ) = 0 := a_regular_scalar_probe_passes_to_one_actual_square_integrable_limit.{u}

end KnotHolonomy.ProofExecution20261113.OriginalARegularScalarProbePassesToOneActualSquareIntegrableLimit
