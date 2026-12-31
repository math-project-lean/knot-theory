import KnotHolonomy.ProofExecution20261113.S4SameSpectralDuhamelAndKernelUniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.LinearAlgebra.LinearPMap

noncomputable section
open MeasureTheory Set Filter Function KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped Topology InnerProductSpace NNReal ENNReal Interval
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4ActualProjectedColumnSpectralDuhamel

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B677:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_da58e80f1cb1_B677_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B677" then
    IO.FS.withFile "B677_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

universe a c

section
variable {X : Type a} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
variable {V : Type c} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

private abbrev positiveBand := Ioc (0 : ℝ) 1

private abbrev jointKernel (K : ℝ → X × X → V →L[ℂ] V) : Prop :=
  ContinuousOn (fun p : ℝ × (X × X) => K p.1 p.2) (positiveBand ×ˢ univ)

private abbrev testedKernel (e : C(X,V)) (q : X → V) (K : ℝ → X × X → V →L[ℂ] V)
    (t : ℝ) (p : X × X) : ℂ :=
  ⟪e p.1, K t p (q p.2)⟫_ℂ

omit [CompleteSpace V] in
private theorem actual_coordinate_eq_integral
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type v} (b : HilbertBasis ι ℂ H) (μ : Measure X) [IsFiniteMeasure μ]
    (J : H →ₗᵢ[ℂ] Lp V 2 μ) (i : ι) (e g : C(X,V)) (h : H)
    (he : ContinuousMap.toLp 2 μ ℂ e = J (b i))
    (hg : ContinuousMap.toLp 2 μ ℂ g = J h) :
    b.repr h i = ∫ x, ⟪e x, g x⟫_ℂ ∂μ := by
  rw [b.repr_apply_apply, ← J.inner_map_map, ← he, ← hg, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := (2 : ℝ≥0∞)) μ e,
    ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := (2 : ℝ≥0∞)) μ g] with x hex hgx
  rw [hex, hgx]

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [CompleteSpace V] in
private theorem kernel_bound_on_compact_time
    {K : ℝ → X × X → V →L[ℂ] V} (hK : jointKernel K) {a b : ℝ}
    (ha : 0 < a) (hb : b ≤ 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc a b, ∀ p : X × X, ‖K s p‖ ≤ M := by
  have hsub : Icc a b ×ˢ (univ : Set (X × X)) ⊆ positiveBand ×ˢ univ :=
    fun _ hx => ⟨⟨ha.trans_le hx.1.1, hx.1.2.trans hb⟩, hx.2⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn (hK.mono hsub)
  exact ⟨max 0 M, le_max_left _ _, fun s hs p => (hM (s,p) ⟨hs, mem_univ _⟩).trans (le_max_right _ _)⟩

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [InnerProductSpace ℂ V] [CompleteSpace V] in
private theorem test_section_bound (e : C(X,V)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : X, ‖e x‖ ≤ M := by
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn e.continuous.continuousOn
  exact ⟨max 0 M, le_max_left _ _, fun x => (hM x (mem_univ _)).trans (le_max_right _ _)⟩

omit [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [CompleteSpace V] in
private theorem norm_testedKernel_le
    (e : C(X,V)) (q : X → V) (K : ℝ → X × X → V →L[ℂ] V)
    (t : ℝ) (p : X × X) {A M : ℝ} (hA : ‖e p.1‖ ≤ A) (hM : ‖K t p‖ ≤ M)
    (hA0 : 0 ≤ A) : ‖testedKernel e q K t p‖ ≤ A * (M * ‖q p.2‖) := by
  have hk := ((K t p).le_opNorm (q p.2)).trans
    (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
  exact (norm_inner_le_norm (𝕜 := ℂ) (e p.1) (K t p (q p.2))).trans <|
    (mul_le_mul_of_nonneg_right hA (norm_nonneg _)).trans <|
      mul_le_mul_of_nonneg_left hk hA0

omit [CompleteSpace V] in
private theorem testedKernel_integrable
    (μ : Measure X) [IsFiniteMeasure μ] (e : C(X,V))
    {q : X → V} (hq : Integrable q μ)
    {K : ℝ → X × X → V →L[ℂ] V} (hK : jointKernel K)
    {t : ℝ} (ht : t ∈ positiveBand) : Integrable (testedKernel e q K t) (μ.prod μ) := by
  have hc : Continuous (fun p : X × X => K t p) :=
    continuousOn_univ.mp (hK.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun p _ => ⟨ht, mem_univ p⟩))
  have hqP : Integrable (fun p : X × X => q p.2) (μ.prod μ) := hq.comp_snd μ
  have hEval : Continuous (fun z : (V →L[ℂ] V) × V => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have hcA : AEStronglyMeasurable (fun p : X × X => K t p) (μ.prod μ) := hc.aestronglyMeasurable
  have hmK : AEStronglyMeasurable (fun p : X × X => K t p (q p.2)) (μ.prod μ) :=
    hEval.comp_aestronglyMeasurable (hcA.prodMk hqP.aestronglyMeasurable)
  have hme : AEStronglyMeasurable (fun p : X × X => e p.1) (μ.prod μ) :=
    (e.continuous.comp continuous_fst).aestronglyMeasurable
  have hm : AEStronglyMeasurable (testedKernel e q K t) (μ.prod μ) := hme.inner hmK
  obtain ⟨A,hA0,hA⟩ := test_section_bound e
  obtain ⟨M,_,hM⟩ := kernel_bound_on_compact_time hK ht.1 ht.2
  exact ((hqP.norm.const_mul M).const_mul A).mono' hm
    (ae_of_all _ fun p => norm_testedKernel_le e q K t p (hA p.1)
      (hM t ⟨le_rfl, le_rfl⟩ p) hA0)

private theorem test_kernel_action
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type v} (b : HilbertBasis ι ℂ H) (μ : Measure X) [IsFiniteMeasure μ]
    (J : H →ₗᵢ[ℂ] Lp V 2 μ) (i : ι) (e : C(X,V))
    (he : ContinuousMap.toLp 2 μ ℂ e = J (b i))
    {q : X → V} (hq : Integrable q μ)
    {K : ℝ → X × X → V →L[ℂ] V} (hK : jointKernel K)
    {t : ℝ} (ht : t ∈ positiveBand) (x : H) (g : C(X,V))
    (hg : ContinuousMap.toLp 2 μ ℂ g = J x)
    (hRead : ∀ p : X, Integrable (fun y => K t (p,y) (q y)) μ ∧
      g p = ∫ y, K t (p,y) (q y) ∂μ) :
    b.repr x i = ∫ p, testedKernel e q K t p ∂(μ.prod μ) := by
  calc
    _ = ∫ p, ⟪e p, g p⟫_ℂ ∂μ := actual_coordinate_eq_integral b μ J i e g x he hg
    _ = ∫ p, ∫ y, testedKernel e q K t (p,y) ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards with p
      rw [(hRead p).2]
      exact ((innerSL ℂ (e p)).integral_comp_comm (hRead p).1).symm
    _ = _ := (integral_prod _ (testedKernel_integrable μ e hq hK ht)).symm

run_cmd recordBoundary "SAME_L2_COORDINATES_AND_PRODUCT_READOUT"

omit [CompleteSpace V] in
private theorem tested_kernel_derivative
    (μ : Measure X) [IsFiniteMeasure μ] (e : C(X,V)) {q : X → V} (hq : Integrable q μ)
    {K Dot : ℝ → X × X → V →L[ℂ] V} (hK : jointKernel K) (hDot : jointKernel Dot)
    (hDiff : ∀ s : ℝ, 0 < s → s < 1 → ∀ (x y : X) (v : V),
      HasDerivAt (fun z : ℝ => K z (x,y) v) (Dot s (x,y) v) s)
    {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) :
    HasDerivAt (fun s => ∫ p, testedKernel e q K s p ∂(μ.prod μ))
      (∫ p, testedKernel e q Dot t p ∂(μ.prod μ)) t := by
  let I := Ioo (t/2) ((t+1)/2)
  have hn : I ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have hI (s : ℝ) (hs : s ∈ I) : 0 < s ∧ s < 1 :=
    ⟨lt_trans (by positivity : 0 < t/2) hs.1,
      lt_trans hs.2 (by linarith)⟩
  obtain ⟨M, _, hM⟩ := kernel_bound_on_compact_time hDot (a := t/2) (b := (t+1)/2)
    (by positivity) (by linarith)
  obtain ⟨A, hA0, hA⟩ := test_section_bound e
  have hqP : Integrable (fun p : X × X => q p.2) (μ.prod μ) := hq.comp_snd μ
  have hbound : Integrable (fun p : X × X => A * (M * ‖q p.2‖)) (μ.prod μ) :=
    (hqP.norm.const_mul M).const_mul A
  have hK0 := testedKernel_integrable μ e hq hK (t := t) ⟨ht, ht₁.le⟩
  have hDot0 := testedKernel_integrable μ e hq hDot (t := t) ⟨ht, ht₁.le⟩
  have hn' : ∀ᶠ s in 𝓝 t, s ∈ I := hn
  have hm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (testedKernel e q K s) (μ.prod μ) :=
    hn'.mono fun s hs =>
      (testedKernel_integrable μ e hq hK ⟨(hI s hs).1, (hI s hs).2.le⟩).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := testedKernel e q K) (F' := testedKernel e q Dot)
    hn hm hK0 hDot0.aestronglyMeasurable
    (ae_of_all _ fun p s hs =>
      norm_testedKernel_le e q Dot s p (hA p.1) (hM s ⟨hs.1.le, hs.2.le⟩ p) hA0)
    hbound
    (ae_of_all _ fun p s hs =>
      ((innerSL ℂ (e p.1)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
        (hDiff s (hI s hs).1 (hI s hs).2 p.1 p.2 (q p.2)))).2

omit [CompleteSpace V] in
private theorem integrate_actual_column_equation
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type v} (b : HilbertBasis ι ℂ H) (μ : Measure X) [IsFiniteMeasure μ]
    (J : H →ₗᵢ[ℂ] Lp V 2 μ) (i : ι) (e : C(X,V))
    (he : ContinuousMap.toLp 2 μ ℂ e = J (b i))
    (D : H →ₗ.[ℂ] H) (eigenSquare : ℂ)
    (hDiag : ∀ x z : H, (x,z) ∈ D.graph → b.repr z i = eigenSquare * b.repr x i)
    {q : X → V} (hq : Integrable q μ)
    {K Dot Err : ℝ → X × X → V →L[ℂ] V}
    (hK : jointKernel K) (hDot : jointKernel Dot) (hErr : jointKernel Err)
    {t : ℝ} (ht : t ∈ positiveBand)
    (hColumn : ∀ (y : X) (v : V), ∃ (x z : H) (k d : C(X,V)),
      (x,z) ∈ D.graph ∧ ContinuousMap.toLp 2 μ ℂ k = J x ∧
      ContinuousMap.toLp 2 μ ℂ d = J z ∧
      (∀ p : X, k p = K t (p,y) v ∧ d p = Err t (p,y) v - Dot t (p,y) v)) :
    (∫ p, testedKernel e q Dot t p ∂(μ.prod μ)) =
      (∫ p, testedKernel e q Err t p ∂(μ.prod μ)) -
        eigenSquare * (∫ p, testedKernel e q K t p ∂(μ.prod μ)) := by
  let k := testedKernel e q K t
  let d := testedKernel e q Dot t
  let r := testedKernel e q Err t
  have hk : Integrable k (μ.prod μ) := testedKernel_integrable μ e hq hK ht
  have hd : Integrable d (μ.prod μ) := testedKernel_integrable μ e hq hDot ht
  have hr : Integrable r (μ.prod μ) := testedKernel_integrable μ e hq hErr ht
  have hrow : ∀ᵐ y ∂μ, (∫ p, d (p,y) ∂μ) = (∫ p, r (p,y) ∂μ) -
      eigenSquare * (∫ p, k (p,y) ∂μ) := by
    filter_upwards [hr.prod_left_ae, hd.prod_left_ae] with y hyR hyD
    obtain ⟨x,z,kc,dc,hgraph,hkc,hdc,hvalues⟩ := hColumn y (q y)
    have hx : b.repr x i = ∫ p, k (p,y) ∂μ := by
      rw [actual_coordinate_eq_integral b μ J i e kc x he hkc]
      exact integral_congr_ae (ae_of_all _ fun p => by
        change ⟪e p, kc p⟫_ℂ = ⟪e p, K t (p,y) (q y)⟫_ℂ
        rw [(hvalues p).1])
    have hz : b.repr z i = (∫ p, r (p,y) ∂μ) - (∫ p, d (p,y) ∂μ) := by
      rw [← integral_sub hyR hyD, actual_coordinate_eq_integral b μ J i e dc z he hdc]
      exact integral_congr_ae (ae_of_all _ fun p => by
        change ⟪e p, dc p⟫_ℂ = ⟪e p, Err t (p,y) (q y)⟫_ℂ - ⟪e p, Dot t (p,y) (q y)⟫_ℂ
        rw [(hvalues p).2, inner_sub_right])
    have hEq := hz.symm.trans ((hDiag x z hgraph).trans (congrArg (eigenSquare * ·) hx))
    calc
      _ = (∫ p, r (p,y) ∂μ) - ((∫ p, r (p,y) ∂μ) - (∫ p, d (p,y) ∂μ)) := by abel
      _ = _ := by rw [hEq]
  change (∫ p, d p ∂(μ.prod μ)) = (∫ p, r p ∂(μ.prod μ)) - eigenSquare * (∫ p, k p ∂(μ.prod μ))
  calc
    _ = ∫ y, ∫ p, d (p,y) ∂μ ∂μ := integral_prod_symm d hd
    _ = ∫ y, (∫ p, r (p,y) ∂μ) - eigenSquare * (∫ p, k (p,y) ∂μ) ∂μ := integral_congr_ae hrow
    _ = _ := by
      rw [integral_sub hr.integral_prod_right (hk.integral_prod_right.const_mul eigenSquare),
        integral_const_mul, ← integral_prod_symm r hr, ← integral_prod_symm k hk]

run_cmd recordBoundary "POSITIVE_TIME_DOMINATION_AND_ACTUAL_COLUMN_GRAPH"

private theorem tested_flow_coordinates
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type v} (b : HilbertBasis ι ℂ H) (ev : ι → ℝ)
    (μ : Measure X) [IsFiniteMeasure μ]
    (J : H →ₗᵢ[ℂ] Lp V 2 μ) (e : ι → C(X,V)) (D : H →ₗ.[ℂ] H)
    (he : ∀ i, ContinuousMap.toLp 2 μ ℂ (e i) = J (b i))
    (hDiag : ∀ x z : H, (x,z) ∈ D.graph → ∀ i, b.repr z i = (ev i : ℂ)^2 * b.repr x i)
    (K Dot Err : ℝ → X × X → V →L[ℂ] V)
    (hK : jointKernel K) (hDot : jointKernel Dot) (hErr : jointKernel Err)
    (hDiff : ∀ s : ℝ, 0 < s → s < 1 → ∀ (x y : X) (v : V),
      HasDerivAt (fun z : ℝ => K z (x,y) v) (Dot s (x,y) v) s)
    (hColumn : ∀ (t : ℝ), 0 < t → t < 1 → ∀ (y : X) (v : V),
      ∃ (x z : H) (k d : C(X,V)),
        (x,z) ∈ D.graph ∧ ContinuousMap.toLp 2 μ ℂ k = J x ∧
        ContinuousMap.toLp 2 μ ℂ d = J z ∧
        (∀ p : X, k p = K t (p,y) v ∧ d p = Err t (p,y) v - Dot t (p,y) v))
    (f : H) (u r : ℝ → H)
    (hReadK : ∀ t ∈ positiveBand, ∃ g : C(X,V),
      (∀ x : X, Integrable (fun y : X => K t (x,y) (J f y)) μ ∧
        g x = (∫ y : X, K t (x,y) (J f y) ∂μ)) ∧
      ContinuousMap.toLp 2 μ ℂ g = J (u t))
    (hReadErr : ∀ t ∈ positiveBand, ∃ g : C(X,V),
      (∀ x : X, Integrable (fun y : X => Err t (x,y) (J f y)) μ ∧
        g x = (∫ y : X, Err t (x,y) (J f y) ∂μ)) ∧
      ContinuousMap.toLp 2 μ ℂ g = J (r t)) :
    ∀ (t : ℝ), 0 < t → t < 1 → ∀ i : ι,
      HasDerivAt (fun s : ℝ => b.repr (u s) i)
        (b.repr (r t) i - (ev i : ℂ)^2 * b.repr (u t) i) t := by
  intro t ht ht₁ i
  have hp : t ∈ positiveBand := ⟨ht, ht₁.le⟩
  let q : X → V := J f
  have hq : Integrable q μ := memLp_one_iff_integrable.mp <|
    (Lp.memLp (J f)).mono_exponent (by norm_num)
  have hEvalK (s : ℝ) (hs : s ∈ positiveBand) :
      b.repr (u s) i = ∫ p, testedKernel (e i) q K s p ∂(μ.prod μ) := by
    obtain ⟨g, hread, hg⟩ := hReadK s hs
    exact test_kernel_action b μ J i (e i) (he i) hq hK hs (u s) g hg hread
  obtain ⟨gErr,hreadErr,hgErr⟩ := hReadErr t hp
  have hEvalErr := test_kernel_action b μ J i (e i) (he i) hq hErr hp (r t)
    gErr hgErr hreadErr
  have hn : ∀ᶠ s in 𝓝 t, s ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhds ht ht₁
  have hNear : (fun s => b.repr (u s) i) =ᶠ[𝓝 t]
      (fun s => ∫ p, testedKernel (e i) q K s p ∂(μ.prod μ)) :=
    hn.mono fun s hs => hEvalK s ⟨hs.1, hs.2.le⟩
  have hDer := (tested_kernel_derivative μ (e i) hq hK hDot hDiff ht ht₁).congr_of_eventuallyEq hNear
  have hSpec := integrate_actual_column_equation b μ J i (e i) (he i) D ((ev i : ℂ)^2)
    (fun x z h => hDiag x z h i) hq hK hDot hErr hp (hColumn t ht ht₁)
  rw [hSpec, ← hEvalErr, ← hEvalK t hp] at hDer
  exact hDer
end

run_cmd recordBoundary "SAME_BASIS_COORDINATE_ODE"

theorem same_original_projected_column_equation_gives_actual_native_spectral_duhamel :
    letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
    letI : BorelSpace S4 := S4RoundVolume.borelSpace;
    let μ := S4RoundVolume.roundVolume;
    letI : IsFiniteMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1;
    ∀ (n : ℕ),
    let V := EuclideanSpace ℂ (Fin n);
    let Ker := ℝ → S4 × S4 → (V →L[ℂ] V);
    let band := Ioc (0 : ℝ) 1;
    let joint := fun (K : Ker) =>
      ContinuousOn (fun p : ℝ × (S4 × S4) => K p.1 p.2) (band ×ˢ univ);
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (ι : Type v) (b : HilbertBasis ι ℂ H) (ev : ι → ℝ)
      (J : H →ₗᵢ[ℂ] Lp V 2 μ) (e : ι → ContinuousMap S4 V)
      (D₂ : H →ₗ.[ℂ] H) (T : ℝ≥0 → H →L[ℂ] H),
      (∀ i : ι, ContinuousMap.toLp 2 μ ℂ (e i) = J (b i)) →
      (∀ x y : H, (x,y) ∈ D₂.graph → ∀ i : ι,
        b.repr y i = (ev i : ℂ) ^ 2 * b.repr x i) →
      (∀ a : ℝ≥0, ‖T a‖ ≤ 1) →
      (∀ x : H, Continuous (fun a : ℝ≥0 => T a x)) →
      (∀ (a : ℝ≥0) (x : H) (i : ι), b.repr (T a x) i =
        (Real.exp (-(a : ℝ) * (ev i) ^ 2) : ℂ) * b.repr x i) →
    ∀ (K Dot Err : Ker), joint K → joint Dot → joint Err →
      (∀ (t : ℝ), 0 < t → t < 1 → ∀ (x y : S4) (v : V),
          HasDerivAt (fun s : ℝ => K s (x,y) v) (Dot t (x,y) v) t) →
      (∀ (t : ℝ), 0 < t → t < 1 → ∀ (y : S4) (v : V),
        ∃ (x z : H) (k d : ContinuousMap S4 V),
          (x,z) ∈ D₂.graph ∧
          ContinuousMap.toLp 2 μ ℂ k = J x ∧ ContinuousMap.toLp 2 μ ℂ d = J z ∧
          (∀ p : S4, k p = K t (p,y) v ∧ d p = Err t (p,y) v - Dot t (p,y) v)) →
    ∀ (f : H) (u r : ℝ → H),
      ContinuousOn u (Icc (0 : ℝ) 1) → ContinuousOn r (Icc (0 : ℝ) 1) → u 0 = f →
    let reads := fun (K : Ker) (u : ℝ → H) =>
      ∀ t ∈ band, ∃ g : ContinuousMap S4 V,
        (∀ x : S4, Integrable (fun y : S4 => K t (x,y) (J f y)) μ ∧
          g x = (∫ y : S4, K t (x,y) (J f y) ∂μ)) ∧
        ContinuousMap.toLp 2 μ ℂ g = J (u t);
      reads K u → reads Err r →
      (∀ (t : ℝ), 0 < t → t < 1 → ∀ i : ι,
        HasDerivAt (fun s : ℝ => b.repr (u s) i)
          (b.repr (r t) i - (ev i : ℂ) ^ 2 * b.repr (u t) i) t) ∧
      ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
        IntervalIntegrable (fun s : ℝ => T (Real.toNNReal (t-s)) (r s)) volume 0 t ∧
        u t = T (Real.toNNReal t) f + (∫ s in (0 : ℝ)..t, T (Real.toNNReal (t-s)) (r s)) := by
  dsimp only
  intro n H _ _ _ ι b ev J e D₂ T he hDiag hBound hStrong hMult
  intro K Dot Err hK hDot hErr hDotCalc hCol f u r hu hr hZero hReadK hReadErr
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  letI : BorelSpace S4 := S4RoundVolume.borelSpace
  let μ := S4RoundVolume.roundVolume
  letI : IsFiniteMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
  have hTest := tested_flow_coordinates b ev μ J e D₂ he hDiag K Dot Err hK hDot hErr
    hDotCalc hCol f u r hReadK hReadErr
  exact ⟨hTest,
    S4SameSpectralDuhamelAndKernelUniqueness.actual_spectral_multiplier_gives_the_exact_inhomogeneous_duhamel_formula
      H ι b ev T hBound hStrong hMult u r f hu hr hZero hTest⟩

run_cmd recordBoundary "ACTUAL_B670_SAME_SPECTRAL_DUHAMEL_READY"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ActualProjectedColumnSpectralDuhamel
