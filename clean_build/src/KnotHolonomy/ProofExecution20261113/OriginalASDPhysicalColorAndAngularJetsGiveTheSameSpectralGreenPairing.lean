import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalColorPairsGiveTimeTestsInTheSameSpectralHilbertSpace
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalSquaredAngularTestsEnterTheSameFourierGreenGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDBoundaryColorL2HasItsActualTimeSlices
import KnotHolonomy.ProofExecution20261113.OriginalASDBoundedEndSlicesEnterTheActualTwoMinimalHessianGraphs

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalColorAndAngularJetsGiveTheSameSpectralGreenPairing

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1251:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_39cb360e9489_B1251_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem derivative_zero_off_closed_interval
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (a b : ℝ) {f f₁ : ℝ → A} (hD : ∀ t, HasDerivAt f (f₁ t) t)
    (hf : ∀ t, t ∉ Icc a b → f t = 0) :
    ∀ t, t ∉ Icc a b → f₁ t = 0 := by
  intro t ht
  have hEq : f =ᶠ[𝓝 t] (fun _ => (0 : A)) := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with s hs
    exact hf s hs
  exact (hD t).unique ((hasDerivAt_const t (0 : A)).congr_of_eventuallyEq hEq)

private theorem product_memLp_of_bounded_time_support {X A : Type*} [MeasurableSpace X]
    [NormedAddCommGroup A] (μ : Measure X) [IsFiniteMeasure μ]
    (a b C : ℝ) (hC : 0 ≤ C) (f : X × ℝ → A) (hf : StronglyMeasurable f)
    (hBound : ∀ x t, ‖f (x,t)‖ ≤ C) (hZero : ∀ x t, t ∉ Icc a b → f (x,t) = 0) :
    MemLp f 2 (μ.prod (volume : Measure ℝ)) := by
  let S : Set (X × ℝ) := Set.univ ×ˢ Icc a b
  have hS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  have hFinite : (μ.prod (volume : Measure ℝ)) S ≠ (⊤ : ℝ≥0∞) := by
    change (μ.prod (volume : Measure ℝ)) (Set.univ ×ˢ Icc a b) ≠ (⊤ : ℝ≥0∞)
    rw [Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_ne_top (measure_ne_top μ _) ENNReal.ofReal_ne_top
  have hMem : MemLp (S.indicator fun _ => C) 2 (μ.prod (volume : Measure ℝ)) :=
    memLp_indicator_const 2 hS C (Or.inr hFinite)
  apply hMem.of_le hf.aestronglyMeasurable
  exact Eventually.of_forall fun (p : X × ℝ) => by
    by_cases h : p.2 ∈ Icc a b
    · have hp : p ∈ S := ⟨mem_univ _, h⟩
      rw [indicator_of_mem hp, Real.norm_of_nonneg hC]
      exact hBound p.1 p.2
    · rw [show f p = 0 from hZero p.1 p.2 h]
      simpa only [norm_zero] using norm_nonneg ((S.indicator fun _ => C) p)

private def colorPair {A : Type*} [Inner ℝ A] (x₀ x₁ y₀ y₁ : A) : ℂ :=
  ((inner ℝ x₀ y₀ + inner ℝ x₁ y₁ : ℝ) : ℂ) +
      Complex.I * ((inner ℝ x₀ y₁ - inner ℝ x₁ y₀ : ℝ) : ℂ)

private theorem exact_complex_color_pair
    {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : V ≃ₗᵢ[ℝ] WithLp 2 (E × E))
    (hI : ∀ v, r ((Complex.I : ℂ) • v) = WithLp.toLp 2 (-(r v).snd, (r v).fst))
    (v w : V) :
    inner ℂ v w = colorPair (r v).fst (r v).snd (r w).fst (r w).snd := by
  have hRe (x y : V) : (inner ℂ x y).re =
      inner ℝ (r x).fst (r y).fst + inner ℝ (r x).snd (r y).snd := by
    have hNorm := congrArg (fun a : ℝ => a ^ 2) (r.norm_map (x + y))
    rw [map_add, norm_add_sq_real, (norm_add_sq (𝕜 := ℂ) x y), r.norm_map, r.norm_map,
      WithLp.prod_inner_apply] at hNorm
    change ‖x‖ ^ 2 + 2 * (inner ℝ (r x).fst (r y).fst +
      inner ℝ (r x).snd (r y).snd) + ‖y‖ ^ 2 =
      ‖x‖ ^ 2 + 2 * (inner ℂ x y).re + ‖y‖ ^ 2 at hNorm
    linarith only [hNorm]
  have hIm := hRe ((Complex.I : ℂ) • v) w
  rw [hI v] at hIm
  change (inner ℂ ((Complex.I : ℂ) • v) w).re =
    inner ℝ (-(r v).snd) (r w).fst + inner ℝ (r v).fst (r w).snd at hIm
  rw [inner_smul_left, inner_neg_left] at hIm
  have him : (inner ℂ v w).im =
      inner ℝ (r v).fst (r w).snd - inner ℝ (r v).snd (r w).fst := by
    simpa [Complex.mul_re, sub_eq_add_neg, add_comm] using hIm
  apply Complex.ext
  · simpa [colorPair, Complex.mul_re] using hRe v w
  · simpa [colorPair, Complex.mul_im] using him

private theorem integrable_real_L2_pair
    {X A : Type*} [MeasurableSpace X] [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {μ : Measure X} (g f : X → A) (hg : MemLp g 2 μ) (hf : MemLp f 2 μ) :
    Integrable (fun x => inner ℝ (g x) (f x)) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hg.toLp g) (hf.toLp f)).congr
  filter_upwards [hg.coeFn_toLp, hf.coeFn_toLp] with x hx hy
  rw [hx, hy]

private theorem integrable_color_pair
    {X A : Type*} [MeasurableSpace X] [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {μ : Measure X} (g₀ g₁ f₀ f₁ : X → A)
    (hg₀ : MemLp g₀ 2 μ) (hg₁ : MemLp g₁ 2 μ) (hf₀ : MemLp f₀ 2 μ) (hf₁ : MemLp f₁ 2 μ) :
    Integrable (fun x => colorPair (g₀ x) (g₁ x) (f₀ x) (f₁ x)) μ := by
  have h00 := integrable_real_L2_pair g₀ f₀ hg₀ hf₀
  have h11 := integrable_real_L2_pair g₁ f₁ hg₁ hf₁
  have h01 := integrable_real_L2_pair g₀ f₁ hg₀ hf₁
  have h10 := integrable_real_L2_pair g₁ f₀ hg₁ hf₀
  exact (h00.add h11).ofReal.add ((h01.sub h10).ofReal.const_mul Complex.I)

private theorem angular_complex_integral
    {X A V : Type*} [MeasurableSpace X] [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
    (μ : Measure X) (r : V ≃ₗᵢ[ℝ] WithLp 2 (Lp A 2 μ × Lp A 2 μ))
    (hI : ∀ v, r ((Complex.I : ℂ) • v) = WithLp.toLp 2 (-(r v).snd, (r v).fst))
    (v w : V) :
    inner ℂ v w = ∫ y, colorPair ((r v).fst y) ((r v).snd y) ((r w).fst y) ((r w).snd y) ∂μ := by
  rw [exact_complex_color_pair r hI]
  let x₀ := (r v).fst
  let x₁ := (r v).snd
  let y₀ := (r w).fst
  let y₁ := (r w).snd
  change colorPair x₀ x₁ y₀ y₁ = ∫ y, colorPair (x₀ y) (x₁ y) (y₀ y) (y₁ y) ∂μ
  let reF := fun y => inner ℝ (x₀ y) (y₀ y) + inner ℝ (x₁ y) (y₁ y)
  let imF := fun y => inner ℝ (x₀ y) (y₁ y) - inner ℝ (x₁ y) (y₀ y)
  have h00 := L2.integrable_inner (𝕜 := ℝ) x₀ y₀
  have h11 := L2.integrable_inner (𝕜 := ℝ) x₁ y₁
  have h01 := L2.integrable_inner (𝕜 := ℝ) x₀ y₁
  have h10 := L2.integrable_inner (𝕜 := ℝ) x₁ y₀
  have hr : Integrable reF μ := h00.add h11
  have hi : Integrable imF μ := h01.sub h10
  calc
    colorPair x₀ x₁ y₀ y₁ =
        (((∫ y, reF y ∂μ) : ℝ) : ℂ) + Complex.I * (((∫ y, imF y ∂μ) : ℝ) : ℂ) := by
      unfold colorPair reF imF
      rw [integral_add h00 h11, integral_sub h01 h10]
      simp only [L2.inner_def]
    _ = (∫ y, (reF y : ℂ) ∂μ) + (∫ y, Complex.I * (imF y : ℂ) ∂μ) := by
      rw [integral_const_mul, integral_complex_ofReal, integral_complex_ofReal]
    _ = _ := (integral_add hr.ofReal (hi.ofReal.const_mul Complex.I)).symm


private theorem actual_color_time_jets_memLp
    {X A : Type*} [MeasurableSpace X] [NormedAddCommGroup A] [NormedSpace ℝ A]
    (μ : Measure X) [IsFiniteMeasure μ]
    (a b M : ℝ) (hM : 0 ≤ M) (f : Fin 3 → X × ℝ → A)
    (hMeas : ∀ j, StronglyMeasurable (f j))
    (hD : ∀ (j : Fin 2) (y : X) (t : ℝ),
      HasDerivAt (fun s => f j.castSucc (y,s)) (f j.succ (y,t)) t)
    (hBound : ∀ j y t, ‖f j (y,t)‖ ≤ M)
    (hZero₀ : ∀ y t, t ∉ Icc a b → f 0 (y,t) = 0) :
    ∀ j, MemLp (f j) 2 (μ.prod (volume : Measure ℝ)) := by
  have hZero₁ (y : X) (t : ℝ) (ht : t ∉ Icc a b) : f 1 (y,t) = 0 :=
    derivative_zero_off_closed_interval a b (hD 0 y) (hZero₀ y) t ht
  have hZero₂ (y : X) (t : ℝ) (ht : t ∉ Icc a b) : f 2 (y,t) = 0 :=
    derivative_zero_off_closed_interval a b (hD 1 y) (hZero₁ y) t ht
  have hZero (j : Fin 3) (y : X) (t : ℝ) (ht : t ∉ Icc a b) : f j (y,t) = 0 := by
    fin_cases j
    · exact hZero₀ y t ht
    · exact hZero₁ y t ht
    · exact hZero₂ y t ht
  intro j
  exact product_memLp_of_bounded_time_support μ a b M hM (f j) (hMeas j) (hBound j) (hZero j)

private theorem nested_color_values {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {p : X × ℝ → Prop}
    (h : ∀ᵐ x ∂(μ.prod (volume : Measure ℝ)), p x) :
    ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ y ∂μ, p (y,t) :=
  Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := μ)).quasiMeasurePreserving.ae h)

private theorem two_time_values_have_same_paired_read
    {X E V : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (dt : Measure X) (C : V ≃ₗᵢ[ℝ] WithLp 2 (E × E)) (w₀ w₁ : Lp E 2 dt) :
    ∃ w : Lp V 2 dt, ∀ᵐ t ∂dt, C (w t) = WithLp.toLp 2 (w₀ t, w₁ t) := by
  let toPair := (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.toContinuousLinearMap
  let in₀ := toPair.comp (ContinuousLinearMap.inl ℝ E E)
  let in₁ := toPair.comp (ContinuousLinearMap.inr ℝ E E)
  let read := C.symm.toLinearIsometry.toContinuousLinearMap
  let pair := in₀.compLp w₀ + in₁.compLp w₁
  refine ⟨read.compLp pair, ?_⟩
  filter_upwards [read.coeFn_compLp pair, Lp.coeFn_add (in₀.compLp w₀) (in₁.compLp w₁),
    in₀.coeFn_compLp w₀, in₁.coeFn_compLp w₁] with t ht hsum h₀ h₁
  change pair t = in₀.compLp w₀ t + in₁.compLp w₁ t at hsum
  rw [ht, hsum, h₀, h₁]
  change C (C.symm (WithLp.toLp 2 (w₀ t,0) + WithLp.toLp 2 (0,w₁ t))) = _
  rw [C.apply_symm_apply]
  simp only [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]

run_cmd recordBoundary "ACTUAL_TWO_COLOR_L2_SLICE_HELPERS"

private theorem physical_time_inner_integral
    {X A V : Type*} [MeasurableSpace X] [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
    (μ : Measure X) [SFinite μ]
    (C : V ≃ₗᵢ[ℝ] WithLp 2 (Lp A 2 μ × Lp A 2 μ))
    (hI : ∀ v, C ((Complex.I : ℂ) • v) = WithLp.toLp 2 (-(C v).snd, (C v).fst))
    (v w : Lp V 2 (volume : Measure ℝ))
    (g₀ g₁ f₀ f₁ : X × ℝ → A)
    (hg₀ : MemLp g₀ 2 (μ.prod (volume : Measure ℝ)))
    (hg₁ : MemLp g₁ 2 (μ.prod (volume : Measure ℝ)))
    (hf₀ : MemLp f₀ 2 (μ.prod (volume : Measure ℝ)))
    (hf₁ : MemLp f₁ 2 (μ.prod (volume : Measure ℝ)))
    (hv : ∀ᵐ t ∂(volume : Measure ℝ),
      ((fun y : X => (C (v t)).fst y) =ᵐ[μ] fun y => g₀ (y,t)) ∧
      ((fun y : X => (C (v t)).snd y) =ᵐ[μ] fun y => g₁ (y,t)))
    (hw : ∀ᵐ t ∂(volume : Measure ℝ),
      ((fun y : X => (C (w t)).fst y) =ᵐ[μ] fun y => f₀ (y,t)) ∧
      ((fun y : X => (C (w t)).snd y) =ᵐ[μ] fun y => f₁ (y,t))) :
    let p := fun x => colorPair (g₀ x) (g₁ x) (f₀ x) (f₁ x);
    Integrable p (μ.prod (volume : Measure ℝ)) ∧
      (∫ t : ℝ, inner ℂ (v t) (w t)) = ∫ x, p x ∂(μ.prod (volume : Measure ℝ)) := by
  dsimp only
  have hInt := integrable_color_pair g₀ g₁ f₀ f₁ hg₀ hg₁ hf₀ hf₁
  refine ⟨hInt, ?_⟩
  rw [integral_prod_symm _ hInt]
  apply integral_congr_ae
  filter_upwards [hv, hw] with t ht₁ ht₂
  rw [angular_complex_integral μ C hI]
  apply integral_congr_ae
  filter_upwards [ht₁.1, ht₁.2, ht₂.1, ht₂.2] with y hg₀y hg₁y hf₀y hf₁y
  rw [hg₀y, hg₁y, hf₀y, hf₁y]

private theorem signed_time_color_read
    {X A V : Type*} [MeasurableSpace X] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    (μ : Measure X) (dt : Measure ℝ) (P : V →L[ℝ] Lp A 2 μ)
    (a b : ℝ) (w f₂ f₁ f₀ : Lp V 2 dt)
    (g g₂ g₁ g₀ : X × ℝ → A)
    (hw : ∀ᵐ t ∂dt, ((fun y : X => P (w t) y) =ᵐ[μ] fun y => g (y,t)))
    (h₂ : ∀ᵐ t ∂dt, ((fun y : X => P (f₂ t) y) =ᵐ[μ] fun y => g₂ (y,t)))
    (h₁ : ∀ᵐ t ∂dt, ((fun y : X => P (f₁ t) y) =ᵐ[μ] fun y => g₁ (y,t)))
    (h₀ : ∀ᵐ t ∂dt, ((fun y : X => P (f₀ t) y) =ᵐ[μ] fun y => g₀ (y,t))) :
    ∀ᵐ t ∂dt,
      ((fun y : X => P ((w - f₂ + (a : ℂ) • f₁ - (b : ℂ) • f₀) t) y) =ᵐ[μ]
        fun y => g (y,t) - g₂ (y,t) + a • g₁ (y,t) - b • g₀ (y,t)) := by
  filter_upwards [hw, h₂, h₁, h₀, Lp.coeFn_sub w f₂,
    Lp.coeFn_smul (a : ℂ) f₁, Lp.coeFn_smul (b : ℂ) f₀,
    Lp.coeFn_add (w - f₂) ((a : ℂ) • f₁),
    Lp.coeFn_sub (w - f₂ + (a : ℂ) • f₁) ((b : ℂ) • f₀)] with
    t ht ht₂ ht₁ ht₀ hSub hScale₁ hScale₀ hAdd hTotal
  change (w - f₂) t = w t - f₂ t at hSub
  change ((a : ℂ) • f₁) t = (a : ℂ) • f₁ t at hScale₁
  change ((b : ℂ) • f₀) t = (b : ℂ) • f₀ t at hScale₀
  change (w - f₂ + (a : ℂ) • f₁) t = (w - f₂) t + ((a : ℂ) • f₁) t at hAdd
  change (w - f₂ + (a : ℂ) • f₁ - (b : ℂ) • f₀) t =
    (w - f₂ + (a : ℂ) • f₁) t - ((b : ℂ) • f₀) t at hTotal
  have hLift (c : ℝ) (v : V) : (c : ℂ) • v = c • v := by
    have hScalar : (c : ℂ) = c • (1 : ℂ) := by rw [Complex.real_smul, mul_one]
    calc
      (c : ℂ) • v = (c • (1 : ℂ)) • v := congrArg (fun z : ℂ => z • v) hScalar
      _ = c • v := by rw [smul_assoc, one_smul]
  rw [hTotal, hAdd, hSub, hScale₁, hScale₀, hLift a, hLift b]
  simp only [map_sub, map_add, map_smul]
  filter_upwards [ht, ht₂, ht₁, ht₀, Lp.coeFn_sub (P (w t)) (P (f₂ t)),
    Lp.coeFn_smul a (P (f₁ t)), Lp.coeFn_smul b (P (f₀ t)),
    Lp.coeFn_add (P (w t) - P (f₂ t)) (a • P (f₁ t)),
    Lp.coeFn_sub (P (w t) - P (f₂ t) + a • P (f₁ t)) (b • P (f₀ t))] with
    y hy hy₂ hy₁ hy₀ hSub hScale₁ hScale₀ hAdd hTotal
  change (P (w t) - P (f₂ t)) y = P (w t) y - P (f₂ t) y at hSub
  change (a • P (f₁ t)) y = a • P (f₁ t) y at hScale₁
  change (b • P (f₀ t)) y = b • P (f₀ t) y at hScale₀
  change (P (w t) - P (f₂ t) + a • P (f₁ t)) y =
    (P (w t) - P (f₂ t)) y + (a • P (f₁ t)) y at hAdd
  change (P (w t) - P (f₂ t) + a • P (f₁ t) - b • P (f₀ t)) y =
    (P (w t) - P (f₂ t) + a • P (f₁ t)) y - (b • P (f₀ t)) y at hTotal
  rw [hTotal, hAdd, hSub, hScale₁, hScale₀, hy, hy₂, hy₁, hy₀]

run_cmd recordBoundary "ORIGINAL_COMPLEX_ROTATION_AND_PHYSICAL_FUBINI_HELPERS"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_original_physical_two_color_angular_and_time_tests_give_Green :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  ∀ (e : Bool) (hν : 0 < (ν : ℝ)) (z₀ : Circle),
    let Kb := ASDGeometry.endKnot (K := K) e;
    let B := KnotHolonomy.Family.KnotComplement.Complement Kb;
    let μ := patchedConeMeasure Kb (ν : ℝ);
    let Color := SU2HilbertTrace.HilbertSU2;
    let EndR := Lp Color 2 μ;
    let EndH := FixedCone.H Kb (ν : ℝ);
    let A := (S.boundary e).val;
    let hA := (S.boundary e).property.1;
    let hreg := (S.boundary e).property.2;
    let T := FixedCone.minimalHessian Kb hν z₀ A hA hreg;
    let V := lp (fun _ : ℕ => ℂ) 2;
    let dt := (volume : Measure ℝ);
    let L := Lp V 2 dt;
    let paired := fun (x₀ x₁ y₀ y₁ : Color) =>
      ((inner ℝ x₀ y₀ + inner ℝ x₁ y₁ : ℝ) : ℂ) +
        Complex.I * ((inner ℝ x₀ y₁ - inner ℝ x₁ y₀ : ℝ) : ℂ);
    ∀ (b : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ)
      (C : V ≃ₗᵢ[ℝ] WithLp 2 (EndR × EndR)) (ι : EndR →ₗᵢ[ℝ] EndH),
      (∀ f : EndR, (fun y : B => ι f y) =ᵐ[μ] fun y => FixedCone.zeroFormInclusion (f y)) →
      (∀ j : ℕ, 0 ≤ freq e j) →
      (∀ x : V, C ((Complex.I : ℂ) • x) = WithLp.toLp 2 (-(C x).snd,(C x).fst)) →
      IsClosed (T.graph : Set (EndH × EndH)) →
      (∀ x a y z : EndH, (x,a) ∈ T.graph → (y,z) ∈ T.graph →
        inner ℝ a y = inner ℝ x z) →
      let W := WithLp 2 (EndH × EndH);
      let includePair : V → W := fun v => WithLp.toLp 2 (ι (C v).fst, ι (C v).snd);
      let pairGraph : W → W → Prop := fun x y =>
        (x.fst,y.fst) ∈ T.graph ∧ (x.snd,y.snd) ∈ T.graph;
      (∀ j : ℕ, ∃ h : W, pairGraph (includePair (b j)) h ∧
        pairGraph h (includePair (((freq e j : ℂ)^2) • b j))) →
      ∀ (TB : V →ₗ.[ℂ] V),
        (∀ x y : V, (x,y) ∈ TB.graph ↔
          ∀ j : ℕ, b.repr y j = ((freq e j : ℂ)^2) * b.repr x j) →
        (∀ R : ℝ, Set.Finite {j : ℕ | freq e j ≤ R}) →
        let F := scalarFourierModes b;
        let q := normalWeight freq e;
        let τ := normalTimeFrequency;
        let ang := fun a : ℝ × ℕ => freq e a.2;
        ∀ (δ : ℝ) (T0 Tt Ttt Tww Bop : L →L[ℂ] L),
          (∀ f : L, (fun a => F (T0 f) a) =ᵐ[ScalarModeMeasure]
            fun a => (q a : ℂ)⁻¹ * F f a) →
          (∀ f : L, (fun a => F (Tt f) a) =ᵐ[ScalarModeMeasure]
            fun a => (Complex.I * (τ a : ℂ) / (q a : ℂ)) * F f a) →
          (∀ f : L, (fun a => F (Ttt f) a) =ᵐ[ScalarModeMeasure]
            fun a => (-((τ a : ℂ)^2) / (q a : ℂ)) * F f a) →
          (∀ f : L, (fun a => F (Tww f) a) =ᵐ[ScalarModeMeasure]
            fun a => ((ang a : ℂ)^2 / (q a : ℂ)) * F f a) →
          (∀ f : L, (fun a => F (Bop f) a) =ᵐ[ScalarModeMeasure]
            fun a => (normalSymbol δ freq e a / (q a : ℂ)) * F f a) →
          let κ := normalShift δ e;
          let Bo := Tww - Ttt + ((2 * κ : ℝ) : ℂ) • Tt - ((κ ^ 2 : ℝ) : ℂ) • T0;
          ∀ (aTime bTime M : ℝ), 1 < aTime → aTime ≤ bTime → 0 ≤ M →
          ∀ (f₀ f₁ : Fin 3 → B × ℝ → Color),
            (∀ j, StronglyMeasurable (f₀ j) ∧ StronglyMeasurable (f₁ j)) →
            (∀ (j : Fin 2) (y : B) (t : ℝ),
              HasDerivAt (fun s : ℝ => f₀ j.castSucc (y,s)) (f₀ j.succ (y,t)) t ∧
              HasDerivAt (fun s : ℝ => f₁ j.castSucc (y,s)) (f₁ j.succ (y,t)) t) →
            (∀ y : B, Continuous (fun t : ℝ => f₀ 2 (y,t)) ∧
              Continuous (fun t : ℝ => f₁ 2 (y,t))) →
            (∀ j y t, ‖f₀ j (y,t)‖ ≤ M ∧ ‖f₁ j (y,t)‖ ≤ M) →
            (∀ y t, t ∉ Set.Icc aTime bTime → f₀ 0 (y,t) = 0 ∧ f₁ 0 (y,t) = 0) →
          ∀ (fww₀ fww₁ : B × ℝ → Color),
            MemLp fww₀ 2 (μ.prod dt) → MemLp fww₁ 2 (μ.prod dt) →
            (∀ᵐ t ∂dt, ∃ (s₀ s₁ a₀ a₁ : EndR) (mid : W),
              ((fun y : B => s₀ y) =ᵐ[μ] fun y => f₀ 0 (y,t)) ∧
              ((fun y : B => s₁ y) =ᵐ[μ] fun y => f₁ 0 (y,t)) ∧
              ((fun y : B => a₀ y) =ᵐ[μ] fun y => fww₀ (y,t)) ∧
              ((fun y : B => a₁ y) =ᵐ[μ] fun y => fww₁ (y,t)) ∧
              pairGraph (WithLp.toLp 2 (ι s₀,ι s₁)) mid ∧
              pairGraph mid (WithLp.toLp 2 (ι a₀,ι a₁))) →
            ∃ (z : Fin 3 → L) (uww : L),
              (∀ j : Fin 3, ∀ᵐ t ∂dt,
                ((fun y : B => (C (z j t)).fst y) =ᵐ[μ] fun y => f₀ j (y,t)) ∧
                ((fun y : B => (C (z j t)).snd y) =ᵐ[μ] fun y => f₁ j (y,t))) ∧
              (∀ᵐ t ∂dt,
                ((fun y : B => (C (uww t)).fst y) =ᵐ[μ] fun y => fww₀ (y,t)) ∧
                ((fun y : B => (C (uww t)).snd y) =ᵐ[μ] fun y => fww₁ (y,t))) ∧
              let graphInput := z 0 - z 2 + uww;
              let driftTest := uww - z 2 + ((2 * κ : ℝ) : ℂ) • z 1 - ((κ ^ 2 : ℝ) : ℂ) • z 0;
              let test₀ := fun p : B × ℝ => fww₀ p - f₀ 2 p + (2 * κ) • f₀ 1 p - κ^2 • f₀ 0 p;
              let test₁ := fun p : B × ℝ => fww₁ p - f₁ 2 p + (2 * κ) • f₁ 1 p - κ^2 • f₁ 0 p;
              (∀ᵐ t ∂dt, (z 0 t,uww t) ∈ TB.graph) ∧
              (∀ᵐ a ∂ScalarModeMeasure, F graphInput a = (q a : ℂ) * F (z 0) a) ∧
              T0 graphInput = z 0 ∧ Tt graphInput = z 1 ∧ Ttt graphInput = z 2 ∧
              Tww graphInput = uww ∧ Bo graphInput = driftTest ∧
              ‖graphInput‖ ≤ ‖z 0‖ + ‖z 2‖ + ‖uww‖ ∧
              MemLp test₀ 2 (μ.prod dt) ∧ MemLp test₁ 2 (μ.prod dt) ∧
              ∀ (f : L) (gB₀ gB₁ g0₀ g0₁ : B × ℝ → Color),
                MemLp gB₀ 2 (μ.prod dt) → MemLp gB₁ 2 (μ.prod dt) →
                MemLp g0₀ 2 (μ.prod dt) → MemLp g0₁ 2 (μ.prod dt) →
                (∀ᵐ t ∂dt,
                  ((fun y : B => (C (Bop f t)).fst y) =ᵐ[μ] fun y => gB₀ (y,t)) ∧
                  ((fun y : B => (C (Bop f t)).snd y) =ᵐ[μ] fun y => gB₁ (y,t))) →
                (∀ᵐ t ∂dt,
                  ((fun y : B => (C (T0 f t)).fst y) =ᵐ[μ] fun y => g0₀ (y,t)) ∧
                  ((fun y : B => (C (T0 f t)).snd y) =ᵐ[μ] fun y => g0₁ (y,t))) →
                Integrable (fun p : B × ℝ => paired (gB₀ p) (gB₁ p) (f₀ 0 p) (f₁ 0 p)) (μ.prod dt) ∧
                Integrable (fun p : B × ℝ => paired (g0₀ p) (g0₁ p) (test₀ p) (test₁ p)) (μ.prod dt) ∧
                (∫ p : B × ℝ, paired (gB₀ p) (gB₁ p) (f₀ 0 p) (f₁ 0 p) ∂(μ.prod dt)) =
                  ∫ p : B × ℝ, paired (g0₀ p) (g0₁ p) (test₀ p) (test₁ p) ∂(μ.prod dt)
:= by

  classical
  intro K disk ν omega S e hν z₀ Kb B μ Color EndR EndH A hA hreg T V dt L paired
    b freq C ι _hIota hFreq hRot hClosed hSym W includePair pairGraph hModes TB hTB hFinite
    F q τ ang δ T0 Tt Ttt Tww Bop hT0 hTt hTtt hTww hBop κ Bo
    aTime bTime M ha hab hM f₀ f₁ hMeas hDeriv hLast hBound hZero fww₀ fww₁ hfww₀ hfww₁ hSlices
  letI : IsFiniteMeasure μ := patchedConeMeasure_isFinite Kb hν
  obtain ⟨uTime,z,hRead₀,hRead₁,hUTime,_hDerivTime,hModal,hTimePairing⟩ :=
    OriginalASDPhysicalColorPairsGiveTimeTestsInTheSameSpectralHilbertSpace.the_same_physical_color_pair_time_tests_are_in_the_actual_spectral_Hilbert_space
      K e (ν : ℝ) hν C hRot aTime bTime M ha hab hM f₀ f₁ hMeas hDeriv hLast hBound hZero
  have hZRead (j : Fin 3) : ∀ᵐ t ∂dt,
      ((fun y : B => (C (z j t)).fst y) =ᵐ[μ] fun y => f₀ j (y,t)) ∧
      ((fun y : B => (C (z j t)).snd y) =ᵐ[μ] fun y => f₁ j (y,t)) := by
    filter_upwards [(hUTime j).2.2.1] with t ht
    rw [ht]
    exact ⟨hRead₀ j t, hRead₁ j t⟩
  run_tac liftM (recordBoundary "ORIGINAL_TIME_WEAK_TESTS_AND_TWO_COLOR_READS")

  obtain ⟨U,_Ut,hU,_hUInv,_hUt,_hUtInv⟩ :=
    OriginalASDBoundaryColorL2HasItsActualTimeSlices.actual_boundary_color_product_L2_is_the_same_space_of_time_slices
      Kb (ν : ℝ) hν
  let w₀ := U (hfww₀.toLp fww₀)
  let w₁ := U (hfww₁.toLp fww₁)
  obtain ⟨uww, hUW⟩ := two_time_values_have_same_paired_read dt C w₀ w₁
  have hUWRead : ∀ᵐ t ∂dt,
      ((fun y : B => (C (uww t)).fst y) =ᵐ[μ] fun y => fww₀ (y,t)) ∧
      ((fun y : B => (C (uww t)).snd y) =ᵐ[μ] fun y => fww₁ (y,t)) := by
    filter_upwards [hUW,hU (hfww₀.toLp fww₀),hU (hfww₁.toLp fww₁),
      nested_color_values μ hfww₀.coeFn_toLp,nested_color_values μ hfww₁.coeFn_toLp]
      with t ht ht₀ ht₁ hg₀ hg₁
    rw [ht]
    refine ⟨?_, ?_⟩
    · filter_upwards [ht₀,hg₀] with y hy hg
      exact hy.trans hg
    · filter_upwards [ht₁,hg₁] with y hy hg
      exact hy.trans hg
  have hMidExists : ∀ᵐ t ∂dt, ∃ mid : W,
      pairGraph (includePair (z 0 t)) mid ∧ pairGraph mid (includePair (uww t)) := by
    filter_upwards [hSlices,hZRead 0,hUWRead] with t hSlice hZT hWT
    obtain ⟨s₀,s₁,a₀,a₁,mid,hs₀,hs₁,ha₀,ha₁,hin,hout⟩ := hSlice
    have eqs₀ : (C (z 0 t)).fst = s₀ := Lp.ext (hZT.1.trans hs₀.symm)
    have eqs₁ : (C (z 0 t)).snd = s₁ := Lp.ext (hZT.2.trans hs₁.symm)
    have eqa₀ : (C (uww t)).fst = a₀ := Lp.ext (hWT.1.trans ha₀.symm)
    have eqa₁ : (C (uww t)).snd = a₁ := Lp.ext (hWT.2.trans ha₁.symm)
    refine ⟨mid, ?_, ?_⟩
    · change pairGraph (WithLp.toLp 2 (ι (C (z 0 t)).fst, ι (C (z 0 t)).snd)) mid
      rw [eqs₀,eqs₁]
      exact hin
    · change pairGraph mid (WithLp.toLp 2 (ι (C (uww t)).fst, ι (C (uww t)).snd))
      rw [eqa₀,eqa₁]
      exact hout
  let mid (t : ℝ) : W :=
    if h : ∃ m : W, pairGraph (includePair (z 0 t)) m ∧ pairGraph m (includePair (uww t))
      then Classical.choose h else 0
  have hMid : ∀ᵐ t ∂dt,
      pairGraph (includePair (z 0 t)) (mid t) ∧ pairGraph (mid t) (includePair (uww t)) := by
    filter_upwards [hMidExists] with t ht
    have hm : mid t = Classical.choose ht := by exact dite_eq_left ht
    rw [hm]
    exact Classical.choose_spec ht
  run_tac liftM (recordBoundary "SAME_ANGULAR_VALUES_AND_PHYSICAL_MIDDLE_GRAPH")

  have hAngular :=
    OriginalASDPhysicalSquaredAngularTestsEnterTheSameFourierGreenGraph.the_same_physical_angular_square_tests_enter_the_original_cylinder_Green_graph
      V EndR EndH b freq e C ι T hFreq hRot hClosed hSym hModes TB hTB
  obtain ⟨hTBGraph,hFourier,hExact0,hExact1,hExact2,hExactW,hExactBo,hNorm,hSpectralPairing⟩ :=
    hAngular.2.2 hFinite δ T0 Tt Ttt Tww Bop hT0 hTt hTtt hTww hBop
      (z 0) (z 1) (z 2) uww
      (fun j ψ hψ hSupp => hModal b 0 j ψ hψ hSupp)
      (fun j ψ hψ hSupp => hModal b 1 j ψ hψ hSupp) mid hMid
  run_tac liftM (recordBoundary "ORIGINAL_NATIVE_SQUARE_AND_SPECTRAL_GREEN_IDENTITY")

  have hf₀ := actual_color_time_jets_memLp μ aTime bTime M hM f₀
    (fun j => (hMeas j).1) (fun j y t => (hDeriv j y t).1) (fun j y t => (hBound j y t).1)
    (fun y t ht => (hZero y t ht).1)
  have hf₁ := actual_color_time_jets_memLp μ aTime bTime M hM f₁
    (fun j => (hMeas j).2) (fun j y t => (hDeriv j y t).2) (fun j y t => (hBound j y t).2)
    (fun y t ht => (hZero y t ht).2)
  refine ⟨z,uww,hZRead,hUWRead,?_⟩
  intro graphInput driftTest test₀ test₁
  have hTest₀ : MemLp test₀ 2 (μ.prod dt) :=
    ((hfww₀.sub (hf₀ 2)).add ((hf₀ 1).const_smul (2 * κ))).sub ((hf₀ 0).const_smul (κ^2))
  have hTest₁ : MemLp test₁ 2 (μ.prod dt) :=
    ((hfww₁.sub (hf₁ 2)).add ((hf₁ 1).const_smul (2 * κ))).sub ((hf₁ 0).const_smul (κ^2))
  let unpair := (WithLp.prodContinuousLinearEquiv 2 ℝ EndR EndR).toContinuousLinearMap.comp
    C.toContinuousLinearEquiv.toContinuousLinearMap
  let P₀ : V →L[ℝ] EndR := (ContinuousLinearMap.fst ℝ EndR EndR).comp unpair
  let P₁ : V →L[ℝ] EndR := (ContinuousLinearMap.snd ℝ EndR EndR).comp unpair
  have hDrift₀ : ∀ᵐ t ∂dt,
      ((fun y : B => (C (driftTest t)).fst y) =ᵐ[μ] fun y => test₀ (y,t)) :=
    signed_time_color_read μ dt P₀ (2 * κ) (κ^2) uww (z 2) (z 1) (z 0)
      fww₀ (f₀ 2) (f₀ 1) (f₀ 0) (hUWRead.mono fun _ h => h.1)
      ((hZRead 2).mono fun _ h => h.1) ((hZRead 1).mono fun _ h => h.1) ((hZRead 0).mono fun _ h => h.1)
  have hDrift₁ : ∀ᵐ t ∂dt,
      ((fun y : B => (C (driftTest t)).snd y) =ᵐ[μ] fun y => test₁ (y,t)) :=
    signed_time_color_read μ dt P₁ (2 * κ) (κ^2) uww (z 2) (z 1) (z 0)
      fww₁ (f₁ 2) (f₁ 1) (f₁ 0) (hUWRead.mono fun _ h => h.2)
      ((hZRead 2).mono fun _ h => h.2) ((hZRead 1).mono fun _ h => h.2) ((hZRead 0).mono fun _ h => h.2)
  run_tac liftM (recordBoundary "SAME_SIGNED_TWO_COLOR_DRIFT_TEST_IN_PRODUCT_L2")
  refine ⟨hTBGraph,hFourier,hExact0,hExact1,hExact2,hExactW,hExactBo,hNorm,hTest₀,hTest₁,?_⟩
  intro f gB₀ gB₁ g0₀ g0₁ hgB₀ hgB₁ hg0₀ hg0₁ hgB hg0
  obtain ⟨hLeftInt,hLeft⟩ := hTimePairing gB₀ gB₁ (Bop f) hgB₀ hgB₁ hgB 0
  obtain ⟨hRightInt,hRight⟩ :=
    physical_time_inner_integral μ C hRot (T0 f) driftTest g0₀ g0₁ test₀ test₁
      hg0₀ hg0₁ hTest₀ hTest₁ hg0 (hDrift₀.and hDrift₁)
  exact ⟨hLeftInt,hRightInt,hLeft.symm.trans ((hSpectralPairing f).2.2.trans hRight)⟩

run_cmd recordBoundary "ORIGINAL_PHYSICAL_SPECTRAL_GREEN_PAIRING_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalColorAndAngularJetsGiveTheSameSpectralGreenPairing
