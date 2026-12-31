import KnotHolonomy.ProofExecution20261113.S4RoundL2Projection
import KnotHolonomy.ProofExecution20261113.S4PhysicalGaussianParametrixInitialIdentity
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Regular

noncomputable section
open MeasureTheory Set Filter Function KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped Topology InnerProductSpace NNReal ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4NativeParametrixStrongZeroAndResidualExtension

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B679:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f279f447beb9_B679_BOUNDARIES.log" .append (fun out => out.putStrLn message)
  else if (cwd.parent.bind fun path => path.fileName) == some "B679" then
    IO.FS.withFile "B679_RESIDENT_BOUNDARIES.log" .append (fun out => out.putStrLn message)

run_cmd recordBoundary "BEGIN"

private abbrev band : Set ℝ := Ioc 0 1
private abbrev rightZero : Filter ℝ := 𝓝[Ioi (0 : ℝ)] 0

private theorem eventually_band : ∀ᶠ t in rightZero, t ∈ band := by
  have hNear : Iio (1 : ℝ) ∈ rightZero :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [self_mem_nhdsWithin, hNear] with t ht h1
  exact ⟨ht, h1.le⟩

private theorem strong_limit_of_dense_uniform
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (D : Set H) (hDense : Dense D) (A : ℝ → H →L[ℂ] H) (M : ℝ) (hM : 0 ≤ M)
    (hBound : ∀ t ∈ band, ‖A t‖ ≤ M)
    (hTest : ∀ y ∈ D, Tendsto (fun t => A t y) rightZero (𝓝 y))
    (x : H) : Tendsto (fun t => A t x) rightZero (𝓝 x) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hM' : 0 < M + 1 := by positivity
  obtain ⟨y, hy, hyD⟩ := Metric.dense_iff.1 hDense x (ε / 2 / (M + 1)) (by positivity)
  change dist y x < ε / 2 / (M + 1) at hy
  rw [dist_comm] at hy
  have hApprox : dist x y * (M + 1) < ε / 2 := (lt_div_iff₀ hM').1 hy
  have hClose := Metric.tendsto_nhds.1 (hTest y hyD) (ε / 2) (by positivity)
  filter_upwards [eventually_band, hClose] with t ht hty
  have hStep : dist (A t x) (A t y) ≤ M * dist x y := by
    rw [dist_eq_norm, ← map_sub, dist_eq_norm]
    exact ((A t).le_opNorm (x - y)).trans
      (mul_le_mul_of_nonneg_right (hBound t ht) (norm_nonneg _))
  have ht1 := dist_triangle (A t x) (A t y) x
  have ht2 := dist_triangle (A t y) y x
  rw [dist_comm y x] at ht2
  change dist (A t y) y < ε / 2 at hty
  change dist (A t x) x < ε
  nlinarith only [hApprox, hStep, ht1, ht2, hty]

private theorem residual_limit
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (R : ℝ → H →L[ℂ] H) (C : ℝ) (m : ℕ) (hm : 0 < m)
    (hBound : ∀ t ∈ band, ‖R t‖ ≤ C * t ^ m) :
    Tendsto R rightZero (𝓝 0) := by
  have hId : Tendsto (fun t : ℝ => t) rightZero (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hC : Tendsto (fun _ : ℝ => C) rightZero (𝓝 C) := tendsto_const_nhds
  have hScalar : Tendsto (fun t : ℝ => C * t ^ m) rightZero (𝓝 0) := by
    simpa only [zero_pow (Nat.ne_of_gt hm), mul_zero] using hC.mul (hId.pow m)
  apply tendsto_iff_dist_tendsto_zero.2
  simp only [dist_zero_right]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hScalar
  filter_upwards [eventually_band] with t ht
  exact hBound t ht

private theorem extend_at_zero
    {Y : Type*} [TopologicalSpace Y] (f : ℝ → Y) (v : Y)
    (hCont : ContinuousOn f band) (hRight : Tendsto f rightZero (𝓝 v)) :
    ContinuousOn (fun t => if 0 < t then f t else v) (Icc (0 : ℝ) 1) := by
  let g := fun t : ℝ => if 0 < t then f t else v
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  · subst t
    have hI : Icc (0 : ℝ) 1 = insert 0 band := by
      ext s
      constructor
      · intro hs
        rcases eq_or_lt_of_le hs.1 with he | hp
        · exact Or.inl he.symm
        · exact Or.inr ⟨hp, hs.2⟩
      · intro hs
        rcases hs with he | hs
        · subst s
          exact ⟨le_rfl, zero_le_one⟩
        · exact ⟨hs.1.le, hs.2⟩
    rw [hI, continuousWithinAt_insert_self]
    change Tendsto g (𝓝[band] 0) (𝓝 (g 0))
    have hEq : f =ᶠ[𝓝[band] 0] g := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact ite_eq_left hs.1 |>.symm
    have hFine : 𝓝[band] 0 ≤ rightZero :=
      nhdsWithin_mono _ (fun _ hs => hs.1)
    simpa only [g, lt_irrefl, ite_false] using (hRight.mono_left hFine).congr' hEq
  · change Tendsto g (𝓝[Icc (0 : ℝ) 1] t) (𝓝 (g t))
    have hNear : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] t, 0 < s :=
      nhdsWithin_le_nhds (Ioi_mem_nhds hpos)
    have hFine : 𝓝[Icc (0 : ℝ) 1] t ≤ 𝓝[band] t := by
      apply le_inf nhdsWithin_le_nhds
      rw [Filter.le_principal_iff]
      filter_upwards [hNear, self_mem_nhdsWithin] with s hp hs
      exact ⟨hp, hs.2⟩
    have hEq : f =ᶠ[𝓝[Icc (0 : ℝ) 1] t] g := hNear.mono fun _ hp => (ite_eq_left hp).symm
    have hPos := ((hCont t ⟨hpos, ht.2⟩).mono_left hFine).congr' hEq
    simpa only [g, ite_eq_left hpos] using hPos

run_cmd recordBoundary "UNIFORM_STRONG_LIMIT_AND_TIME_EXTENSION"
section ProjectedTests

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [NormalSpace X] [SecondCountableTopology X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  (μ : Measure X) [IsFiniteMeasure μ] [μ.WeaklyRegular]

private theorem projected_tests_dense
    (P : X → F →L[ℂ] F) (cP : Continuous P) (hIdem : ∀ p v, P p (P p v) = P p v)
    (Q : Lp F 2 μ →L[ℂ] Lp F 2 μ)
    (hQ : ∀ f : Lp F 2 μ, (fun p : X => Q f p) =ᵐ[μ] fun p : X => P p (f p))
    (J : H →ₗᵢ[ℂ] Lp F 2 μ) (S : Lp F 2 μ →L[ℂ] H)
    (hJS : ∀ f, J (S f) = Q f) (hSJ : ∀ x, S (J x) = x) :
    Dense {x : H | ∃ f : ContinuousMap X F,
      (∀ p, P p (f p) = f p) ∧ ContinuousMap.toLp 2 μ ℂ f = J x} := by
  let intoL : ContinuousMap X F →L[ℂ] Lp F 2 μ := ContinuousMap.toLp 2 μ ℂ
  have hL : DenseRange (intoL : ContinuousMap X F →L[ℂ] Lp F 2 μ) :=
    ContinuousMap.toLp_denseRange F μ ℂ (by norm_num)
  have hS : Surjective S := fun x => ⟨J x, hSJ x⟩
  have hDense : DenseRange (fun f : ContinuousMap X F => S (intoL f)) :=
    hS.denseRange.comp hL S.continuous
  refine hDense.mono ?_
  rintro x ⟨f, rfl⟩
  let g : ContinuousMap X F := ⟨fun p => P p (f p), cP.clm_apply f.continuous⟩
  refine ⟨g, fun p => hIdem p (f p), ?_⟩
  change intoL g = J (S (intoL f))
  rw [hJS]
  have hf : (fun p => intoL f p) =ᵐ[μ] f := ContinuousMap.coeFn_toLp μ f
  have hg : (fun p => intoL g p) =ᵐ[μ] g := ContinuousMap.coeFn_toLp μ g
  apply Lp.ext
  filter_upwards [hQ (intoL f), hf, hg] with p hp hfp hgp
  rw [hgp, hp, hfp]
  rfl

end ProjectedTests

run_cmd recordBoundary "PROJECTED_CONTINUOUS_TEST_DENSITY"
section TestLimit

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  [SecondCountableTopology X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  (μ : Measure X) [IsFiniteMeasure μ]

private theorem test_limit_of_integral_readouts
    (K : ℝ → X × X → F →L[ℂ] F)
    (J : H →ₗᵢ[ℂ] Lp F 2 μ) (A : ℝ → H →L[ℂ] H)
    (x : H) (f : ContinuousMap X F) (Ft : ℝ → ContinuousMap X F)
    (hFx : ContinuousMap.toLp 2 μ ℂ f = J x)
    (hFt : ∀ t ∈ band, ∀ p, Ft t p = ∫ y, K t (p,y) (f y) ∂μ)
    (hRead : ∀ t ∈ band, ∃ g : ContinuousMap X F,
      (∀ p, g p = ∫ y, K t (p,y) (J x y) ∂μ) ∧
      ContinuousMap.toLp 2 μ ℂ g = J (A t x))
    (hStrong : Tendsto (fun t => ContinuousMap.toLp 2 μ ℂ (Ft t)) rightZero
      (𝓝 (ContinuousMap.toLp 2 μ ℂ f))) :
    Tendsto (fun t => A t x) rightZero (𝓝 x) := by
  have hf : (fun y => J x y) =ᵐ[μ] f := by
    rw [← hFx]
    exact ContinuousMap.coeFn_toLp μ f
  have hEqual : (fun t => ContinuousMap.toLp 2 μ ℂ (Ft t)) =ᶠ[rightZero]
      (fun t => J (A t x)) := by
    filter_upwards [eventually_band] with t ht
    obtain ⟨g, hg, hgRead⟩ := hRead t ht
    have he : Ft t = g := by
      apply ContinuousMap.ext
      intro p
      rw [hFt t ht p, hg p]
      apply integral_congr_ae
      filter_upwards [hf] with y hy
      rw [hy]
    exact (congrArg (ContinuousMap.toLp 2 μ ℂ) he).trans hgRead
  have hJ : Tendsto (J ∘ (fun t : ℝ => A t x)) rightZero (𝓝 (J x)) := by
    rw [← hFx]
    exact hStrong.congr' hEqual
  exact (J.isometry.tendsto_nhds_iff (g := fun t : ℝ => A t x)).2 hJ

end TestLimit

run_cmd recordBoundary "EXACT_TEST_STRONG_LIMIT_FROM_INTEGRAL_READOUT"

local instance : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
local instance : BorelSpace S4 := S4RoundVolume.borelSpace
private abbrev μ := S4RoundVolume.roundVolume
local instance : IsFiniteMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1

private def exactStrongZeroClaim : Prop :=
    letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
    letI : BorelSpace S4 := S4RoundVolume.borelSpace
    let μ := S4RoundVolume.roundVolume
    letI : IsFiniteMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
    let d := fun (w : S4 × S4) => InnerProductGeometry.angle (w.2 : E5) (w.1 : E5)
    let gauss := fun (t : ℝ) (w : S4 × S4) =>
      ((4 * Real.pi * t) ^ 2)⁻¹ * Real.exp (-(d w ^ 2) / (4 * t))
    ∀ (n : ℕ),
    let F := EuclideanSpace ℂ (Fin (n+n))
    let M := F →L[ℂ] F
    ∀ (P : S4 → M) (K : ℝ → S4 × S4 → M) (U : S4 × S4 → M),
      (∀ (p : S4), Nonempty (E4 ≃ₗᵢ[ℝ] (ℝ ∙ (p : E5))ᗮ)) →
      (∀ v : F, Continuous (fun w : S4 × S4 => U w v)) →
      (∀ p : S4, U (p,p) = P p) →
      (∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ v : F,
        Continuous (fun w : S4 × S4 => K t w v)) →
      ∀ (C : ℝ), 0 ≤ C →
      (∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ (w : S4 × S4) (v : F),
        ‖K t w v‖ ≤ C * gauss t w * ‖v‖ ∧
        ‖K t w v - gauss t w • U w v‖ ≤ C * t * gauss t w * ‖v‖) →
      ∀ (cP : Continuous P) (bP : ∀ p v, ‖P p v‖ ≤ ‖v‖),
        (∀ p v, P p (P p v) = P p v) →
      let L := Lp F 2 μ;
      let Q := S4RoundL2Projection.roundL2FieldOperator (n+n) P cP bP;
      let band := Ioc (0 : ℝ) 1;
      ∀ (H : Type u) [NormedAddCommGroup H] [NormedSpace ℂ H]
        (J : H →ₗᵢ[ℂ] L) (S : L →L[ℂ] H),
        (∀ f : L, J (S f) = Q f) → (∀ x : H, S (J x) = x) →
      ∀ (A R : ℝ → H →L[ℂ] H),
        ContinuousOn A band → ContinuousOn R band →
        (∀ t ∈ band, ∀ x : H, ∃ g : ContinuousMap S4 F,
          (∀ p : S4,
            Integrable (fun y : S4 => K t (p,y) (J x y)) μ ∧
              g p = (∫ y : S4, K t (p,y) (J x y) ∂μ)) ∧
          ContinuousMap.toLp 2 μ ℂ g = J (A t x)) →
      ∀ (M₀ C₀ : ℝ) (m : ℕ), 0 ≤ M₀ → 0 ≤ C₀ → 0 < m →
        (∀ t ∈ band, ‖A t‖ ≤ M₀ ∧ ‖R t‖ ≤ C₀ * t ^ m) →
      let U₀ := fun t : ℝ => if 0 < t then A t else ContinuousLinearMap.id ℂ H;
      let R₀ := fun t : ℝ => if 0 < t then R t else 0;
      Dense {x : H | ∃ f : ContinuousMap S4 F,
        (∀ p : S4, P p (f p) = f p) ∧ ContinuousMap.toLp 2 μ ℂ f = J x} ∧
      U₀ 0 = ContinuousLinearMap.id ℂ H ∧ R₀ 0 = 0 ∧
      (∀ x : H, Tendsto (fun t : ℝ => A t x) (𝓝[Ioi 0] 0) (𝓝 x)) ∧
      Tendsto R (𝓝[Ioi 0] 0) (𝓝 0) ∧
      (∀ x : H, ContinuousOn (fun t : ℝ => U₀ t x) (Icc (0 : ℝ) 1)) ∧
      ContinuousOn R₀ (Icc (0 : ℝ) 1)

theorem original_parametrix_and_residual_have_the_same_native_strong_values_at_zero :
    exactStrongZeroClaim.{u} := by
  unfold exactStrongZeroClaim
  dsimp only
  intro n P K U hExp hU hDiag hK C hC hApprox cP bP hIdem H _ _ J S hJS hSJ
  intro A R hA hR hRead M₀ C₀ m hM₀ _ hm hBound
  let D : Set H := {x : H | ∃ f : ContinuousMap S4 (EuclideanSpace ℂ (Fin (n+n))),
    (∀ p : S4, P p (f p) = f p) ∧ ContinuousMap.toLp 2 μ ℂ f = J x}
  have hDense : Dense D :=
    projected_tests_dense μ P cP hIdem (S4RoundL2Projection.roundL2FieldOperator (n+n) P cP bP)
      (S4RoundL2Projection.roundL2FieldOperator_value (n+n) P cP bP) J S hJS hSJ
  have hTest (x : H) (hx : x ∈ D) : Tendsto (fun t => A t x) rightZero (𝓝 x) := by
    obtain ⟨f, hfP, hfJ⟩ := hx
    obtain ⟨Ft, hFt, _, _, hStrong⟩ :=
      S4PhysicalGaussianParametrixInitialIdentity.original_finite_physical_gaussian_parametrix_converges_in_native_l2
        n P K U hExp hU hDiag hK C hC hApprox f hfP
    refine test_limit_of_integral_readouts μ K J A x f Ft hfJ (fun t ht p => (hFt t ht.1 ht.2 p).2)
      ?_ hStrong
    intro t ht
    obtain ⟨g, hg, hgJ⟩ := hRead t ht x
    exact ⟨g, fun p => (hg p).2, hgJ⟩
  have hStrong (x : H) : Tendsto (fun t => A t x) rightZero (𝓝 x) :=
    strong_limit_of_dense_uniform D hDense A M₀ hM₀ (fun t ht => (hBound t ht).1) hTest x
  have hResidual : Tendsto R rightZero (𝓝 0) :=
    residual_limit R C₀ m hm (fun t ht => (hBound t ht).2)
  refine ⟨hDense, by simp, by simp, hStrong, hResidual, ?_, extend_at_zero R 0 hR hResidual⟩
  intro x
  have hAx : ContinuousOn (fun t => A t x) band := hA.clm_apply continuousOn_const
  have hExt := extend_at_zero (fun t => A t x) x hAx (hStrong x)
  have hValue (t : ℝ) :
      (if 0 < t then A t else ContinuousLinearMap.id ℂ H) x = if 0 < t then A t x else x := by
    by_cases ht : 0 < t <;> simp [ht]
  simpa only [hValue] using hExt

run_cmd recordBoundary "B228_B668_NATIVE_STRONG_ZERO_AND_RESIDUAL_EXTENSION"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeParametrixStrongZeroAndResidualExtension
