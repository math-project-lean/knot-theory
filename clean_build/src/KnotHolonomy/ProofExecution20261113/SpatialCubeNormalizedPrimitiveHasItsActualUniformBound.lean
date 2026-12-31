import KnotHolonomy.ProofExecution20261113.SpatialScalarSecondOrderLpControlsItsActualUniformValue
import KnotHolonomy.ProofExecution20261113.SpatialCubeMeanControlsItsActualScalarOscillation

noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal BigOperators SchwartzMap Laplacian
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.SpatialCubeNormalizedPrimitiveHasItsActualUniformBound

def ExpectedWholeB2411 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let μ := (volume : Measure E)
  let basis := EuclideanSpace.basisFun (Fin 3) ℝ
  let D := fun (i : Fin 3) (f : E → ℝ) (x : E) => fderiv ℝ f x (basis i)
  ∀ r : ℝ, 0 < r →
    let Q := {x : E | ∀ i : Fin 3, x i ∈ Icc (-r) r}
    ∀ (A : Set E) (χ : E → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ Q → (∀ x ∈ A, χ x = 1) →
      ∃ C : ℝ, 0 < C ∧
        ∀ f : E → ℝ, ContDiff ℝ ∞ f →
          let avg := (∫ z in Q, f z ∂μ) / (μ Q).toReal
          ∀ x ∈ A, ‖f x - avg‖ ≤ C *
            (Real.sqrt (∑ i : Fin 3, ∫ z in Q, ‖D i f z‖ ^ 2 ∂μ) +
             Real.sqrt (∑ i : Fin 3, ∫ z in Q, ‖D i (D i f) z‖ ^ 2 ∂μ))


open Filter Function
open scoped Topology LineDeriv InnerProductSpace

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev axes := EuclideanSpace.basisFun (Fin 3) ℝ
private abbrev partialRead (i : Fin 3) (f : E3 → ℝ) (x : E3) : ℝ :=
  fderiv ℝ f x (axes i)
private abbrev cube (r : ℝ) : Set E3 := {x | ∀ i : Fin 3, x i ∈ Icc (-r) r}

private theorem cube_isCompact (r : ℝ) : IsCompact (cube r) := by
  let B : Set (Fin 3 → ℝ) := {v | ∀ i : Fin 3, v i ∈ Icc (-r) r}
  have hB : IsCompact B := isCompact_pi_infinite fun _ => isCompact_Icc
  have hImage : (WithLp.toLp 2 : (Fin 3 → ℝ) → E3) '' B = cube r := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact hv
    · intro hx
      exact ⟨WithLp.ofLp x, hx, WithLp.toLp_ofLp 2 x⟩
  rw [← hImage]
  exact hB.image (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ))

private theorem partial_smooth {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (partialRead i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem partial_tsupport_subset (i : Fin 3) (f : E3 → ℝ) :
    tsupport (partialRead i f) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ (axes i)

private theorem continuous_compact_bound {f : E3 → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) : ∃ M : ℝ, 0 < M ∧ ∀ x, ‖f x‖ ≤ M := by
  obtain ⟨m, hm⟩ := hfc.isCompact.exists_bound_of_continuousOn hf.continuousOn
  let M := max m 1
  refine ⟨M, zero_lt_one.trans_le (le_max_right _ _), fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hm x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact zero_le_one.trans (le_max_right _ _)

private theorem cutoff_uniform_bounds {χ : E3 → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) :
    ∃ M : ℝ, 0 < M ∧ (∀ x, ‖χ x‖ ≤ M) ∧
      (∀ i x, ‖partialRead i χ x‖ ≤ M) ∧
      (∀ i x, ‖partialRead i (partialRead i χ) x‖ ≤ M) := by
  obtain ⟨m, hm, hχm⟩ := continuous_compact_bound hχ.continuous hχc
  have hComp (i : Fin 3) : HasCompactSupport (partialRead i χ) := hχc.fderiv_apply ℝ (axes i)
  choose a ha haBound using fun i : Fin 3 =>
    continuous_compact_bound (partial_smooth hχ i).continuous (hComp i)
  choose b hb hbBound using fun i : Fin 3 =>
    continuous_compact_bound (partial_smooth (partial_smooth hχ i) i).continuous
      ((hComp i).fderiv_apply ℝ (axes i))
  let A := ∑ i : Fin 3, a i
  let B := ∑ i : Fin 3, b i
  let M := m + A + B
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => (ha i).le
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => (hb i).le
  have hMa : ∀ i, a i ≤ A := fun i =>
    Finset.single_le_sum (fun j _ => (ha j).le) (Finset.mem_univ i)
  have hMb : ∀ i, b i ≤ B := fun i =>
    Finset.single_le_sum (fun j _ => (hb j).le) (Finset.mem_univ i)
  refine ⟨M, by dsimp only [M]; linarith, ?_, ?_, ?_⟩
  · intro x
    exact (hχm x).trans (by dsimp only [M]; linarith)
  · intro i x
    exact ((haBound i x).trans (hMa i)).trans (by dsimp only [M]; linarith)
  · intro i x
    exact ((hbBound i x).trans (hMb i)).trans (by dsimp only [M]; linarith)

private theorem partial_mul {f g : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin 3) :
    partialRead i (fun x => f x * g x) =
      fun x => f x * partialRead i g x + partialRead i f x * g x := by
  funext x
  change fderiv ℝ (fun z => f z * g z) x (axes i) =
    f x * fderiv ℝ g x (axes i) + fderiv ℝ f x (axes i) * g x
  rw [fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  simp only [add_apply, smul_apply, smul_eq_mul, mul_comm (g x)]

private theorem second_partial_mul {f g : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin 3) (x : E3) :
    partialRead i (partialRead i (fun z => f z * g z)) x =
      f x * partialRead i (partialRead i g) x + 2 * (partialRead i f x * partialRead i g x) +
        partialRead i (partialRead i f) x * g x := by
  let P := fun z => f z * partialRead i g z
  let Q := fun z => partialRead i f z * g z
  have hP : ContDiff ℝ ∞ P := hf.mul (partial_smooth hg i)
  have hQ : ContDiff ℝ ∞ Q := (partial_smooth hf i).mul hg
  have hSplit : partialRead i (fun z => P z + Q z) x = partialRead i P x + partialRead i Q x := by
    change fderiv ℝ (fun z => P z + Q z) x (axes i) = _
    rw [fderiv_fun_add (hP.differentiable (by simp) x) (hQ.differentiable (by simp) x)]
    rfl
  have hPValue : partialRead i P x =
      f x * partialRead i (partialRead i g) x + partialRead i f x * partialRead i g x :=
    congrFun (partial_mul hf (partial_smooth hg i) i) x
  have hQValue : partialRead i Q x =
      partialRead i f x * partialRead i g x + partialRead i (partialRead i f) x * g x :=
    congrFun (partial_mul (partial_smooth hf i) hg i) x
  rw [partial_mul hf hg i]
  change partialRead i (fun z => P z + Q z) x = _
  rw [hSplit, hPValue, hQValue]
  ring

private theorem schwartz_laplacian_read (s : 𝓢(E3, ℝ)) (x : E3) :
    (Δ s) x = ∑ i : Fin 3, partialRead i (partialRead i (s : E3 → ℝ)) x := by
  have hLine (i : Fin 3) : ((∂_{axes i} s : 𝓢(E3, ℝ)) : E3 → ℝ) = partialRead i s :=
    funext fun z => SchwartzMap.lineDerivOp_apply_eq_fderiv (axes i) s z
  rw [SchwartzMap.laplacian_eq_sum axes]
  simp only [_root_.sum_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, hLine, partialRead]

private theorem lp_schwartz_sq_restrict (s : 𝓢(E3, ℝ)) {Q : Set E3}
    (hZero : ∀ x ∉ Q, s x = 0) :
    ‖s.toLp 2 (volume : Measure E3)‖ ^ 2 = ∫ x in Q, ‖s x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  calc
    _ = ∫ x, ‖s x‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [s.coeFn_toLp 2 (volume : Measure E3)] with x hx
      rw [hx, real_inner_self_eq_norm_sq]
    _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hZero x hx])).symm

private theorem lp_schwartz_le_of_density (s : 𝓢(E3, ℝ)) {Q : Set E3} (hQ : IsCompact Q)
    (hZero : ∀ x ∉ Q, s x = 0) (ρ : E3 → ℝ) (hρ : IntegrableOn ρ Q)
    (hρ₀ : ∀ x ∈ Q, 0 ≤ ρ x) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x ∈ Q, ‖s x‖ ≤ M * Real.sqrt (ρ x)) :
    ‖s.toLp 2 (volume : Measure E3)‖ ≤ M * Real.sqrt (∫ x in Q, ρ x) := by
  have hPos : 0 ≤ ∫ x in Q, ρ x := setIntegral_nonneg hQ.measurableSet hρ₀
  apply le_of_sq_le_sq _ (mul_nonneg hM (Real.sqrt_nonneg _))
  rw [lp_schwartz_sq_restrict s hZero, mul_pow, Real.sq_sqrt hPos, ← integral_const_mul]
  have hs : IntegrableOn (fun x => ‖s x‖ ^ 2) Q :=
    (s.continuous.norm.pow 2).continuousOn.integrableOn_compact hQ
  refine integral_mono_ae hs (hρ.const_mul _) ?_
  filter_upwards [ae_restrict_mem hQ.measurableSet] with x hx
  calc
    ‖s x‖ ^ 2 ≤ (M * Real.sqrt (ρ x)) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (Real.sqrt_nonneg _))).2 (h x hx)
    _ = M ^ 2 * ρ x := by rw [mul_pow, Real.sq_sqrt (hρ₀ x hx)]

private theorem four_term_bound (a b c p q t M S : ℝ) (hM : 0 ≤ M)
    (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (hc : ‖c‖ ≤ M)
    (hp : ‖p‖ ≤ S) (hq : ‖q‖ ≤ S) (ht : ‖t‖ ≤ S) :
    ‖a * p + 2 * (b * q) + c * t‖ ≤ 4 * M * S := by
  calc
    _ ≤ (‖a * p‖ + ‖2 * (b * q)‖) + ‖c * t‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = (‖a‖ * ‖p‖ + 2 * (‖b‖ * ‖q‖)) + ‖c‖ * ‖t‖ := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    _ ≤ (M * S + 2 * (M * S)) + M * S := by
      refine add_le_add (add_le_add ?_ ?_) ?_
      · exact mul_le_mul ha hp (norm_nonneg _) hM
      · exact mul_le_mul_of_nonneg_left (mul_le_mul hb hq (norm_nonneg _) hM) (by norm_num)
      · exact mul_le_mul hc ht (norm_nonneg _) hM
    _ = _ := by ring

private theorem sqrt_three_le (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.sqrt (a + b + c) ≤ Real.sqrt a + Real.sqrt b + Real.sqrt c := by
  have hA := Real.sq_sqrt ha
  have hB := Real.sq_sqrt hb
  have hC := Real.sq_sqrt hc
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  nlinarith only [hA, hB, hC, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b),
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg c),
    mul_nonneg (Real.sqrt_nonneg b) (Real.sqrt_nonneg c)]

/-- The same cube mean controls the uniform value of the cutoff-normalized primitive. -/
theorem the_spatial_cube_normalized_primitive_has_its_actual_uniform_bound :
    ExpectedWholeB2411 := by
  intro r hr Q A χ hχ hχc hSupp hOne
  obtain ⟨S, hS, _, hSobolev⟩ :=
    SpatialScalarSecondOrderLpControlsItsActualUniformValue.spatial_scalar_second_order_lp_controls_its_actual_uniform_value
  obtain ⟨M, hM, hχM, hFirstM, hSecondM⟩ := cutoff_uniform_bounds hχ hχc
  let P := Real.sqrt (12 * r ^ 2)
  let C := S * (13 * M) * (P + 1)
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  refine ⟨C, mul_pos (mul_pos hS (mul_pos (by norm_num) hM)) (by positivity), ?_⟩
  intro f hf avg x hx
  have hQ : IsCompact Q := cube_isCompact r
  let ν := (volume : Measure E3).restrict Q
  let t (z : E3) := f z - avg
  let u (z : E3) := χ z * t z
  have ht : ContDiff ℝ ∞ t := hf.sub contDiff_const
  have hu : ContDiff ℝ ∞ u := hχ.mul ht
  have huc : HasCompactSupport u := hχc.mul_right
  have hSuppU : tsupport u ⊆ Q := tsupport_mul_subset_left.trans hSupp
  let s : 𝓢(E3, ℝ) := huc.toSchwartzMap hu
  have hRead : (s : E3 → ℝ) = u := rfl
  have hAt : s x = t x := by change χ x * t x = t x; rw [hOne x hx, one_mul]
  have hTFirst (i : Fin 3) : partialRead i t = partialRead i f := by
    funext z
    exact DFunLike.congr_fun (fderiv_sub_const (𝕜 := ℝ) (f := f) (x := z) avg) (axes i)
  let V0 (z : E3) := ‖t z‖ ^ 2
  let V1 (z : E3) := ∑ i : Fin 3, ‖partialRead i f z‖ ^ 2
  let V2 (z : E3) := ∑ i : Fin 3, ‖partialRead i (partialRead i f) z‖ ^ 2
  let ρ (z : E3) := V0 z + V1 z + V2 z
  let B0 := ∫ z, V0 z ∂ν
  let B1 := ∑ i : Fin 3, ∫ z, ‖partialRead i f z‖ ^ 2 ∂ν
  let B2 := ∑ i : Fin 3, ∫ z, ‖partialRead i (partialRead i f) z‖ ^ 2 ∂ν
  have h0 (z : E3) : 0 ≤ V0 z := sq_nonneg _
  have h1 (z : E3) : 0 ≤ V1 z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 (z : E3) : 0 ≤ V2 z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hρ₀ (z : E3) : 0 ≤ ρ z := add_nonneg (add_nonneg (h0 z) (h1 z)) (h2 z)
  have hB0 : 0 ≤ B0 := integral_nonneg h0
  have hB1 : 0 ≤ B1 := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hB2 : 0 ≤ B2 := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hInt0 : Integrable V0 ν := (ht.continuous.norm.pow 2).continuousOn.integrableOn_compact hQ
  have hInt1 (i : Fin 3) : Integrable (fun z => ‖partialRead i f z‖ ^ 2) ν :=
    ((partial_smooth hf i).continuous.norm.pow 2).continuousOn.integrableOn_compact hQ
  have hInt2 (i : Fin 3) : Integrable (fun z => ‖partialRead i (partialRead i f) z‖ ^ 2) ν :=
    ((partial_smooth (partial_smooth hf i) i).continuous.norm.pow 2).continuousOn.integrableOn_compact hQ
  have hIV1 : Integrable V1 ν := integrable_finsetSum Finset.univ (fun i _ => hInt1 i)
  have hIV2 : Integrable V2 ν := integrable_finsetSum Finset.univ (fun i _ => hInt2 i)
  have hIρ : Integrable ρ ν := (hInt0.add hIV1).add hIV2
  have hIntegral : (∫ z, ρ z ∂ν) = B0 + B1 + B2 := by
    have h1Eq : (∫ z, V1 z ∂ν) = B1 := integral_finsetSum _ (fun i _ => hInt1 i)
    have h2Eq : (∫ z, V2 z ∂ν) = B2 := integral_finsetSum _ (fun i _ => hInt2 i)
    calc
      (∫ z, ρ z ∂ν) = (∫ z, (V0 + V1) z ∂ν) + ∫ z, V2 z ∂ν :=
        integral_add (hInt0.add hIV1) hIV2
      _ = (B0 + (∫ z, V1 z ∂ν)) + ∫ z, V2 z ∂ν :=
        congrArg (· + ∫ z, V2 z ∂ν) (integral_add hInt0 hIV1)
      _ = B0 + B1 + B2 := congrArg₂ (fun a b => B0 + a + b) h1Eq h2Eq
  have hPoint0 (z : E3) : ‖t z‖ ≤ Real.sqrt (ρ z) :=
    Real.le_sqrt_of_sq_le (by change V0 z ≤ ρ z; dsimp only [ρ]; linarith [h1 z, h2 z])
  have hPoint1 (i : Fin 3) (z : E3) : ‖partialRead i f z‖ ≤ Real.sqrt (ρ z) := by
    apply Real.le_sqrt_of_sq_le
    have hI : ‖partialRead i f z‖ ^ 2 ≤ V1 z :=
      Finset.single_le_sum (fun k _ => sq_nonneg ‖partialRead k f z‖) (Finset.mem_univ i)
    exact hI.trans (by dsimp only [ρ]; linarith [h0 z, h2 z])
  have hPoint2 (i : Fin 3) (z : E3) :
      ‖partialRead i (partialRead i f) z‖ ≤ Real.sqrt (ρ z) := by
    apply Real.le_sqrt_of_sq_le
    have hI : ‖partialRead i (partialRead i f) z‖ ^ 2 ≤ V2 z :=
      Finset.single_le_sum (fun k _ => sq_nonneg ‖partialRead k (partialRead k f) z‖) (Finset.mem_univ i)
    exact hI.trans (by dsimp only [ρ]; linarith [h0 z, h1 z])
  have hZero (z : E3) (hz : z ∉ Q) : s z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hzU => hz (hSuppU hzU))
  have hLap (z : E3) : (Δ s) z = ∑ i : Fin 3, partialRead i (partialRead i u) z := by
    rw [schwartz_laplacian_read, hRead]
  have hZeroLap (z : E3) (hz : z ∉ Q) : (Δ s) z = 0 := by
    rw [hLap]
    apply Finset.sum_eq_zero
    intro i _
    have hSub : tsupport (partialRead i (partialRead i u)) ⊆ Q :=
      (partial_tsupport_subset i _).trans ((partial_tsupport_subset i _).trans hSuppU)
    exact image_eq_zero_of_notMem_tsupport (fun hs => hz (hSub hs))
  have hValuePt (z : E3) : ‖s z‖ ≤ M * Real.sqrt (ρ z) := by
    change ‖χ z * t z‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hχM z) (hPoint0 z) (norm_nonneg _) hM.le
  have hLapPt (z : E3) : ‖(Δ s) z‖ ≤ (12 * M) * Real.sqrt (ρ z) := by
    rw [hLap]
    calc
      _ ≤ ∑ i : Fin 3, ‖partialRead i (partialRead i u) z‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin 3, (4 * M * Real.sqrt (ρ z)) := by
        apply Finset.sum_le_sum
        intro i _
        change ‖partialRead i (partialRead i (fun y => χ y * t y)) z‖ ≤ _
        rw [second_partial_mul hχ ht, hTFirst i]
        exact four_term_bound _ _ _ _ _ _ _ _ hM.le
          (hχM z) (hFirstM i z) (hSecondM i z) (hPoint2 i z) (hPoint1 i z) (hPoint0 z)
      _ = _ := by simp only [Fin.sum_univ_three]; ring
  have hUlp := lp_schwartz_le_of_density s hQ hZero ρ hIρ (fun z _ => hρ₀ z) hM.le
    (fun z _ => hValuePt z)
  have hLapLp := lp_schwartz_le_of_density (Δ s) hQ hZeroLap ρ hIρ (fun z _ => hρ₀ z)
    (mul_nonneg (by norm_num) hM.le) (fun z _ => hLapPt z)
  rw [hIntegral] at hUlp hLapLp
  have hPoincare : B0 ≤ (12 * r ^ 2) * B1 :=
    (SpatialCubeMeanControlsItsActualScalarOscillation.the_spatial_cube_mean_controls_its_actual_scalar_oscillation
      r hr f (hf.of_le (by simp))).2
  have hSqrt0 : Real.sqrt B0 ≤ P * Real.sqrt B1 :=
    (Real.sqrt_le_sqrt hPoincare).trans_eq (Real.sqrt_mul (by positivity) B1)
  have hSqrt : Real.sqrt (B0 + B1 + B2) ≤ (P + 1) * (Real.sqrt B1 + Real.sqrt B2) := by
    refine (sqrt_three_le B0 B1 B2 hB0 hB1 hB2).trans ?_
    nlinarith only [hSqrt0, mul_nonneg hP (Real.sqrt_nonneg B2)]
  have hSob := hSobolev s x
  have hNorm : ‖s.toLp 2 (volume : Measure E3)‖ + ‖(Δ s).toLp 2 (volume : Measure E3)‖ ≤
      (13 * M) * Real.sqrt (B0 + B1 + B2) := by
    linarith only [hUlp, hLapLp]
  calc
    ‖f x - avg‖ = ‖s x‖ := by rw [hAt]
    _ ≤ S * (‖s.toLp 2 (volume : Measure E3)‖ + ‖(Δ s).toLp 2 (volume : Measure E3)‖) := hSob
    _ ≤ S * ((13 * M) * Real.sqrt (B0 + B1 + B2)) := mul_le_mul_of_nonneg_left hNorm hS.le
    _ ≤ S * ((13 * M) * ((P + 1) * (Real.sqrt B1 + Real.sqrt B2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSqrt
        (mul_nonneg (by norm_num) hM.le)) hS.le
    _ = C * (Real.sqrt B1 + Real.sqrt B2) := by dsimp only [C]; ring

end KnotHolonomy.ProofExecution20261113.SpatialCubeNormalizedPrimitiveHasItsActualUniformBound
