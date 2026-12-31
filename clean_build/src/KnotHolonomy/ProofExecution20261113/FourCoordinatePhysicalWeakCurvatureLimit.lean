import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalCoulombNormalization
import KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalWeakL6TestConvergence
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalWeakCurvatureLimit

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric KnotHolonomy.FullContracts20261013 MeasureTheory Set Filter
open scoped _root_.Topology ENNReal BigOperators BoundedContinuousFunction

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B442:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_5ed048670774_B442_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B442" then
    IO.FS.withFile "B442_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev l6 {ν : Measure E4} (f : E4 → ℝ) : ℝ := (eLpNorm f 6 ν).toReal

private abbrev dualExp : ℝ≥0∞ := 6 / 5

private theorem one_le_dualExp : 1 ≤ dualExp := by
  change (1 : ℝ≥0∞) ≤ 6 / 5
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))).2
  norm_num

private def compactExtension (K : Set E4) (f : K →ᵇ ℝ) (x : E4) : ℝ :=
  @dite ℝ (x ∈ K) (Classical.propDecidable (x ∈ K)) (fun hx => f ⟨x, hx⟩) (fun _ => 0)

private theorem compactExtension_measurable {K : Set E4} (hK : MeasurableSet K) (f : K →ᵇ ℝ) :
    Measurable (compactExtension K f) := by
  have hEmbed := MeasurableEmbedding.subtype_coe hK
  have hMeas : Measurable (Function.extend (Subtype.val : K → E4) (fun y : K => f y) (fun _ => 0)) :=
    hEmbed.measurable_extend f.continuous.measurable measurable_const
  have hEq : Function.extend (Subtype.val : K → E4) (fun y : K => f y) (fun _ => 0) =
      compactExtension K f := by
    funext x
    by_cases hx : x ∈ K
    · simpa only [compactExtension, dite_eq_left hx] using
        hEmbed.injective.extend_apply (fun y : K => f y) (fun _ : E4 => (0 : ℝ)) ⟨x, hx⟩
    · have hOutside : ¬ ∃ y : K, (y : E4) = x := by
        rintro ⟨y, rfl⟩
        exact hx y.property
      rw [Function.extend_apply' _ _ _ hOutside]
      simp only [compactExtension, dite_eq_right hx]
  exact hEq ▸ hMeas

private theorem bounded_raw_component {μ : Measure E4} {K : Set E4}
    (hK : MeasurableSet K) {a : E4 → ℝ} (f : K →ᵇ ℝ) {M : ℝ}
    (hRep : ∀ᵐ x ∂(μ.restrict K), ∀ hx : x ∈ K, f ⟨x, hx⟩ = a x)
    (hBound : ∀ x : K, ‖f x‖ ≤ M) :
    AEStronglyMeasurable a (μ.restrict K) ∧ ∀ᵐ x ∂(μ.restrict K), ‖a x‖ ≤ M := by
  have hMem := ae_restrict_mem (μ := μ) hK
  have hEq : compactExtension K f =ᵐ[μ.restrict K] a := by
    filter_upwards [hMem, hRep] with x hx hMatch
    simpa only [compactExtension, dite_eq_left hx] using hMatch hx
  refine ⟨(compactExtension_measurable hK f).aestronglyMeasurable.congr hEq, ?_⟩
  filter_upwards [hMem, hRep] with x hx hMatch
  exact hMatch hx ▸ hBound ⟨x, hx⟩

run_cmd recordBoundary "SAME_RAW_COMPACT_REPRESENTATIVES_READY"

private abbrev weight {m : ℕ} (κ : Fin m → Fin m → Fin m → ℝ) (c : Fin m) : ℝ :=
  ∑ d : Fin m, ∑ e : Fin m, ‖κ c d e‖

private theorem weight_nonnegative {m : ℕ} (κ : Fin m → Fin m → Fin m → ℝ) (c : Fin m) :
    0 ≤ weight κ c :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

private abbrev bracketAt {m : ℕ} (κ : Fin m → Fin m → Fin m → ℝ)
    (a : Fin m → Fin 4 → ℝ) (c : Fin m) (i j : Fin 4) : ℝ :=
  ∑ d : Fin m, ∑ e : Fin m, κ c d e * a d i * a e j

private abbrev bracket {m : ℕ} (κ : Fin m → Fin m → Fin m → ℝ)
    (a : Fin m → Fin 4 → E4 → ℝ) (c : Fin m) (i j : Fin 4) (x : E4) : ℝ :=
  bracketAt κ (fun d k => a d k x) c i j

private theorem norm_double_sum_le {m : ℕ} {a b : Fin m → Fin m → ℝ}
    (h : ∀ d e, ‖a d e‖ ≤ b d e) :
    ‖∑ d, ∑ e, a d e‖ ≤ ∑ d, ∑ e, b d e := by
  calc
    _ ≤ ∑ d, ‖∑ e, a d e‖ := norm_sum_le _ _
    _ ≤ ∑ d, ∑ e, ‖a d e‖ := Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun e _ => h d e

private theorem bracket_point_bound {m : ℕ} (κ : Fin m → Fin m → Fin m → ℝ)
    (a : Fin m → Fin 4 → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ d i, ‖a d i‖ ≤ M) (c : Fin m) (i j : Fin 4) :
    ‖bracketAt κ a c i j‖ ≤ weight κ c * (M * M) := by
  calc
    _ ≤ ∑ d : Fin m, ∑ e : Fin m, ‖κ c d e‖ * (M * M) := by
      apply norm_double_sum_le
      intro d e
      rw [norm_mul, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (ha d i) (ha e j) (norm_nonneg _) hM)
        (norm_nonneg _)
    _ = _ := by simp_rw [← Finset.sum_mul]

private theorem bracket_point_difference {m : ℕ} (κ : Fin m → Fin m → Fin m → ℝ)
    (a b : Fin m → Fin 4 → ℝ) {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (ha : ∀ d i, ‖a d i‖ ≤ M) (hb : ∀ d i, ‖b d i‖ ≤ M)
    (hDiff : ∀ d i, ‖a d i - b d i‖ ≤ δ) (c : Fin m) (i j : Fin 4) :
    ‖bracketAt κ a c i j - bracketAt κ b c i j‖ ≤ weight κ c * (2 * M * δ) := by
  simp only [bracketAt, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ d : Fin m, ∑ e : Fin m, ‖κ c d e‖ * (2 * M * δ) := by
      apply norm_double_sum_le
      intro d e
      have hExpand : κ c d e * a d i * a e j - κ c d e * b d i * b e j =
          κ c d e * ((a d i - b d i) * a e j + b d i * (a e j - b e j)) := by ring
      rw [hExpand, norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      calc
        _ ≤ ‖(a d i - b d i) * a e j‖ + ‖b d i * (a e j - b e j)‖ := norm_add_le _ _
        _ ≤ δ * M + M * δ := by
          rw [norm_mul, norm_mul]
          exact add_le_add (mul_le_mul (hDiff d i) (ha e j) (norm_nonneg _) hδ)
            (mul_le_mul (hb d i) (hDiff e j) (norm_nonneg _) hM)
        _ = _ := by ring
    _ = _ := by simp_rw [← Finset.sum_mul]

private theorem bracket_bounded {m : ℕ} {ν : Measure E4} (κ : Fin m → Fin m → Fin m → ℝ)
    (a : Fin m → Fin 4 → E4 → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ d i, AEStronglyMeasurable (a d i) ν ∧ ∀ᵐ x ∂ν, ‖a d i x‖ ≤ M)
    (c : Fin m) (i j : Fin 4) :
    AEStronglyMeasurable (bracket κ a c i j) ν ∧
      ∀ᵐ x ∂ν, ‖bracket κ a c i j x‖ ≤ weight κ c * (M * M) := by
  refine ⟨?_, ?_⟩
  · change AEStronglyMeasurable (fun x : E4 =>
      ∑ d : Fin m, ∑ e : Fin m, κ c d e * a d i x * a e j x) ν
    refine Finset.aestronglyMeasurable_fun_sum _ (fun d _ => ?_)
    refine Finset.aestronglyMeasurable_fun_sum _ (fun e _ => ?_)
    exact (aestronglyMeasurable_const.mul (ha d i).1).mul (ha e j).1
  · have hAll : ∀ᵐ x ∂ν, ∀ d k, ‖a d k x‖ ≤ M :=
      Filter.eventually_all.2 (fun d => Filter.eventually_all.2 (fun k => (ha d k).2))
    exact hAll.mono fun x hx => bracket_point_bound κ (fun d k => a d k x) hM hx c i j

private theorem memLp_six_bounded {ν : Measure E4} [IsFiniteMeasure ν] {w : E4 → ℝ} {C : ℝ}
    (hmeas : AEStronglyMeasurable w ν) (hBound : ∀ᵐ x ∂ν, ‖w x‖ ≤ C) :
    MemLp w 6 ν ∧ l6 (ν := ν) w ≤ l6 (ν := ν) (fun _ => C) := by
  have hConst : MemLp (fun _ : E4 => C) 6 ν := memLp_const C
  have hNorm : eLpNorm w 6 ν ≤ eLpNorm (fun _ : E4 => C) 6 ν :=
    eLpNorm_mono_ae_real hmeas hBound
  exact ⟨MemLp.of_bound hmeas C hBound, ENNReal.toReal_mono hConst.eLpNorm_ne_top hNorm⟩

private theorem l6_add_bound {ν : Measure E4} {a b : E4 → ℝ}
    (ha : MemLp a 6 ν) (hb : MemLp b 6 ν) :
    l6 (ν := ν) (fun x => a x + b x) ≤ l6 (ν := ν) a + l6 (ν := ν) b := by
  have h := eLpNorm_add_le (μ := ν) (f := a) (g := b) (show (1 : ℝ≥0∞) ≤ 6 by norm_num)
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ha.eLpNorm_ne_top, hb.eLpNorm_ne_top⟩)
    h).trans_eq (ENNReal.toReal_add ha.eLpNorm_ne_top hb.eLpNorm_ne_top)

private theorem curvature_bound {ν : Measure E4} {a b w : E4 → ℝ} {M D : ℝ}
    (ha : MemLp a 6 ν ∧ l6 (ν := ν) a ≤ M)
    (hb : MemLp b 6 ν ∧ l6 (ν := ν) b ≤ M)
    (hw : MemLp w 6 ν ∧ l6 (ν := ν) w ≤ D) :
    MemLp (fun x => a x - b x + w x) 6 ν ∧
      l6 (ν := ν) (fun x => a x - b x + w x) ≤ 2 * M + D := by
  have hSub := ha.1.sub hb.1
  have hNg : l6 (ν := ν) (-b) = l6 (ν := ν) b := by
    simp only [l6, eLpNorm_neg]
  have hSubBound : l6 (ν := ν) (fun x => a x - b x) ≤ l6 (ν := ν) a + l6 (ν := ν) b := by
    simpa only [Pi.neg_apply, ← sub_eq_add_neg, hNg] using l6_add_bound ha.1 hb.1.neg
  change l6 (ν := ν) (a - b) ≤ l6 (ν := ν) a + l6 (ν := ν) b at hSubBound
  refine ⟨hSub.add hw.1, (l6_add_bound hSub hw.1).trans ?_⟩
  linarith only [ha.2, hb.2, hw.2, hSubBound]

run_cmd recordBoundary "SAME_PHYSICAL_L6_CURVATURE_BOUNDS_READY"

private theorem paired_uniform_limit {ν : Measure E4} {ψ : E4 → ℝ}
    (hψ : Integrable ψ ν) (a : ℕ → E4 → ℝ) (b : E4 → ℝ)
    (ha : ∀ n, Integrable (fun x => a n x * ψ x) ν)
    (hb : Integrable (fun x => b x * ψ x) ν)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hBound : ∀ n, ∀ᵐ x ∂ν, ‖a n x - b x‖ ≤ δ n) :
    Tendsto (fun n => ∫ x, a n x * ψ x ∂ν) atTop (𝓝 (∫ x, b x * ψ x ∂ν)) := by
  let C : ℝ := ∫ x, ‖ψ x‖ ∂ν
  have hUpper (n : ℕ) :
      ‖(∫ x, a n x * ψ x ∂ν) - ∫ x, b x * ψ x ∂ν‖ ≤ δ n * C := by
    rw [← integral_sub (ha n) hb]
    calc
      _ ≤ ∫ x, δ n * ‖ψ x‖ ∂ν := by
        apply norm_integral_le_of_norm_le (hψ.norm.const_mul _)
        exact (hBound n).mono fun x hx => by
          rw [← sub_mul, norm_mul]
          exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
      _ = _ := integral_const_mul _ _
  apply tendsto_iff_norm_sub_tendsto_zero.2
  exact squeeze_zero (fun _ => norm_nonneg _) hUpper
    (by simpa only [zero_mul] using hδ.mul_const C)

private theorem curvature_pairing {ν : Measure E4} {a b w ψ : E4 → ℝ}
    (ha : Integrable (fun x => a x * ψ x) ν)
    (hb : Integrable (fun x => b x * ψ x) ν)
    (hw : Integrable (fun x => w x * ψ x) ν) :
    (∫ x, (a x - b x + w x) * ψ x ∂ν) =
      (∫ x, a x * ψ x ∂ν) - (∫ x, b x * ψ x ∂ν) + (∫ x, w x * ψ x ∂ν) := by
  calc
    _ = ∫ x, (a x * ψ x - b x * ψ x) + w x * ψ x ∂ν :=
      integral_congr_ae (Eventually.of_forall fun x => by ring)
    _ = _ := by
      have hDiff : Integrable (fun x => a x * ψ x - b x * ψ x) ν := ha.sub hb
      rw [integral_add hDiff hw, integral_sub ha hb]

run_cmd recordBoundary "UNIFORM_BRACKET_PAIRED_LIMIT_AND_CURVATURE_SPLIT_READY"

theorem original_same_physical_four_coordinate_curvature_weak_limit :
let μ : Measure E4 := volume;
  ∀ (K : Set E4), IsCompact K →
  let μK := μ.restrict K;
  let L := Lp ℝ 2 μK;
  ∀ (m : ℕ) (κ : Fin m → Fin m → Fin m → ℝ) (M_u M_J : ℝ), 0 ≤ M_u → 0 ≤ M_J →
  ∀ (u : ℕ → Fin m → Fin 4 → E4 → ℝ) («u∞» : Fin m → Fin 4 → E4 → ℝ)
    (v : ℕ → Fin m → Fin 4 → (K →ᵇ ℝ)) (l : Fin m → Fin 4 → (K →ᵇ ℝ)),
    (∀ n c i, ∀ᵐ x ∂μK, ∀ hx : x ∈ K, v n c i ⟨x, hx⟩ = u n c i x) →
    (∀ c i (x : K), l c i x = «u∞» c i x) →
    (∀ n c i (x : K), ‖v n c i x‖ ≤ M_u) →
    (∀ c i (x : K), ‖l c i x‖ ≤ M_u) →
    (∀ c i, Tendsto (fun n => v n c i) atTop (𝓝 (l c i))) →
  ∀ (J : ℕ → Fin m → Fin 4 → Fin 4 → L) («J∞» : Fin m → Fin 4 → Fin 4 → L),
    (∀ n c j i, MemLp (fun x : E4 => J n c j i x) 6 μK ∧
      (eLpNorm (fun x : E4 => J n c j i x) 6 μK).toReal ≤ M_J) →
    (∀ c j i, MemLp (fun x : E4 => «J∞» c j i x) 6 μK ∧
      (eLpNorm (fun x : E4 => «J∞» c j i x) 6 μK).toReal ≤ M_J) →
    (∀ (c : Fin m) (j i : Fin 4) (φ : L),
      Tendsto (fun n => ∫ x : E4, J n c j i x * φ x ∂μK) atTop
        (𝓝 (∫ x : E4, «J∞» c j i x * φ x ∂μK))) →
    let F := fun (a : Fin m → Fin 4 → E4 → ℝ) (D : Fin m → Fin 4 → Fin 4 → L)
        (c : Fin m) (k : Fin 6) (x : E4) =>
      D c (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) x -
      D c (ASDGeometry.pairSecond k) (ASDGeometry.pairFirst k) x +
      ∑ d : Fin m, ∑ e : Fin m,
        κ c d e * a d (ASDGeometry.pairFirst k) x * a e (ASDGeometry.pairSecond k) x;
    ∃ M_F : ℝ, 0 ≤ M_F ∧
      (∀ n c k, MemLp (F (u n) (J n) c k) 6 μK ∧
        (eLpNorm (F (u n) (J n) c k) 6 μK).toReal ≤ M_F) ∧
      (∀ c k, MemLp (F «u∞» «J∞» c k) 6 μK ∧
        (eLpNorm (F «u∞» «J∞» c k) 6 μK).toReal ≤ M_F) ∧
      (∀ (c : Fin m) (k : Fin 6) (ψ : E4 → ℝ), MemLp ψ ((6 : ℝ≥0∞) / 5) μK →
        Tendsto (fun n => ∫ x : E4, F (u n) (J n) c k x * ψ x ∂μK) atTop
          (𝓝 (∫ x : E4, F «u∞» «J∞» c k x * ψ x ∂μK))) := by
  intro μ K hK μK L m κ M_u M_J hM_u hM_J u uLimit v l hRep hRepLimit hV hL hConv
    J JLimit hJ hJLimit hWeak F
  let : IsFiniteMeasure μK := ⟨by
    change μ.restrict K Set.univ < ∞
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact hK.measure_lt_top⟩
  have hKMeas := hK.isClosed.measurableSet
  have hRaw (n : ℕ) (c : Fin m) (i : Fin 4) :=
    bounded_raw_component hKMeas (v n c i) (hRep n c i) (hV n c i)
  have hRawLimit (c : Fin m) (i : Fin 4) :=
    bounded_raw_component (μ := μ) hKMeas (l c i)
      (Eventually.of_forall fun x hx => hRepLimit c i ⟨x, hx⟩) (hL c i)
  let W := ∑ c : Fin m, weight κ c
  let B := l6 (ν := μK) (fun _ => W * (M_u * M_u))
  let M_F := 2 * M_J + B
  have hW (c : Fin m) : weight κ c ≤ W :=
    Finset.single_le_sum (fun d _ => weight_nonnegative κ d) (Finset.mem_univ c)
  have hBracketLp (a : Fin m → Fin 4 → E4 → ℝ)
      (ha : ∀ d i, AEStronglyMeasurable (a d i) μK ∧ ∀ᵐ x ∂μK, ‖a d i x‖ ≤ M_u)
      (c : Fin m) (i j : Fin 4) :
      MemLp (bracket κ a c i j) 6 μK ∧ l6 (ν := μK) (bracket κ a c i j) ≤ B := by
    obtain ⟨hMeas, hBound⟩ := bracket_bounded κ a hM_u ha c i j
    exact memLp_six_bounded hMeas
      (hBound.mono fun _ hx => hx.trans (mul_le_mul_of_nonneg_right (hW c) (mul_nonneg hM_u hM_u)))
  have hMF : 0 ≤ M_F := add_nonneg (mul_nonneg (by norm_num) hM_J) ENNReal.toReal_nonneg
  refine ⟨M_F, hMF, ?_, ?_, ?_⟩
  · intro n c k
    exact curvature_bound
      (hJ n c (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k))
      (hJ n c (ASDGeometry.pairSecond k) (ASDGeometry.pairFirst k))
      (hBracketLp (u n) (hRaw n) c (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k))
  · intro c k
    exact curvature_bound
      (hJLimit c (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k))
      (hJLimit c (ASDGeometry.pairSecond k) (ASDGeometry.pairFirst k))
      (hBracketLp uLimit hRawLimit c (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k))
  intro c k ψ hψ
  let i := ASDGeometry.pairFirst k
  let j := ASDGeometry.pairSecond k
  have hψ₁ : Integrable ψ μK := memLp_one_iff_integrable.mp (hψ.mono_exponent one_le_dualExp)
  obtain ⟨hInIJ, hILimitIJ, hLimitIJ⟩ :=
    FourCoordinatePhysicalWeakL6TestConvergence.original_weak_L2_test_convergence_gives_all_physical_L6_dual_tests
      K hK (fun n => J n c i j) (JLimit c i j) M_J hM_J (fun n => hJ n c i j)
        (hJLimit c i j).1 (hJLimit c i j).2 (hWeak c i j) ψ hψ
  obtain ⟨hInJI, hILimitJI, hLimitJI⟩ :=
    FourCoordinatePhysicalWeakL6TestConvergence.original_weak_L2_test_convergence_gives_all_physical_L6_dual_tests
      K hK (fun n => J n c j i) (JLimit c j i) M_J hM_J (fun n => hJ n c j i)
        (hJLimit c j i).1 (hJLimit c j i).2 (hWeak c j i) ψ hψ
  have hBracketInt (n : ℕ) : Integrable (fun x => bracket κ (u n) c i j x * ψ x) μK := by
    obtain ⟨hMeas, hBound⟩ := bracket_bounded κ (u n) hM_u (hRaw n) c i j
    exact hψ₁.bdd_mul hMeas hBound
  have hBracketIntLimit : Integrable (fun x => bracket κ uLimit c i j x * ψ x) μK := by
    obtain ⟨hMeas, hBound⟩ := bracket_bounded κ uLimit hM_u hRawLimit c i j
    exact hψ₁.bdd_mul hMeas hBound
  let rate (n : ℕ) : ℝ := ∑ d : Fin m, ∑ t : Fin 4, dist (v n d t) (l d t)
  have hRateNonneg (n : ℕ) : 0 ≤ rate n :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => dist_nonneg
  have hRateLe (n : ℕ) (d : Fin m) (t : Fin 4) : dist (v n d t) (l d t) ≤ rate n := by
    calc
      _ ≤ ∑ r : Fin 4, dist (v n d r) (l d r) :=
        Finset.single_le_sum (fun _ _ => dist_nonneg) (Finset.mem_univ t)
      _ ≤ _ := Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => dist_nonneg)
        (Finset.mem_univ d)
  have hRateZero : Tendsto rate atTop (𝓝 0) := by
    have hEach (d : Fin m) (t : Fin 4) : Tendsto (fun n => dist (v n d t) (l d t)) atTop (𝓝 0) := by
      simpa only [dist_self] using (hConv d t).dist (tendsto_const_nhds (x := l d t))
    simpa only [rate, Finset.sum_const_zero] using
      (tendsto_finsetSum (s := Finset.univ) (fun d _ =>
        tendsto_finsetSum (s := Finset.univ) (fun t _ => hEach d t)))
  have hRawDiff (n : ℕ) : ∀ᵐ x ∂μK, ∀ d t, ‖u n d t x - uLimit d t x‖ ≤ rate n := by
    refine Filter.eventually_all.2 fun d => Filter.eventually_all.2 fun t => ?_
    filter_upwards [ae_restrict_mem (μ := μ) hKMeas, hRep n d t] with x hx hEq
    have hDist := BoundedContinuousFunction.dist_coe_le_dist
      (f := v n d t) (g := l d t) (⟨x, hx⟩ : K)
    rw [dist_eq_norm, hEq hx, hRepLimit d t ⟨x, hx⟩] at hDist
    exact hDist.trans (hRateLe n d t)
  let ε (n : ℕ) := weight κ c * (2 * M_u * rate n)
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, mul_zero] using (hRateZero.const_mul (2 * M_u)).const_mul (weight κ c)
  have hBracketDiff (n : ℕ) :
      ∀ᵐ x ∂μK, ‖bracket κ (u n) c i j x - bracket κ uLimit c i j x‖ ≤ ε n := by
    have hA : ∀ᵐ x ∂μK, ∀ d t, ‖u n d t x‖ ≤ M_u :=
      Filter.eventually_all.2 fun d => Filter.eventually_all.2 fun t => (hRaw n d t).2
    have hB : ∀ᵐ x ∂μK, ∀ d t, ‖uLimit d t x‖ ≤ M_u :=
      Filter.eventually_all.2 fun d => Filter.eventually_all.2 fun t => (hRawLimit d t).2
    filter_upwards [hA, hB, hRawDiff n] with x ha hb hdiff
    exact bracket_point_difference κ (fun d t => u n d t x) (fun d t => uLimit d t x)
      hM_u (hRateNonneg n) ha hb hdiff c i j
  have hBracketLimit :=
    paired_uniform_limit hψ₁ (fun n => bracket κ (u n) c i j) (bracket κ uLimit c i j)
      hBracketInt hBracketIntLimit ε hε hBracketDiff
  have hFn (n : ℕ) :
      (∫ x, F (u n) (J n) c k x * ψ x ∂μK) =
        (∫ x, J n c i j x * ψ x ∂μK) - (∫ x, J n c j i x * ψ x ∂μK) +
          (∫ x, bracket κ (u n) c i j x * ψ x ∂μK) :=
    curvature_pairing (hInIJ n) (hInJI n) (hBracketInt n)
  have hFLimit :
      (∫ x, F uLimit JLimit c k x * ψ x ∂μK) =
        (∫ x, JLimit c i j x * ψ x ∂μK) - (∫ x, JLimit c j i x * ψ x ∂μK) +
          (∫ x, bracket κ uLimit c i j x * ψ x ∂μK) :=
    curvature_pairing hILimitIJ hILimitJI hBracketIntLimit
  simpa only [hFn, hFLimit] using (hLimitIJ.sub hLimitJI).add hBracketLimit

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalWeakCurvatureLimit
