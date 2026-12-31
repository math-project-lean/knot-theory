import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
open Set Filter Function MeasureTheory
open scoped _root_.Topology Interval Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalMatrixTransportHasItsVolterraInverse

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B856:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_bbbec0343e15_B856_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B856" then
    IO.FS.withFile "B856_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private abbrev K := Matrix (Fin 2) (Fin 2) ℂ
private abbrev Time := ↥(Set.Icc (0 : ℝ) 1)
private abbrev Path := BoundedContinuousFunction Time K
private abbrev End := Path →L[ℝ] Path

private def clip : ℝ → Time := Set.projIcc (0 : ℝ) 1 zero_le_one

private def extend (f : Path) (t : ℝ) : K := f (clip t)

private theorem clip_value {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : (clip t : ℝ) = t := by
  rw [clip, Set.projIcc_of_mem zero_le_one ht]

private theorem matrix_product_bound (A B : K) : ‖A * B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  apply (Matrix.norm_le_iff (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    (norm_nonneg A)) (norm_nonneg B))).mpr
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  have h (k : Fin 2) : ‖A i k * B k j‖ ≤ ‖A‖ * ‖B‖ := by
    rw [norm_mul]
    exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A)
      (Matrix.norm_entry_le_entrywise_sup_norm B) (norm_nonneg _) (norm_nonneg _)
  calc
    _ ≤ ‖A i 0 * B 0 j‖ + ‖A i 1 * B 1 j‖ := norm_add_le _ _
    _ ≤ ‖A‖ * ‖B‖ + ‖A‖ * ‖B‖ := add_le_add (h 0) (h 1)
    _ = _ := by rw [two_mul, add_mul]

private theorem extend_continuous (f : Path) : Continuous (extend f) :=
  f.continuous.comp continuous_projIcc

private theorem integrand_continuous (c f : Path) : Continuous (fun s => extend c s * extend f s) :=
  (extend_continuous c).mul (extend_continuous f)

private def pathIntegral (c f : Path) : Path := by
  let _ : CompactSpace Time := isCompact_iff_compactSpace.mp isCompact_Icc
  exact BoundedContinuousFunction.mkOfCompact
    ⟨fun t => ∫ s in 0..(t : ℝ), extend c s * extend f s,
      (intervalIntegral.differentiable_integral_of_continuous (integrand_continuous c f)).continuous.comp
        continuous_subtype_val⟩

private theorem pathIntegral_value (c f : Path) (t : Time) :
    pathIntegral c f t = ∫ s in 0..(t : ℝ), extend c s * extend f s := rfl

private theorem pathIntegral_add_right (c f g : Path) :
    pathIntegral c (f + g) = pathIntegral c f + pathIntegral c g := by
  apply BoundedContinuousFunction.ext
  intro t
  change (∫ s in 0..(t : ℝ), extend c s * (extend f s + extend g s)) =
    (∫ s in 0..(t : ℝ), extend c s * extend f s) +
      ∫ s in 0..(t : ℝ), extend c s * extend g s
  simp only [mul_add]
  exact intervalIntegral.integral_add ((integrand_continuous c f).intervalIntegrable _ _)
    ((integrand_continuous c g).intervalIntegrable _ _)

private theorem pathIntegral_add_left (c d f : Path) :
    pathIntegral (c + d) f = pathIntegral c f + pathIntegral d f := by
  apply BoundedContinuousFunction.ext
  intro t
  change (∫ s in 0..(t : ℝ), (extend c s + extend d s) * extend f s) =
    (∫ s in 0..(t : ℝ), extend c s * extend f s) +
      ∫ s in 0..(t : ℝ), extend d s * extend f s
  simp only [add_mul]
  exact intervalIntegral.integral_add ((integrand_continuous c f).intervalIntegrable _ _)
    ((integrand_continuous d f).intervalIntegrable _ _)

private theorem pathIntegral_smul_right (r : ℝ) (c f : Path) :
    pathIntegral c (r • f) = r • pathIntegral c f := by
  apply BoundedContinuousFunction.ext
  intro t
  change (∫ s in 0..(t : ℝ), extend c s * (r • extend f s)) =
    r • ∫ s in 0..(t : ℝ), extend c s * extend f s
  simp only [Matrix.mul_smul]
  exact intervalIntegral.integral_smul r (fun s => extend c s * extend f s)

private theorem pathIntegral_smul_left (r : ℝ) (c f : Path) :
    pathIntegral (r • c) f = r • pathIntegral c f := by
  apply BoundedContinuousFunction.ext
  intro t
  change (∫ s in 0..(t : ℝ), (r • extend c s) * extend f s) =
    r • ∫ s in 0..(t : ℝ), extend c s * extend f s
  simp only [Matrix.smul_mul]
  exact intervalIntegral.integral_smul r (fun s => extend c s * extend f s)

private theorem pathIntegral_bound (c f : Path) : ‖pathIntegral c f‖ ≤ 2 * ‖c‖ * ‖f‖ := by
  have hc : 0 ≤ 2 * ‖c‖ := mul_nonneg (by norm_num) (norm_nonneg _)
  have hf : 0 ≤ 2 * ‖c‖ * ‖f‖ := mul_nonneg hc (norm_nonneg _)
  apply (BoundedContinuousFunction.norm_le hf).mpr
  intro t
  rw [pathIntegral_value]
  have hb : ∀ s : ℝ, ‖extend c s * extend f s‖ ≤ 2 * ‖c‖ * ‖f‖ := by
    intro s
    refine (matrix_product_bound _ _).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (c.norm_coe_le_norm (clip s)) (by norm_num))
      (f.norm_coe_le_norm (clip s)) (norm_nonneg _) hc
  have ht := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := (t : ℝ)) (fun s _ => hb s)
  rw [sub_zero, abs_of_nonneg t.property.1] at ht
  exact ht.trans (mul_le_of_le_one_right hf t.property.2)

private def slice (c : Path) : End :=
  LinearMap.mkContinuous
    { toFun := pathIntegral c
      map_add' := pathIntegral_add_right c
      map_smul' := fun r f => pathIntegral_smul_right r c f }
    (2 * ‖c‖) (pathIntegral_bound c)

private theorem slice_bound (c : Path) : ‖slice c‖ ≤ 2 * ‖c‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) (norm_nonneg _)) (pathIntegral_bound c)

private def volterra : Path →L[ℝ] End :=
  LinearMap.mkContinuous
    { toFun := slice
      map_add' := fun c d => ContinuousLinearMap.ext fun f => pathIntegral_add_left c d f
      map_smul' := fun r c => ContinuousLinearMap.ext fun f => pathIntegral_smul_left r c f }
    2 slice_bound

private theorem volterra_value (c f : Path) (t : Time) :
    volterra c f t = ∫ s in 0..(t : ℝ), extend c s * extend f s := pathIntegral_value c f t

private theorem volterra_bound : ‖volterra‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) slice_bound

run_cmd recordBoundary "ORIGINAL_CLIPPED_INTEGRAL_BOUNDED_TWICE"


private def dividedPower (n : ℕ) (x y : ℝ) : ℝ :=
  Nat.rec 0 (fun k prev => prev * y + x ^ k) n

private theorem dividedPower_mul (n : ℕ) (x y : ℝ) :
    dividedPower n x y * (y - x) = y ^ n - x ^ n := by
  induction n with
  | zero => simp [dividedPower]
  | succ n ih =>
    change (dividedPower n x y * y + x ^ n) * (y - x) = y ^ (n + 1) - x ^ (n + 1)
    calc
      _ = (dividedPower n x y * (y - x)) * y + x ^ n * (y - x) := by ring
      _ = _ := by rw [ih]; simp only [pow_succ]; ring

private theorem dividedPower_at (n : ℕ) (x : ℝ) :
    dividedPower (n + 1) x x = ((n + 1 : ℕ) : ℝ) * x ^ n := by
  induction n with
  | zero => simp [dividedPower]
  | succ n ih =>
    change dividedPower (n + 1) x x * x + x ^ (n + 1) =
      ((n + 1 + 1 : ℕ) : ℝ) * x ^ (n + 1)
    rw [ih]
    simp only [Nat.cast_add, Nat.cast_one, pow_succ]
    ring

private theorem dividedPower_continuous (n : ℕ) (x : ℝ) :
    Continuous (dividedPower n x) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact (ih.mul continuous_id).add continuous_const

private theorem monomial_derivative (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * x ^ n) x := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hLim : Tendsto (dividedPower (n + 1) x) (𝓝[≠] x)
      (𝓝 (((n + 1 : ℕ) : ℝ) * x ^ n)) := by
    rw [← dividedPower_at]
    exact (dividedPower_continuous (n + 1) x).continuousAt.mono_left nhdsWithin_le_nhds
  apply hLim.congr'
  filter_upwards [show ∀ᶠ y in 𝓝[≠] x, y ∈ ({x} : Set ℝ)ᶜ from self_mem_nhdsWithin] with y hy
  have hyx : y ≠ x := hy
  change dividedPower (n + 1) x y = slope (fun s : ℝ => s ^ (n + 1)) x y
  rw [slope_def_field]
  change dividedPower (n + 1) x y = (y ^ (n + 1) - x ^ (n + 1)) / (y - x)
  rw [← dividedPower_mul (n + 1) x y, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hyx)]

private theorem integral_monomial (n : ℕ) (t : ℝ) :
    (∫ s in 0..t, s ^ n) = t ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  have hC : Continuous (fun s : ℝ => ((n + 1 : ℕ) : ℝ) * s ^ n) :=
    continuous_const.mul (continuous_id.pow n)
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := t) (fun s _ => monomial_derivative n s) (hC.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, zero_pow (Nat.succ_ne_zero n), sub_zero] at hI
  have hN : ((n + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  exact (eq_div_iff hN).mpr ((mul_comm _ _).trans hI)

run_cmd recordBoundary "MONOMIAL_PRIMITIVE_ON_REAL_INTERVAL"

private def powerCoeff (c : Path) (n : ℕ) : ℝ :=
  (2 * ‖c‖) ^ n / (Nat.factorial n : ℝ)

private theorem powerCoeff_nonneg (c : Path) (n : ℕ) : 0 ≤ powerCoeff c n :=
  div_nonneg (pow_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) _) (Nat.cast_nonneg _)

private theorem volterra_power_bound (c : Path) (n : ℕ) (f : Path) (t : Time) :
    ‖(volterra c ^ n) f t‖ ≤ powerCoeff c n * (t : ℝ) ^ n * ‖f‖ := by
  induction n generalizing t with
  | zero =>
    simpa only [pow_zero, powerCoeff, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
      one_apply_eq_self] using f.norm_coe_le_norm t
  | succ n ih =>
    let g : Path := (volterra c ^ n) f
    let C : ℝ := (2 * ‖c‖) * powerCoeff c n * ‖f‖
    have hBound (s : ℝ) (hs : s ∈ Set.Ioc (0 : ℝ) (t : ℝ)) :
        ‖extend c s * extend g s‖ ≤ C * s ^ n := by
      have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans t.property.2⟩
      have hPrev := ih (clip s)
      change ‖extend g s‖ ≤ powerCoeff c n * (clip s : ℝ) ^ n * ‖f‖ at hPrev
      rw [clip_value hs'] at hPrev
      calc
        _ ≤ (2 * ‖extend c s‖) * ‖extend g s‖ := matrix_product_bound _ _
        _ ≤ (2 * ‖c‖) * ‖extend g s‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (c.norm_coe_le_norm (clip s)) (by norm_num)) (norm_nonneg _)
        _ ≤ (2 * ‖c‖) * (powerCoeff c n * s ^ n * ‖f‖) :=
          mul_le_mul_of_nonneg_left hPrev (mul_nonneg (by norm_num) (norm_nonneg _))
        _ = _ := by dsimp [C]; ring
    have hCont : Continuous (fun s : ℝ => C * s ^ n) := continuous_const.mul (continuous_id.pow n)
    rw [pow_succ' (volterra c), mul_apply_eq_comp, volterra_value]
    change ‖∫ s in 0..(t : ℝ), extend c s * extend g s‖ ≤ _
    calc
      _ ≤ ∫ s in 0..(t : ℝ), C * s ^ n :=
        intervalIntegral.norm_integral_le_of_norm_le t.property.1
          (Filter.Eventually.of_forall hBound) (hCont.intervalIntegrable _ _)
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_monomial]
        unfold C powerCoeff
        rw [pow_succ' (2 * ‖c‖) n, Nat.factorial_succ, Nat.cast_mul]
        rw [Nat.cast_add, Nat.cast_one]
        have hn : (n : ℝ) + 1 ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos)
        have hf : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
        field_simp [hn, hf]

private theorem volterra_power_summable (c : Path) : Summable (fun n : ℕ => (volterra c) ^ n) := by
  apply (Real.summable_pow_div_factorial (2 * ‖c‖)).of_norm_bounded
  intro n
  apply ContinuousLinearMap.opNorm_le_bound _ (powerCoeff_nonneg c n)
  intro f
  apply (BoundedContinuousFunction.norm_le (mul_nonneg (powerCoeff_nonneg c n) (norm_nonneg _))).mpr
  intro t
  exact (volterra_power_bound c n f t).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (powerCoeff_nonneg c n) (pow_le_one₀ t.property.1 t.property.2)) (norm_nonneg _))

private theorem volterra_series_inverse (c : Path) :
    let a := volterra c
    let inv := ∑' n : ℕ, a ^ n
    inv * (1 - a) = 1 ∧ (1 - a) * inv = 1 := by
  intro a inv
  have hSummable : Summable (fun n : ℕ => a ^ n) := volterra_power_summable c
  have hShift : inv = 1 + ∑' n : ℕ, a ^ (n + 1) := by
    simpa only [pow_zero] using hSummable.tsum_eq_zero_add
  have hRight : inv * a = ∑' n : ℕ, a ^ (n + 1) := by
    change (∑' n : ℕ, a ^ n) * a = _
    rw [← hSummable.tsum_mul_right a]
    simp only [pow_succ]
  have hLeft : a * inv = ∑' n : ℕ, a ^ (n + 1) := by
    change a * (∑' n : ℕ, a ^ n) = _
    rw [← hSummable.tsum_mul_left a]
    simp only [pow_succ']
  constructor
  · rw [mul_sub, mul_one, hRight]
    exact sub_eq_iff_eq_add.mpr hShift
  · rw [sub_mul, one_mul, hLeft]
    exact sub_eq_iff_eq_add.mpr hShift

run_cmd recordBoundary "ACTUAL_FACTORIAL_POWERS_AND_TWO_SIDED_SERIES_INVERSE"


theorem original_matrix_transport_has_its_Volterra_inverse :
let K := Matrix (Fin 2) (Fin 2) ℂ;
let time := Set.Icc (0 : ℝ) 1;
letI : CompactSpace (↥time) := isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact time);
let point := Set.projIcc (0 : ℝ) 1 zero_le_one;
let Path := BoundedContinuousFunction (↥time) K;
let End := (Path →L[ℝ] Path);
let ext := fun (f : Path) (t : ℝ) => f (point t);
let start := fun M : K => BoundedContinuousFunction.const (↥time) M;
∃ V : Path →L[ℝ] End,
  ‖V‖ ≤ 2 ∧
  (∀ (c f : Path) (t : ↥time),
    V c f t = ∫ s in 0..(t : ℝ), ext c s * ext f s) ∧
  (∀ (c : Path) (n : ℕ) (f : Path) (t : ↥time),
    ‖(V c ^ n) f t‖ ≤ (2 * ‖c‖)^n / (Nat.factorial n : ℝ) * (t : ℝ)^n * ‖f‖) ∧
  ∀ c : Path,
    Summable (fun n : ℕ => (V c)^n) ∧
    ∃ inv : End,
      inv = ∑' n : ℕ, (V c)^n ∧
      inv * (1 - V c) = 1 ∧ (1 - V c) * inv = 1 ∧
      ∀ M : K,
        (inv (start M)) (point 0) = M ∧
        (∀ t : ↥time, inv (start M) t =
          M + ∫ s in 0..(t : ℝ), ext c s * ext (inv (start M)) s) ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) 1,
          HasDerivAt (ext (inv (start M))) (ext c t * ext (inv (start M)) t) t) ∧
        ∀ v : Path,
          (∀ t : ↥time, v t = M + ∫ s in 0..(t : ℝ), ext c s * ext v s) →
          v = inv (start M) := by
  intro K₀ time
  let _ : CompactSpace (↥time) := isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact time)
  intro point Path₀ End₀ ext start
  refine ⟨volterra, volterra_bound, volterra_value, volterra_power_bound, ?_⟩
  intro c
  let a : End := volterra c
  let inv : End := ∑' n : ℕ, a ^ n
  have hInv : inv * (1 - a) = 1 ∧ (1 - a) * inv = 1 := volterra_series_inverse c
  refine ⟨volterra_power_summable c, inv, rfl, hInv.1, hInv.2, ?_⟩
  intro M
  let u : Path := inv (start M)
  have hSolution := congrArg (fun L : End => L (start M)) hInv.2
  change u - a u = start M at hSolution
  have hValue (t : Time) : u t = M + ∫ s in 0..(t : ℝ), extend c s * extend u s := by
    have h := congrArg (fun f : Path => f t) (sub_eq_iff_eq_add.mp hSolution)
    change u t = M + (a u) t at h
    change u t = M + (volterra c u) t at h
    rwa [volterra_value] at h
  refine ⟨?_, hValue, ?_, ?_⟩
  · change u (clip 0) = M
    have h := hValue (clip 0)
    have hZero : (clip 0 : ℝ) = 0 := clip_value ⟨le_rfl, zero_le_one⟩
    simpa only [hZero, intervalIntegral.integral_same, add_zero] using h
  · intro t ht
    have hCont := integrand_continuous c u
    have hMeas : StronglyMeasurableAtFilter (fun r => extend c r * extend u r) (𝓝 t) volume :=
      ⟨Ioc (t - 1) (t + 1), Ioc_mem_nhds (sub_lt_self _ zero_lt_one) (lt_add_of_pos_right _ zero_lt_one),
        (hCont.intervalIntegrable (t - 1) (t + 1)).1.aestronglyMeasurable⟩
    have hDeriv := intervalIntegral.integral_hasDerivAt_right (hCont.intervalIntegrable 0 t)
      hMeas hCont.continuousAt
    have hGerm : extend u =ᶠ[𝓝 t] (fun r => M + ∫ s in 0..r, extend c s * extend u s) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
      have hr' : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le⟩
      have h := hValue (clip r)
      change extend u r = _
      rwa [clip_value hr'] at h
    exact hGerm.hasDerivAt_iff.mpr (hDeriv.const_add M)
  · intro v hv
    have hvPath : (1 - a) v = start M := by
      apply BoundedContinuousFunction.ext
      intro t
      change v t - (volterra c v) t = M
      rw [volterra_value]
      exact sub_eq_iff_eq_add.mpr (hv t)
    have h := congrArg (fun L : End => L v) hInv.1
    change inv ((1 - a) v) = v at h
    rw [hvPath] at h
    exact h.symm

run_cmd recordBoundary "ORIGINAL_INTEGRAL_EQUATION_DERIVATIVE_AND_UNIQUENESS"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalMatrixTransportHasItsVolterraInverse
