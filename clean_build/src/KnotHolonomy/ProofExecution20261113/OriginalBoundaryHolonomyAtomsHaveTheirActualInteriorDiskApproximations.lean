import KnotHolonomy.FullContracts20261013.CobordismPerturbations
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section
open Filter Function Set MeasureTheory
open scoped Topology ContDiff
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerPerturbations

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 4000000

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomsHaveTheirActualInteriorDiskApproximations

private def disk_inner_radius (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private theorem disk_inner_radius_range (n : ℕ) :
    0 < disk_inner_radius n ∧ disk_inner_radius n < 1 := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hp : 0 < (n : ℝ) + 2 := by linarith
  have hlt : (1 : ℝ) / ((n : ℝ) + 2) < 1 := (div_lt_one hp).2 (by linarith)
  have hpos := div_pos (show (0 : ℝ) < 1 by norm_num) hp
  unfold disk_inner_radius
  constructor <;> linarith

private def interior_disk_bump (n : ℕ) : ContDiffBump (0 : ℂ) where
  rIn := disk_inner_radius n
  rOut := (disk_inner_radius n + 1) / 2
  rIn_pos := (disk_inner_radius_range n).1
  rIn_lt_rOut := by have h := (disk_inner_radius_range n).2; linarith

private theorem interior_disk_bump_outer (n : ℕ) :
    0 < (interior_disk_bump n).rOut ∧ (interior_disk_bump n).rOut < 1 := by
  have h := disk_inner_radius_range n
  change 0 < (disk_inner_radius n + 1) / 2 ∧ (disk_inner_radius n + 1) / 2 < 1
  constructor <;> linarith [h.1, h.2]

private theorem interior_disk_bump_tendsto {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun n => interior_disk_bump n z) atTop (nhds 1) := by
  have hv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) := by
    have hshift := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.comp (tendsto_add_atTop_nat 1)
    apply hshift.congr
    intro n
    change (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) = 1 / ((n : ℝ) + 2)
    norm_num [Nat.cast_add, add_assoc]
  have hi : Tendsto disk_inner_radius atTop (nhds 1) := by
    unfold disk_inner_radius
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hv
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [hi.eventually (Ioi_mem_nhds hz)] with n hn
  apply (interior_disk_bump n).one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  change ‖z‖ ≤ disk_inner_radius n
  exact le_of_lt hn

private theorem cutoff_mul_integrable {μ : Measure ℂ} {χ f : ℂ → ℝ}
    (hc : Continuous χ) (hχ : ∀ z, χ z ∈ Icc (0 : ℝ) 1) (hf : Integrable f μ) :
    Integrable (fun z => χ z * f z) μ := by
  refine hf.norm.mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards with z
  rw [norm_mul, Real.norm_of_nonneg (hχ z).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hχ z).2

private theorem cutoff_integral_tendsto {μ : Measure ℂ} {f : ℂ → ℝ} {χ : ℕ → ℂ → ℝ}
    (hc : ∀ n, Continuous (χ n)) (hχ : ∀ n z, χ n z ∈ Icc (0 : ℝ) 1)
    (hlim : ∀ z : ℂ, ‖z‖ < 1 → Tendsto (fun n => χ n z) atTop (nhds 1))
    (hf : Integrable f μ) (hae : ∀ᵐ z ∂μ, ‖z‖ < 1 ∨ f z = 0) :
    Tendsto (fun n => ∫ z, χ n z * f z ∂μ) atTop (nhds (∫ z, f z ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun z => ‖f z‖)
    (fun n => (cutoff_mul_integrable (hc n) (hχ n) hf).aestronglyMeasurable) hf.norm
  · intro n
    filter_upwards with z
    rw [norm_mul, Real.norm_of_nonneg (hχ n z).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ n z).2
  · filter_upwards [hae] with z hz
    rcases hz with hz | hz
    · simpa only [one_mul] using (hlim z hz).mul (tendsto_const_nhds (x := f z))
    · simp only [hz, mul_zero]
      exact tendsto_const_nhds

private theorem disk_boundary_compl_ae : ∀ᵐ z : ℂ ∂volume, ‖z‖ ≠ 1 := by
  have h : {z : ℂ | ¬ ‖z‖ ≠ 1} = Metric.sphere 0 1 := by
    ext z
    simp only [mem_ofPred_eq, not_not, Metric.mem_sphere, dist_zero_right]
  rw [ae_iff, h]
  exact Measure.addHaar_sphere (volume : Measure ℂ) (0 : ℂ) 1

private theorem disk_density_tendsto_abs_error {μ : Measure ℂ} {f : ℂ → ℝ}
    {χ : ℕ → ℂ → ℝ} {m : ℕ → ℝ}
    (hc : ∀ n, Continuous (χ n)) (hχ : ∀ n z, χ n z ∈ Icc (0 : ℝ) 1)
    (hlim : ∀ᵐ z ∂μ, Tendsto (fun n => χ n z) atTop (nhds 1))
    (hf : Integrable f μ) (hm : Tendsto m atTop (nhds 1)) (hpos : ∀ n, (1 / 2 : ℝ) < m n) :
    Tendsto (fun n => ∫ z, |χ n z * f z / m n - f z| ∂μ) atTop (nhds 0) := by
  have hInt (n : ℕ) : Integrable (fun z => χ n z * f z / m n - f z) μ :=
    ((cutoff_mul_integrable (hc n) (hχ n) hf).div_const _).sub hf
  have hBound (n : ℕ) (z : ℂ) : |χ n z * f z / m n| ≤ 2 * ‖f z‖ := by
    have hp : 0 < m n := by linarith [hpos n]
    rw [abs_div, abs_of_pos hp, abs_mul, abs_of_nonneg (hχ n z).1]
    calc
      _ ≤ |f z| / m n :=
        div_le_div_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) (hχ n z).2) hp.le
      _ ≤ 2 * ‖f z‖ := by
        rw [Real.norm_eq_abs, div_le_iff₀ hp]
        nlinarith [mul_nonneg (abs_nonneg (f z)) (sub_nonneg.mpr (hpos n).le)]
  rw [← integral_zero ℂ (G := ℝ) (μ := μ)]
  apply tendsto_integral_of_dominated_convergence (fun z => 3 * ‖f z‖)
    (fun n => (hInt n).abs.aestronglyMeasurable) (hf.norm.const_mul 3)
  · intro n
    filter_upwards with z
    change ‖|χ n z * f z / m n - f z|‖ ≤ 3 * ‖f z‖
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    calc
      _ ≤ |χ n z * f z / m n| + |f z| := abs_sub _ _
      _ ≤ 3 * ‖f z‖ := by rw [← Real.norm_eq_abs (f z)]; linarith [hBound n z]
  · filter_upwards [hlim] with z hz
    have hd : Tendsto (fun n => χ n z * f z / m n) atTop (nhds (f z)) := by
      have hDiv := (hz.mul (tendsto_const_nhds (x := f z))).div hm (by norm_num)
      change Tendsto (fun n => χ n z * f z / m n) atTop (nhds ((1 * f z) / 1)) at hDiv
      simpa only [one_mul, div_one] using hDiv
    simpa only [sub_self, abs_zero] using (hd.sub (tendsto_const_nhds (x := f z))).abs

theorem the_same_original_boundary_holonomy_atoms_have_their_actual_interior_disk_approximations :
∀ (K : Representative) (P : IntrinsicGenerator K),
    IntrinsicGeneratorBasicGoal P →
    let Ω := Metric.closedBall (0 : ℂ) 1
    let μD := (volume : Measure ℂ).restrict Ω
    let ρ := P.disk_density.density
    ∃ (χ : ℕ → ℂ → ℝ) (r : ℕ → ℝ) (D : ℕ → IntrinsicDiskForm),
      (∀ n, 0 < r n ∧ r n < 1 ∧ ContDiff ℝ ∞ (χ n) ∧
        (∀ z, χ n z ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ z : ℂ, r n ≤ ‖z‖ → χ n z = 0)) ∧
      (∀ z : ℂ, ‖z‖ < 1 → Tendsto (fun n => χ n z) atTop (nhds 1)) ∧
      let m := fun n => ∫ z, χ n z * ρ z ∂μD
      (∀ n, (1 / 2 : ℝ) < m n) ∧ Tendsto m atTop (nhds 1) ∧
      (∀ n z, (D n).density z = χ n z * ρ z / m n) ∧
      (∀ n, ContDiff ℝ ∞ (D n).density ∧
        HasCompactSupport (D n).density ∧
        (∀ z : ℂ, r n ≤ ‖z‖ → (D n).density z = 0)) ∧
      Tendsto (fun n => ∫ z, |(D n).density z - ρ z| ∂μD) atTop (nhds 0) ∧
      (∀ (f : ℂ → ℝ) (M : ℝ), 0 ≤ M →
        AEStronglyMeasurable f μD → (∀ᵐ z ∂μD, |f z| ≤ M) →
        ∀ n, |∫ z, ((D n).density z - ρ z) * f z ∂μD| ≤
          M * (∫ z, |(D n).density z - ρ z| ∂μD)) ∧
      let Q := fun n => { P with disk_density := D n }
      (∀ n A, Integrable (intrinsicIntegrand (Q n) A) volume ∧
        intrinsicValue (Q n) A =
          (m n)⁻¹ * (∫ z : ℂ, χ n z * intrinsicIntegrand P A z)) ∧
      ∀ A, Tendsto (fun n => intrinsicValue (Q n) A) atTop (nhds (intrinsicValue P A)) := by
  intro K P hBasic Ω μD ρ
  have hΩ : MeasurableSet Ω := Metric.isClosed_closedBall.measurableSet
  have hInside : ∀ᵐ z ∂μD, ‖z‖ < 1 := by
    have hBound : ∀ᵐ z ∂μD, z ∈ Ω := ae_restrict_mem hΩ
    have hNotBoundary : ∀ᵐ z : ℂ ∂μD, ‖z‖ ≠ 1 :=
      ae_mono Measure.restrict_le_self disk_boundary_compl_ae
    filter_upwards [hBound, hNotBoundary] with z hz hn
    have hz' : ‖z‖ ≤ 1 := by simpa only [Ω, Metric.mem_closedBall, dist_zero_right] using hz
    exact lt_of_le_of_ne hz' hn
  have hρ : Integrable ρ μD := by
    have hCont : ContinuousOn ρ Ω := by
      intro z hz
      have hz' : ‖z‖ ≤ 1 := by simpa only [Ω, Metric.mem_closedBall, dist_zero_right] using hz
      exact (P.disk_density.smooth_at z hz').continuousAt.continuousWithinAt
    exact hCont.integrableOn_compact (isCompact_closedBall _ _)
  let η (n : ℕ) : ℂ → ℝ := interior_disk_bump n
  have hηSmooth (n : ℕ) : ContDiff ℝ ∞ (η n) := (interior_disk_bump n).contDiff
  have hηBound (n : ℕ) (z : ℂ) : η n z ∈ Icc (0 : ℝ) 1 :=
    ⟨(interior_disk_bump n).nonneg, (interior_disk_bump n).le_one⟩
  have hηTendsto (z : ℂ) (hz : ‖z‖ < 1) : Tendsto (fun n => η n z) atTop (nhds 1) :=
    interior_disk_bump_tendsto hz
  let initialMass (n : ℕ) : ℝ := ∫ z, η n z * ρ z ∂μD
  have hInitialMass : Tendsto initialMass atTop (nhds 1) := by
    rw [← P.disk_density.normalized]
    exact cutoff_integral_tendsto (fun n => (hηSmooth n).continuous) hηBound hηTendsto hρ
      (hInside.mono fun _ hz => Or.inl hz)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hInitialMass.eventually (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)))
  let χ (n : ℕ) := η (n + N)
  let r (n : ℕ) := (interior_disk_bump (n + N)).rOut
  let m (n : ℕ) := ∫ z, χ n z * ρ z ∂μD
  have hχSmooth (n : ℕ) : ContDiff ℝ ∞ (χ n) := hηSmooth (n + N)
  have hχBound (n : ℕ) (z : ℂ) : χ n z ∈ Icc (0 : ℝ) 1 := hηBound (n + N) z
  have hχZero (n : ℕ) (z : ℂ) (hz : r n ≤ ‖z‖) : χ n z = 0 :=
    (interior_disk_bump (n + N)).zero_of_le_dist (by simpa only [dist_zero_right] using hz)
  have hχTendsto (z : ℂ) (hz : ‖z‖ < 1) : Tendsto (fun n => χ n z) atTop (nhds 1) :=
    (hηTendsto z hz).comp (tendsto_add_atTop_nat N)
  have hmPos (n : ℕ) : (1 / 2 : ℝ) < m n :=
    hN (n + N) (Nat.le_add_left N n)
  have hm : Tendsto m atTop (nhds 1) := hInitialMass.comp (tendsto_add_atTop_nat N)
  let density (n : ℕ) (z : ℂ) : ℝ := χ n z * ρ z / m n
  have hDensityZero (n : ℕ) (z : ℂ) (hz : r n ≤ ‖z‖) : density n z = 0 := by
    simp only [density, hχZero n z hz, zero_mul, zero_div]
  have hDensitySmooth (n : ℕ) : ContDiff ℝ ∞ (density n) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : ‖z‖ ≤ 1
    · exact ((hχSmooth n).contDiffAt.mul (P.disk_density.smooth_at z hz)).div_const _
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have hOpen : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hOpen.mem_nhds (lt_of_not_ge hz)] with w hw
      exact hDensityZero n w <| le_trans (interior_disk_bump_outer (n + N)).2.le (le_of_lt hw)
  have hDensitySupport (n : ℕ) : HasCompactSupport (density n) := by
    simp only [density, div_eq_mul_inv]
    exact ((interior_disk_bump (n + N)).hasCompactSupport.mul_right (f' := ρ)).mul_right
  have hNormalized (n : ℕ) : ∫ z, density n z ∂μD = 1 := by
    have hNonzero : m n ≠ 0 := by linarith [hmPos n]
    exact (integral_div (m n) (fun z => χ n z * ρ z)).trans (div_self hNonzero)
  let D (n : ℕ) : IntrinsicDiskForm :=
    ⟨density n, fun _ _ => (hDensitySmooth n).contDiffAt, hNormalized n⟩
  have hL1 : Tendsto (fun n => ∫ z, |(D n).density z - ρ z| ∂μD) atTop (nhds 0) :=
    disk_density_tendsto_abs_error (fun n => (hχSmooth n).continuous) hχBound
      (hInside.mono fun z hz => hχTendsto z hz) hρ hm hmPos
  have hTest (f : ℂ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hf : AEStronglyMeasurable f μD)
      (hBound : ∀ᵐ z ∂μD, |f z| ≤ M) (n : ℕ) :
      |∫ z, ((D n).density z - ρ z) * f z ∂μD| ≤
        M * (∫ z, |(D n).density z - ρ z| ∂μD) := by
    let e (z : ℂ) := (D n).density z - ρ z
    change |∫ z, e z * f z ∂μD| ≤ M * (∫ z, |e z| ∂μD)
    have hD : Integrable (D n).density μD :=
      (cutoff_mul_integrable (hχSmooth n).continuous (hχBound n) hρ).div_const _
    have he : Integrable e μD := hD.sub hρ
    have hDom : ∀ᵐ z ∂μD, ‖e z * f z‖ ≤ M * |e z| := by
      filter_upwards [hBound] with z hz
      rw [Real.norm_eq_abs, abs_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
    have hProd : Integrable (fun z => e z * f z) μD :=
      (he.abs.const_mul M).mono' (he.aestronglyMeasurable.mul hf) hDom
    calc
      _ ≤ ∫ z, ‖e z * f z‖ ∂μD := by simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := μD) (fun z => e z * f z)
      _ ≤ ∫ z, M * |e z| ∂μD := integral_mono_ae hProd.norm (he.abs.const_mul M) hDom
      _ = _ := integral_const_mul _ _
  let Q (n : ℕ) := { P with disk_density := D n }
  have hIntegrand (n : ℕ) (A : SmoothConnection K) :
      intrinsicIntegrand (Q n) A = fun z => (m n)⁻¹ * (χ n z * intrinsicIntegrand P A z) := by
    funext z
    by_cases hz : ‖z‖ ≤ 1
    · simp only [intrinsicIntegrand, dite_eq_left hz]
      change (χ n z * ρ z / m n) * P.class_function.scalar (intrinsicHolonomyTuple P A z hz) =
        (m n)⁻¹ * (χ n z * (ρ z * P.class_function.scalar (intrinsicHolonomyTuple P A z hz)))
      rw [div_eq_mul_inv]
      ring
    · simp only [intrinsicIntegrand, dite_eq_right hz, mul_zero]
  have hValue (n : ℕ) (A : SmoothConnection K) :
      Integrable (intrinsicIntegrand (Q n) A) volume ∧
      intrinsicValue (Q n) A = (m n)⁻¹ * (∫ z : ℂ, χ n z * intrinsicIntegrand P A z) := by
    constructor
    · rw [hIntegrand]
      exact (cutoff_mul_integrable (hχSmooth n).continuous (hχBound n) (hBasic.1 A)).const_mul _
    · rw [intrinsicValue, hIntegrand, integral_const_mul]
  refine ⟨χ, r, D, ?_, hχTendsto, hmPos, hm, fun _ _ => rfl, ?_, hL1, hTest, hValue, ?_⟩
  · intro n
    have hr := interior_disk_bump_outer (n + N)
    exact ⟨hr.1, hr.2, hχSmooth n, hχBound n, hχZero n⟩
  · exact fun n => ⟨hDensitySmooth n, hDensitySupport n, hDensityZero n⟩
  intro A
  have hCut : Tendsto (fun n => ∫ z : ℂ, χ n z * intrinsicIntegrand P A z) atTop
      (nhds (intrinsicValue P A)) := by
    apply cutoff_integral_tendsto (fun n => (hχSmooth n).continuous) hχBound hχTendsto (hBasic.1 A)
    filter_upwards [disk_boundary_compl_ae] with z hz
    by_cases hz' : ‖z‖ < 1
    · exact Or.inl hz'
    · exact Or.inr (by simp only [intrinsicIntegrand, dite_eq_right
        (fun h => hz (le_antisymm h (le_of_not_gt hz')))])
  have hInv : Tendsto (fun n => (m n)⁻¹) atTop (nhds 1) := by
    simpa only [inv_one] using hm.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  have hMul : Tendsto (fun n => (m n)⁻¹ * (∫ z : ℂ, χ n z * intrinsicIntegrand P A z))
      atTop (nhds (intrinsicValue P A)) := by
    simpa only [one_mul] using hInv.mul hCut
  exact hMul.congr (fun n => (hValue n A).2.symm)

#print axioms the_same_original_boundary_holonomy_atoms_have_their_actual_interior_disk_approximations

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomsHaveTheirActualInteriorDiskApproximations
