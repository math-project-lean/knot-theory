import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalStrongCurvatureOnCutoffPlateau

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric KnotHolonomy.FullContracts20261013
open MeasureTheory Set Filter
open scoped _root_.Topology ContDiff ENNReal BigOperators Matrix Matrix.Norms.Elementwise BoundedContinuousFunction

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B472:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_3e00db2f9fbe_B472_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B472" then
    IO.FS.withFile "B472_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private theorem restrict_l6_limit {μ : Measure E4} (P : Set E4) (f g : ℕ → E4 → ℝ)
    (hEq : ∀ n, f n =ᵐ[μ.restrict P] g n)
    (hG : Tendsto (fun n => eLpNorm (g n) 6 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 6 (μ.restrict P)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hG (fun _ => bot_le)
  intro n
  change eLpNorm (f n) 6 (μ.restrict P) ≤ eLpNorm (g n) 6 μ
  rw [eLpNorm_congr_ae (hEq n)]
  exact eLpNorm_mono_measure (g n) Measure.restrict_le_self

private theorem tendsto_l6_add (ν : Measure E4) (f g : ℕ → E4 → ℝ)
    (hf : Tendsto (fun n => eLpNorm (f n) 6 ν) atTop (𝓝 0))
    (hg : Tendsto (fun n => eLpNorm (g n) 6 ν) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n + g n) 6 ν) atTop (𝓝 0) := by
  have h : Tendsto (fun n => eLpNorm (f n) 6 ν + eLpNorm (g n) 6 ν) atTop (𝓝 0) := by
    simpa only [add_zero] using hf.add hg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    (fun _ => eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 6))

private theorem tendsto_l6_finite_sum {ι : Type} [Fintype ι] (ν : Measure E4)
    (f : ι → ℕ → E4 → ℝ) (h : ∀ i, Tendsto (fun n => eLpNorm (f i n) 6 ν) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => ∑ i, f i n x) 6 ν) atTop (𝓝 0) := by
  have hSum : Tendsto (fun n => ∑ i, eLpNorm (f i n) 6 ν) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => h i)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum (fun _ => bot_le)
  intro n
  have hs : (fun x => ∑ i, f i n x) = ∑ i, f i n := by
    funext x
    exact (Finset.sum_apply x Finset.univ (fun i => f i n)).symm
  change eLpNorm (fun x => ∑ i, f i n x) 6 ν ≤ ∑ i, eLpNorm (f i n) 6 ν
  rw [hs]
  exact eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 6)

private theorem tendsto_l6_weighted_bounded_product (ν : Measure E4) (f g : ℕ → E4 → ℝ)
    (κ M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ n, AEStronglyMeasurable (f n) ν) (hg : ∀ n, AEStronglyMeasurable (g n) ν)
    (hBound : ∀ n, ∀ᵐ x ∂ν, ‖g n x‖ ≤ M)
    (hLimit : Tendsto (fun n => eLpNorm (f n) 6 ν) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => κ * f n x * g n x) 6 ν) atTop (𝓝 0) := by
  let C := ‖κ‖ * M
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg _) hM
  have hScale : Tendsto (fun n => eLpNorm (C • f n) 6 ν) atTop (𝓝 0) := by
    simp only [eLpNorm_const_smul]
    have hFinite : ‖C‖ₑ ≠ ⊤ := enorm_ne_top
    simpa only [zero_mul, mul_zero, mul_comm] using ENNReal.Tendsto.mul_const hLimit (Or.inr hFinite)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hScale (fun _ => bot_le)
  intro n
  apply eLpNorm_mono_ae (((hf n).const_mul κ).mul (hg n))
  filter_upwards [hBound n] with x hx
  change ‖κ * f n x * g n x‖ ≤ ‖C • f n x‖
  rw [norm_mul, norm_mul, norm_smul, Real.norm_of_nonneg hC]
  calc
    _ ≤ (‖κ‖ * ‖f n x‖) * M :=
      mul_le_mul_of_nonneg_left hx (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by dsimp [C]; ring

private theorem tendsto_l6_weighted_product_difference (ν : Measure E4)
    (u v : Option ℕ → E4 → ℝ) (κ M : ℝ) (hM : 0 ≤ M)
    (hu : ∀ t, AEStronglyMeasurable (u t) ν ∧ ∀ᵐ x ∂ν, ‖u t x‖ ≤ M)
    (hv : ∀ t, AEStronglyMeasurable (v t) ν ∧ ∀ᵐ x ∂ν, ‖v t x‖ ≤ M)
    (huLim : Tendsto (fun n : ℕ => eLpNorm (fun x => u (some n) x - u none x) 6 ν) atTop (𝓝 0))
    (hvLim : Tendsto (fun n : ℕ => eLpNorm (fun x => v (some n) x - v none x) 6 ν) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => eLpNorm
      (fun x => κ * u (some n) x * v (some n) x - κ * u none x * v none x) 6 ν) atTop (𝓝 0) := by
  let f (n : ℕ) (x : E4) := κ * (u (some n) x - u none x) * v (some n) x
  let g (n : ℕ) (x : E4) := κ * (v (some n) x - v none x) * u none x
  have hf : Tendsto (fun n => eLpNorm (f n) 6 ν) atTop (𝓝 0) :=
    tendsto_l6_weighted_bounded_product ν (fun n x => u (some n) x - u none x)
      (fun n => v (some n)) κ M hM (fun n => (hu (some n)).1.sub (hu none).1)
      (fun n => (hv (some n)).1) (fun n => (hv (some n)).2) huLim
  have hg : Tendsto (fun n => eLpNorm (g n) 6 ν) atTop (𝓝 0) :=
    tendsto_l6_weighted_bounded_product ν (fun n x => v (some n) x - v none x)
      (fun _ => u none) κ M hM (fun n => (hv (some n)).1.sub (hv none).1)
      (fun _ => (hu none).1) (fun _ => (hu none).2) hvLim
  refine (tendsto_l6_add ν f g hf hg).congr' (Eventually.of_forall fun n => ?_)
  congr 1
  funext x
  change f n x + g n x = _
  dsimp [f, g]
  ring

run_cmd recordBoundary "EXACT_RESTRICTED_L6_AND_BOUNDED_PRODUCT_ESTIMATES_READY"

theorem original_same_ordered_physical_curvature_strong_l6_on_plateau :
  let μ : Measure E4 := volume;
  let D := fun (χ : E4 → ℝ) (j : Fin 4) (x : E4) => fderiv ℝ χ x (basis j);
  ∀ (P : Set E4), IsCompact P →
  let ν := μ.restrict P;
  ∀ (χ : E4 → ℝ), (∀ x ∈ P, χ x = 1 ∧ ∀ j, D χ j x = 0) →
  ∀ (m : ℕ) (κ : Fin m → Fin m → Fin m → ℝ)
    (u : Option ℕ → Fin m → Fin 4 → E4 → ℝ)
    (J : Option ℕ → Fin m → Fin 4 → Fin 4 → E4 → ℝ) (M_u : ℝ),
    0 ≤ M_u →
    (∀ n c i, AEStronglyMeasurable (u n c i) ν ∧ ∀ᵐ x ∂ν, ‖u n c i x‖ ≤ M_u) →
    (∀ n c j i, MemLp (J n c j i) 6 ν) →
    (∀ c i, Tendsto (fun n : ℕ => eLpNorm
      (fun x : E4 => χ x * (u (some n) c i x - u none c i x)) 6 μ) atTop (𝓝 0)) →
    (∀ c j i, Tendsto (fun n : ℕ => eLpNorm (fun x : E4 =>
      (χ x * J (some n) c j i x + D χ j x * u (some n) c i x) -
        (χ x * J none c j i x + D χ j x * u none c i x)) 6 μ) atTop (𝓝 0)) →
    let F := fun n c k (x : E4) =>
      J n c (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) x -
      J n c (ASDGeometry.pairSecond k) (ASDGeometry.pairFirst k) x +
      ∑ d : Fin m, ∑ e : Fin m,
        κ c d e * u n d (ASDGeometry.pairFirst k) x * u n e (ASDGeometry.pairSecond k) x;
    (∀ n c k, MemLp (F n c k) 6 ν) ∧
    ∀ c k, Tendsto (fun n : ℕ => eLpNorm (fun x : E4 => F (some n) c k x - F none c k x) 6 ν) atTop (𝓝 0) := by
  intro μ D P hP ν χ hPlateau m κ u J M_u hM hU hJ hUCut hJCut F
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hP.measure_lt_top.ne
  have hPae : ∀ᵐ x ∂ν, x ∈ P := ae_restrict_mem hP.measurableSet
  have hULimit (c : Fin m) (i : Fin 4) :
      Tendsto (fun n : ℕ => eLpNorm
        (fun x : E4 => u (some n) c i x - u none c i x) 6 ν) atTop (𝓝 0) := by
    refine restrict_l6_limit P (fun n x => u (some n) c i x - u none c i x)
      (fun n x => χ x * (u (some n) c i x - u none c i x)) ?_ (hUCut c i)
    intro n
    filter_upwards [hPae] with x hx
    simp only [(hPlateau x hx).1, one_mul]
  have hJLimit (c : Fin m) (j i : Fin 4) :
      Tendsto (fun n : ℕ => eLpNorm
        (fun x : E4 => J (some n) c j i x - J none c j i x) 6 ν) atTop (𝓝 0) := by
    refine restrict_l6_limit P (fun n x => J (some n) c j i x - J none c j i x)
      (fun n x => (χ x * J (some n) c j i x + D χ j x * u (some n) c i x) -
        (χ x * J none c j i x + D χ j x * u none c i x)) ?_ (hJCut c j i)
    intro n
    filter_upwards [hPae] with x hx
    simp only [(hPlateau x hx).1, (hPlateau x hx).2 j, one_mul, zero_mul, add_zero]
  have hU6 (n : Option ℕ) (c : Fin m) (i : Fin 4) : MemLp (u n c i) 6 ν :=
    MemLp.of_bound (hU n c i).1 M_u (hU n c i).2
  have hUTop (n : Option ℕ) (c : Fin m) (i : Fin 4) : MemLp (u n c i) ⊤ ν :=
    memLp_top_of_bound (hU n c i).1 M_u (hU n c i).2
  refine ⟨?_, ?_⟩
  · intro n c k
    let i := ASDGeometry.pairFirst k
    let j := ASDGeometry.pairSecond k
    have hCurvatureProduct (d e : Fin m) :
        MemLp (fun x => κ c d e * u n d i x * u n e j x) 6 ν := by
      have hProd : MemLp (fun x => u n d i x * u n e j x) 6 ν :=
        (hU6 n d i).fun_mul (hUTop n e j)
      have hTerm := hProd.const_mul (κ c d e)
      simpa only [mul_assoc] using hTerm
    have hNonlinear : MemLp (fun x => ∑ d : Fin m, ∑ e : Fin m,
        κ c d e * u n d i x * u n e j x) 6 ν :=
      memLp_finsetSum Finset.univ (fun d _ =>
        memLp_finsetSum Finset.univ (fun e _ => hCurvatureProduct d e))
    exact ((hJ n c i j).sub (hJ n c j i)).add hNonlinear
  intro c k
  let i := ASDGeometry.pairFirst k
  let j := ASDGeometry.pairSecond k
  let f (n : ℕ) (x : E4) := J (some n) c i j x - J none c i j x
  let g (n : ℕ) (x : E4) := J (some n) c j i x - J none c j i x
  let δ (d e : Fin m) (n : ℕ) (x : E4) :=
    κ c d e * u (some n) d i x * u (some n) e j x - κ c d e * u none d i x * u none e j x
  let q (n : ℕ) (x : E4) := ∑ d : Fin m, ∑ e : Fin m, δ d e n x
  have hq : Tendsto (fun n => eLpNorm (q n) 6 ν) atTop (𝓝 0) := by
    apply tendsto_l6_finite_sum ν (fun d n x => ∑ e : Fin m, δ d e n x)
    intro d
    apply tendsto_l6_finite_sum ν (δ d)
    intro e
    exact tendsto_l6_weighted_product_difference ν (fun n => u n d i) (fun n => u n e j)
      (κ c d e) M_u hM (fun n => hU n d i) (fun n => hU n e j) (hULimit d i) (hULimit e j)
  have hNeg : Tendsto (fun n => eLpNorm (-g n) 6 ν) atTop (𝓝 0) := by
    simpa only [eLpNorm_neg] using hJLimit c j i
  have hLinear := tendsto_l6_add ν f (fun n => -g n) (hJLimit c i j) hNeg
  refine (tendsto_l6_add ν (fun n => f n + -g n) q hLinear hq).congr'
    (Eventually.of_forall fun n => ?_)
  congr 1
  funext x
  simp only [F, f, g, q, δ, i, j, Pi.add_apply, Pi.neg_apply, Finset.sum_sub_distrib]
  ring

run_cmd recordBoundary "ORIGINAL_ORDERED_CURVATURE_MEMLP_AND_STRONG_L6_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalStrongCurvatureOnCutoffPlateau
