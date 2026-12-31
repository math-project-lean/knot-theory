import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function
open scoped Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 12500000
open scoped NNReal ENNReal BigOperators
set_option maxHeartbeats 112000000
set_option maxRecDepth 44000
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameDividedColumnSeriesPreservesBothHolderStepsAndTheActualPointwiseLimit

private theorem divided_budget
    (c D : ℕ → ℝ) (b : lp (fun _ : ℕ => ℝ) 1) (R : ℝ)
    (hc : ∀ i, 0 < c i) (hD : ∀ i, 0 ≤ D i ∧ D i / c i ≤ R) :
    Summable (fun i => R * ‖b i‖) ∧
      ∀ i, ‖b i / c i‖ * D i ≤ R * ‖b i‖ := by
  have hb : Summable (fun i => ‖b i‖) := by
    simpa only [ENNReal.toReal_one, Real.rpow_one] using
      (lp.memℓp b).summable (by norm_num)
  refine ⟨hb.mul_left R, ?_⟩
  intro i
  calc
    ‖b i / c i‖ * D i = ‖b i‖ / c i * D i := by
      rw [norm_div, Real.norm_eq_abs (c i), abs_of_pos (hc i)]
    _ = D i / c i * ‖b i‖ := by ring
    _ ≤ R * ‖b i‖ := mul_le_mul_of_nonneg_right (hD i).2 (norm_nonneg _)

private theorem scaled_column
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a D u : ℕ → ℝ} (hbudget : ∀ i, ‖a i‖ * D i ≤ u i)
    (i : ℕ) (v : F) (hv : ‖v‖ ≤ D i) :
    ‖a i • v‖ ≤ u i := by
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans (hbudget i)

-- The same estimate applies in the target space and in the space of derivatives.
private theorem series_on_set
    {E F : Type} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (a D u : ℕ → ℝ) (C p : ℝ) (K : Set E) (f : ℕ → E → F)
    (hu : Summable u) (hC : ∑' i, u i ≤ C)
    (hbudget : ∀ i, ‖a i‖ * D i ≤ u i)
    (hf : ∀ i, ∀ x ∈ K, ‖f i x‖ ≤ D i)
    (hdiff : ∀ i, ∀ x ∈ K, ∀ y ∈ K,
      ‖f i x - f i y‖ ≤ D i * dist x y ^ p) :
    (∀ x ∈ K, HasSum (fun i => a i • f i x) (∑' i, a i • f i x) ∧
      ‖∑' i, a i • f i x‖ ≤ C) ∧
    ∀ x ∈ K, ∀ y ∈ K,
      ‖(∑' i, a i • f i x) - (∑' i, a i • f i y)‖ ≤ C * dist x y ^ p := by
  have hbound (x : E) (hx : x ∈ K) (i : ℕ) : ‖a i • f i x‖ ≤ u i :=
    scaled_column hbudget i (f i x) (hf i x hx)
  have hsum (x : E) (hx : x ∈ K) : Summable (fun i => a i • f i x) :=
    hu.of_norm_bounded (hbound x hx)
  constructor
  · intro x hx
    exact ⟨(hsum x hx).hasSum, (tsum_of_norm_bounded hu.hasSum (hbound x hx)).trans hC⟩
  intro x hx y hy
  let d := dist x y ^ p
  have hd : 0 ≤ d := Real.rpow_nonneg (dist_nonneg) p
  have hterm (i : ℕ) : ‖a i • f i x - a i • f i y‖ ≤ u i * d := by
    rw [← smul_sub, norm_smul]
    calc
      ‖a i‖ * ‖f i x - f i y‖ ≤ ‖a i‖ * (D i * d) :=
        mul_le_mul_of_nonneg_left (hdiff i x hx y hy) (norm_nonneg _)
      _ = ‖a i‖ * D i * d := (mul_assoc _ _ _).symm
      _ ≤ u i * d := mul_le_mul_of_nonneg_right (hbudget i) hd
  rw [← (hsum x hx).tsum_sub (hsum y hy)]
  exact (tsum_of_norm_bounded (hu.hasSum.mul_right d) hterm).trans
    (mul_le_mul_of_nonneg_right hC hd)

private theorem derivative_on_interior
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (a D u : ℕ → ℝ) (K : Set E) (f : ℕ → E → F)
    (hu : Summable u) (hbudget : ∀ i, ‖a i‖ * D i ≤ u i)
    (hf : ∀ i, ∀ x ∈ K,
      HasFDerivAt (f i) (fderiv ℝ (f i) x) x ∧ ‖fderiv ℝ (f i) x‖ ≤ D i)
    (x : E) (hx : x ∈ interior K)
    (hs : Summable (fun i => a i • f i x)) :
    HasFDerivAt (fun y => ∑' i, a i • f i y)
      (∑' i, a i • fderiv ℝ (f i) x) x := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hcenter : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  have hconn : IsPreconnected (Metric.ball x r) :=
    (convex_ball x r).isPreconnected
  let g := fun i y => a i • f i y
  let g' := fun i y => a i • fderiv ℝ (f i) y
  have hderiv (i : ℕ) (y : E) (hy : y ∈ Metric.ball x r) :
      HasFDerivAt (g i) (g' i y) y :=
    (hf i y (hsub hy)).1.const_smul (a i)
  have hbound (i : ℕ) (y : E) (hy : y ∈ Metric.ball x r) :
      ‖g' i y‖ ≤ u i :=
    scaled_column hbudget i (fderiv ℝ (f i) y) (hf i y (hsub hy)).2
  exact hasFDerivAt_tsum_of_isPreconnected (f := g) (f' := g') hu
    Metric.isOpen_ball hconn hderiv hbound hcenter hs hcenter

-- Use a common finite set for the approximating series and its pointwise limit.
private theorem dominated_core_limit
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (a D u : ℕ → ℝ) (v : ℕ → F) (H : ℕ → ℕ → F)
    (hu : Summable u) (hbudget : ∀ i, ‖a i‖ * D i ≤ u i)
    (hs : HasSum (fun i => a i • v i) (∑' i, a i • v i))
    (hH : ∀ n i, ‖H n i‖ ≤ D i)
    (hlim : ∀ i, Tendsto (fun n => H n i) atTop (𝓝 (v i))) :
    (∀ n, Summable (fun i => a i • H n i)) ∧
      Tendsto (fun n => ∑' i, a i • H n i) atTop (𝓝 (∑' i, a i • v i)) := by
  let g := fun i n => a i • H n i
  let z := fun i => a i • v i
  have hbound (i n : ℕ) : ‖g i n‖ ≤ u i :=
    scaled_column hbudget i (H n i) (hH n i)
  constructor
  · intro n
    exact hu.of_norm_bounded (fun i => hbound i n)
  have hunif := tendstoUniformly_tsum (f := g) hu hbound
  have hterm (i : ℕ) : Tendsto (g i) atTop (𝓝 (z i)) :=
    tendsto_const_nhds.smul (hlim i)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hthird : 0 < ε / 3 := by positivity
  have htails := Metric.tendstoUniformly_iff.mp hunif (ε / 3) hthird
  have htarget : Tendsto (fun s : Finset ℕ => ∑ i ∈ s, z i) atTop
      (𝓝 (∑' i, z i)) := hs
  have hend := Metric.tendsto_nhds.mp htarget (ε / 3) hthird
  obtain ⟨s, hs₁, hs₂⟩ := (htails.and hend).exists
  have hfinite : Tendsto (fun n => ∑ i ∈ s, g i n) atTop
      (𝓝 (∑ i ∈ s, z i)) := by
    exact tendsto_finsetSum s (fun i _ => hterm i)
  filter_upwards [Metric.tendsto_nhds.mp hfinite (ε / 3) hthird] with n hn
  calc
    dist (∑' i, g i n) (∑' i, z i) ≤
        dist (∑' i, g i n) (∑ i ∈ s, g i n) +
        dist (∑ i ∈ s, g i n) (∑' i, z i) := dist_triangle _ _ _
    _ ≤ dist (∑' i, g i n) (∑ i ∈ s, g i n) +
        (dist (∑ i ∈ s, g i n) (∑ i ∈ s, z i) +
        dist (∑ i ∈ s, z i) (∑' i, z i)) :=
      add_le_add le_rfl (dist_triangle _ _ _)
    _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add (hs₁ n) (add_lt_add hn hs₂)
    _ = ε := by ring

theorem a_single_divisor_budget_suffices_for_the_real_series_its_derivative_and_the_core_limit :
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F],
    ∀ (c D : ℕ → ℝ) (b : lp (fun _ : ℕ => ℝ) 1) (R : ℝ),
      0 ≤ R → (∀ i, 0 < c i) → (∀ i, 0 ≤ D i ∧ D i / c i ≤ R) →
      let a := fun i => b i / c i
      ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℝ) (K : Set E) (nextStep : Prop),
      let input := fun (i : ℕ) (g : E → F) =>
        (∀ x ∈ K, ‖g x‖ ≤ D i) ∧
        (∀ x ∈ K, ∀ y ∈ K, ‖g x - g y‖ ≤ D i * dist x y ^ p) ∧
        (nextStep →
          (∀ x ∈ K, HasFDerivAt g (fderiv ℝ g x) x ∧ ‖fderiv ℝ g x‖ ≤ D i) ∧
          ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ D i * dist x y ^ p)
      ∀ f : ℕ → E → F, (∀ i, input i (f i)) →
        let Y := fun x => ∑' i, a i • f i x
        (∀ x ∈ K, HasSum (fun i => a i • f i x) (Y x) ∧ ‖Y x‖ ≤ C) ∧
        (∀ x ∈ K, ∀ y ∈ K, ‖Y x - Y y‖ ≤ C * dist x y ^ p) ∧
        (nextStep →
          (∀ x ∈ interior K, HasFDerivAt Y (fderiv ℝ Y x) x ∧
            HasSum (fun i => a i • fderiv ℝ (f i) x) (fderiv ℝ Y x) ∧
            ‖fderiv ℝ Y x‖ ≤ C) ∧
          ∀ x ∈ interior K, ∀ y ∈ interior K,
            ‖fderiv ℝ Y x - fderiv ℝ Y y‖ ≤ C * dist x y ^ p) ∧
        ∀ x ∈ K, ∀ H : ℕ → ℕ → F, (∀ n i, ‖H n i‖ ≤ D i) →
          (∀ i, Tendsto (fun n => H n i) atTop (𝓝 (f i x))) →
            (∀ n, Summable (fun i => a i • H n i)) ∧
            Tendsto (fun n => ∑' i, a i • H n i) atTop (𝓝 (Y x)) := by
  intro E F _ _ _ _ _ c D b R hR hc hD
  let a := fun i => b i / c i
  let u := fun i => R * ‖b i‖
  obtain ⟨hu, hbudget⟩ := divided_budget c D b R hc hD
  have hnonneg (i : ℕ) : 0 ≤ u i := mul_nonneg hR (norm_nonneg _)
  let C := (∑' i, u i) + 1
  have hC : (∑' i, u i) ≤ C := le_add_of_nonneg_right zero_le_one
  have hpos : 0 < C := add_pos_of_nonneg_of_pos (tsum_nonneg hnonneg) zero_lt_one
  refine ⟨C, hpos, ?_⟩
  intro p K nextStep input f hf Y
  have hval (i : ℕ) (x : E) (hx : x ∈ K) : ‖f i x‖ ≤ D i :=
    (hf i).1 x hx
  have hdiff (i : ℕ) (x : E) (hx : x ∈ K) (y : E) (hy : y ∈ K) :
      ‖f i x - f i y‖ ≤ D i * dist x y ^ p :=
    (hf i).2.1 x hx y hy
  obtain ⟨hseries, hholder⟩ :=
    series_on_set a D u C p K f hu hC hbudget hval hdiff
  refine ⟨hseries, hholder, ?_, ?_⟩
  · intro hnext
    let df := fun i => fderiv ℝ (f i)
    let Z := fun x => ∑' i, a i • df i x
    have hderiv (i : ℕ) (x : E) (hx : x ∈ K) :
        HasFDerivAt (f i) (df i x) x ∧ ‖df i x‖ ≤ D i :=
      ((hf i).2.2 hnext).1 x hx
    have hdf (i : ℕ) (x : E) (hx : x ∈ K) : ‖df i x‖ ≤ D i :=
      (hderiv i x hx).2
    have hdfdiff (i : ℕ) (x : E) (hx : x ∈ K) (y : E) (hy : y ∈ K) :
        ‖df i x - df i y‖ ≤ D i * dist x y ^ p :=
      ((hf i).2.2 hnext).2 x hx y hy
    obtain ⟨hdseries, hdholder⟩ :=
      series_on_set a D u C p K df hu hC hbudget hdf hdfdiff
    have hactual (x : E) (hx : x ∈ interior K) :
        HasFDerivAt Y (Z x) x :=
      derivative_on_interior a D u K f hu hbudget hderiv x hx
        (hseries x (interior_subset hx)).1.summable
    have heq (x : E) (hx : x ∈ interior K) :
        fderiv ℝ Y x = Z x := (hactual x hx).fderiv
    constructor
    · intro x hx
      rw [heq x hx]
      exact ⟨hactual x hx, hdseries x (interior_subset hx)⟩
    · intro x hx y hy
      rw [heq x hx, heq y hy]
      exact hdholder x (interior_subset hx) y (interior_subset hy)
  · intro x hx H hH hlim
    exact dominated_core_limit a D u (fun i => f i x) H hu hbudget
      (hseries x hx).1 hH hlim

end KnotHolonomy.ProofExecution20261113.OriginalTheSameDividedColumnSeriesPreservesBothHolderStepsAndTheActualPointwiseLimit
