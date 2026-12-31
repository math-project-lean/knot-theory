import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateCompactHolderSubsequence

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric Set Filter
open scoped Topology ContDiff ENNReal NNReal Pointwise BigOperators BoundedContinuousFunction InnerProductSpace

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B427:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a22bd4f95ccc_B427_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B427" then
    IO.FS.withFile "B427_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private theorem radius_for_power {a ε α : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (hα : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ a * δ ^ α < ε := by
  let t := ε / (a + 1)
  have ha1 : 0 < a + 1 := by linarith
  have ht : 0 < t := div_pos hε ha1
  refine ⟨t ^ α⁻¹, Real.rpow_pos_of_pos ht _, ?_⟩
  have hPow : (t ^ α⁻¹) ^ α = t := by
    rw [← Real.rpow_mul ht.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
  rw [hPow]
  calc
    a * t < (a + 1) * t := mul_lt_mul_of_pos_right (by linarith) ht
    _ = ε := by
      dsimp [t]
      field_simp

private theorem compact_subsequence {K : Set E4} (hK : IsCompact K)
    {B H : ℝ} (hH0 : 0 ≤ H) (u : ℕ → (K →ᵇ ℝ))
    (hBound : ∀ (n : ℕ) (x : K), ‖u n x‖ ≤ B)
    (hHolder : ∀ (n : ℕ) (x y : K), ‖u n x - u n y‖ ≤ H * (dist x y) ^ (1 / 3 : ℝ)) :
    ∃ (s : ℕ → ℕ) (v : K →ᵇ ℝ), StrictMono s ∧ Tendsto (fun n => u (s n)) atTop (𝓝 v) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let A : Set (K →ᵇ ℝ) := Set.range u
  have hValues : ∀ (f : K →ᵇ ℝ) (x : K), f ∈ A → f x ∈ Icc (-B) B := by
    intro f x hf
    obtain ⟨n, rfl⟩ := hf
    have hn := hBound n x
    rw [Real.norm_eq_abs] at hn
    exact abs_le.mp hn
  have hUniform : UniformEquicontinuous ((↑) : A → K → ℝ) := by
    apply Metric.uniformEquicontinuous_iff.mpr
    intro ε hε
    have hThird : 0 < (1 / 3 : ℝ) := by norm_num
    obtain ⟨δ, hδ, hδε⟩ := radius_for_power hH0 hε hThird
    refine ⟨δ, hδ, ?_⟩
    intro x y hxy f
    have hf : f.val ∈ Set.range u := f.property
    obtain ⟨n, hn⟩ := hf
    change dist (f.val x) (f.val y) < ε
    rw [← hn, dist_eq_norm]
    exact ((hHolder n x y).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hxy.le hThird.le) hH0)).trans_lt hδε
  have hClosure : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Icc (-B) B) isCompact_Icc A hValues
      hUniform.equicontinuous
  have hMem (n : ℕ) : u n ∈ closure A := subset_closure ⟨n, rfl⟩
  obtain ⟨v, _, s, hs, hLimit⟩ := hClosure.tendsto_subseq hMem
  exact ⟨s, v, hs, hLimit⟩

run_cmd recordBoundary "ACTUAL_ARZELA_ASCOLI_COMPACT_SUBSEQUENCE_READY"

private theorem subcritical_difference {K : Set E4} {H : ℝ}
    (hH0 : 0 ≤ H) (u : ℕ → (K →ᵇ ℝ)) (v : K →ᵇ ℝ)
    (hLimit : Tendsto u atTop (𝓝 v))
    (hU : ∀ (n : ℕ) (x y : K), ‖u n x - u n y‖ ≤ H * (dist x y) ^ (1 / 3 : ℝ))
    (hV : ∀ x y : K, ‖v x - v y‖ ≤ H * (dist x y) ^ (1 / 3 : ℝ))
    (β ε : ℝ) (hβ : 0 < β) (hβThird : β < (1 / 3 : ℝ)) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x y : K,
      ‖(u n x - v x) - (u n y - v y)‖ ≤ ε * (dist x y) ^ β := by
  have hGap : 0 < (1 / 3 : ℝ) - β := sub_pos.mpr hβThird
  have hTwoH : 0 ≤ 2 * H := mul_nonneg (by norm_num) hH0
  obtain ⟨δ, hδ, hSmall⟩ := radius_for_power hTwoH hε hGap
  have hTolerance : 0 < ε * δ ^ β / 2 := half_pos (mul_pos hε (Real.rpow_pos_of_pos hδ β))
  have hNear := Metric.tendsto_nhds.1 hLimit _ hTolerance
  filter_upwards [hNear] with n hn
  intro x y
  by_cases hxy : dist x y ≤ δ
  · have hPower :
        (dist x y) ^ (1 / 3 : ℝ) = (dist x y) ^ ((1 / 3 : ℝ) - β) * (dist x y) ^ β := by
      rw [← Real.rpow_add_of_nonneg dist_nonneg hGap.le hβ.le, sub_add_cancel]
    have hScale : 2 * H * (dist x y) ^ ((1 / 3 : ℝ) - β) ≤ ε :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hxy hGap.le) hTwoH).trans
        hSmall.le
    calc
      _ = ‖(u n x - u n y) - (v x - v y)‖ := congrArg (fun t : ℝ => ‖t‖) (by ring)
      _ ≤ ‖u n x - u n y‖ + ‖v x - v y‖ := norm_sub_le _ _
      _ ≤ H * (dist x y) ^ (1 / 3 : ℝ) + H * (dist x y) ^ (1 / 3 : ℝ) :=
        add_le_add (hU n x y) (hV x y)
      _ = (2 * H * (dist x y) ^ ((1 / 3 : ℝ) - β)) * (dist x y) ^ β := by rw [hPower]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hScale (Real.rpow_nonneg dist_nonneg _)
  · have hPoint (z : K) : ‖u n z - v z‖ ≤ dist (u n) v := by
      rw [← dist_eq_norm]
      exact BoundedContinuousFunction.dist_coe_le_dist z
    calc
      _ ≤ ‖u n x - v x‖ + ‖u n y - v y‖ := norm_sub_le _ _
      _ ≤ dist (u n) v + dist (u n) v := add_le_add (hPoint x) (hPoint y)
      _ ≤ ε * δ ^ β := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hδ.le (lt_of_not_ge hxy).le hβ.le) hε.le

run_cmd recordBoundary "TWO_DISTANCE_SCALES_SUBCRITICAL_DIFFERENCE_READY"

theorem original_four_coordinate_compact_holder_subsequence :
∀ (K : Set E4), IsCompact K →
  ∀ (B H : ℝ), 0 ≤ B → 0 ≤ H →
  ∀ u : ℕ → (K →ᵇ ℝ),
    (∀ (n : ℕ) (x : K), ‖u n x‖ ≤ B) →
    (∀ (n : ℕ) (x y : K), ‖u n x - u n y‖ ≤ H * (dist x y) ^ (1 / 3 : ℝ)) →
    ∃ (s : ℕ → ℕ) (v : K →ᵇ ℝ),
      StrictMono s ∧ Tendsto (fun n => u (s n)) atTop (𝓝 v) ∧
      (∀ x : K, ‖v x‖ ≤ B) ∧
      (∀ x y : K, ‖v x - v y‖ ≤ H * (dist x y) ^ (1 / 3 : ℝ)) ∧
      (∀ (β ε : ℝ), 0 < β → β < (1 / 3 : ℝ) → 0 < ε →
        ∀ᶠ n in atTop, ∀ x y : K,
          ‖(u (s n) x - v x) - (u (s n) y - v y)‖ ≤ ε * (dist x y) ^ β) := by
  intro K hK B H _ hH0 u hBound hHolder
  obtain ⟨s, v, hs, hLimit⟩ := compact_subsequence hK hH0 u hBound hHolder
  have hEval (x : K) : Tendsto (fun n => u (s n) x) atTop (𝓝 (v x)) :=
    ((BoundedContinuousFunction.lipschitz_eval_const x).continuous.tendsto v).comp hLimit
  have hvBound (x : K) : ‖v x‖ ≤ B :=
    le_of_tendsto' (hEval x).norm (fun n => hBound (s n) x)
  have hvHolder (x y : K) : ‖v x - v y‖ ≤ H * (dist x y) ^ (1 / 3 : ℝ) :=
    le_of_tendsto' ((hEval x).sub (hEval y)).norm (fun n => hHolder (s n) x y)
  exact ⟨s, v, hs, hLimit, hvBound, hvHolder,
    subcritical_difference hH0 (fun n => u (s n)) v hLimit
      (fun n x y => hHolder (s n) x y) hvHolder⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateCompactHolderSubsequence
