import KnotHolonomy.ProofExecution20261113.OriginalCompactAdjointSobolevCoulombProduct
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology ContDiff ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "Quat" => Quaternion ℝ

open scoped BoundedContinuousFunction

namespace KnotHolonomy.ProofExecution20261113.OriginalTheFourFirstRowsBoundTheSameQuaternionSubsequenceOnOneClosedBall

open private opNorm_le_sum_basis from
  KnotHolonomy.ProofExecution20261113.OriginalCompactAdjointSobolevCoulombProduct

/- First use the four row inequalities at a single point. The same
estimate will be used twice, with a peak and then a common bound. -/
private lemma rows_at_point
    {W : E4 → Quat} {z : E4} {L H : ℝ}
    (hL : 0 ≤ L)
    (hval : ‖W z‖ ≤ H)
    (hrows : ∀ i : Fin 4,
      ‖fderiv ℝ W z (EuclideanSpace.single i (1 : ℝ))‖ ≤ L * (1 + ‖W z‖)) :
    ‖fderiv ℝ W z‖ ≤ 4 * (L * (1 + H)) := by
  let T := fderiv ℝ W z
  have hrow (i : Fin 4) :
      ‖T (EuclideanSpace.single i (1 : ℝ))‖ ≤ L * (1 + H) :=
    (hrows i).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hval) hL)
  calc
    ‖T‖ ≤ ∑ i : Fin 4, ‖T (EuclideanSpace.single i (1 : ℝ))‖ :=
      opNorm_le_sum_basis T
    _ ≤ ∑ _i : Fin 4, L * (1 + H) :=
      Finset.sum_le_sum fun i _ => hrow i
    _ = 4 * (L * (1 + H)) := by simp

/- At boundary points the derivative is the ambient derivative.
Differentiability is obtained on the open neighborhood O. -/
private lemma closed_ball_variation
    {x : E4} {r B : ℝ} {O : Set E4} {W : E4 → Quat}
    (hO : IsOpen O)
    (hKO : Metric.closedBall x r ⊆ O)
    (hd : ContDiffOn ℝ 1 W O)
    (hb : ∀ z ∈ Metric.closedBall x r, ‖fderiv ℝ W z‖ ≤ B) :
    ∀ y ∈ Metric.closedBall x r, ∀ z ∈ Metric.closedBall x r,
      dist (W y) (W z) ≤ B * dist y z := by
  have hdiff : ∀ z ∈ Metric.closedBall x r, DifferentiableAt ℝ W z := by
    intro z hz
    exact hd.differentiableOn_one.differentiableAt (hO.mem_nhds (hKO hz))
  have hconv : Convex ℝ (Metric.closedBall x r) := convex_closedBall x r
  intro y hy z hz
  rw [dist_eq_norm, dist_eq_norm]
  exact hconv.norm_image_sub_le_of_norm_fderiv_le hdiff hb hz hy

private lemma diameter_bound
    {x p z : E4} {r : ℝ}
    (hp : p ∈ Metric.closedBall x r)
    (hz : z ∈ Metric.closedBall x r) :
    dist p z ≤ 2 * r := by
  have hpx : dist p x ≤ r := Metric.mem_closedBall.mp hp
  have hxz : dist x z ≤ r := by
    rw [dist_comm]
    exact Metric.mem_closedBall.mp hz
  calc
    dist p z ≤ dist p x + dist x z := dist_triangle _ _ _
    _ ≤ r + r := add_le_add hpx hxz
    _ = 2 * r := (two_mul r).symm

private lemma absorb_diameter
    {r L M d : ℝ}
    (hL : 0 ≤ L)
    (hM : 0 ≤ M)
    (hsmall : 16 * r * L ≤ 1)
    (hd : d ≤ 2 * r) :
    4 * (L * (1 + M)) * d ≤ (1 + M) / 2 := by
  have hnonneg : 0 ≤ 4 * (L * (1 + M)) := by positivity
  calc
    4 * (L * (1 + M)) * d
        ≤ 4 * (L * (1 + M)) * (2 * r) :=
      mul_le_mul_of_nonneg_left hd hnonneg
    _ = (16 * r * L) * ((1 + M) / 2) := by ring
    _ ≤ 1 * ((1 + M) / 2) :=
      mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ = (1 + M) / 2 := one_mul _

/- Work with W throughout the mean value argument. Differentiating its
norm would require controlling zeros before obtaining a bound. -/
private lemma norm_floor_from_peak
    {x p : E4} {r L : ℝ} {O : Set E4} {W : E4 → Quat}
    (hL : 0 ≤ L)
    (hsmall : 16 * r * L ≤ 1)
    (hO : IsOpen O)
    (hKO : Metric.closedBall x r ⊆ O)
    (hd : ContDiffOn ℝ 1 W O)
    (hrows : ∀ i : Fin 4, ∀ z ∈ Metric.closedBall x r,
      ‖fderiv ℝ W z (EuclideanSpace.single i (1 : ℝ))‖ ≤ L * (1 + ‖W z‖))
    (hp : p ∈ Metric.closedBall x r)
    (hmax : ∀ z ∈ Metric.closedBall x r, ‖W z‖ ≤ ‖W p‖) :
    ∀ z ∈ Metric.closedBall x r, (‖W p‖ - 1) / 2 ≤ ‖W z‖ := by
  have hb : ∀ z ∈ Metric.closedBall x r,
      ‖fderiv ℝ W z‖ ≤ 4 * (L * (1 + ‖W p‖)) := by
    intro z hz
    exact rows_at_point hL (hmax z hz) (fun i => hrows i z hz)
  have hvar := closed_ball_variation hO hKO hd hb
  intro z hz
  have hdrop : ‖W p‖ - ‖W z‖ ≤ (1 + ‖W p‖) / 2 := by
    calc
      ‖W p‖ - ‖W z‖ ≤ ‖W p - W z‖ := norm_sub_norm_le _ _
      _ = dist (W p) (W z) := (dist_eq_norm _ _).symm
      _ ≤ 4 * (L * (1 + ‖W p‖)) * dist p z := hvar p hp z hz
      _ ≤ (1 + ‖W p‖) / 2 :=
        absorb_diameter hL (norm_nonneg _) hsmall (diameter_bound hp hz)
  linarith only [hdrop]

private lemma ball_real_volume_pos
    {x : E4} {r : ℝ} (hr : 0 < r) :
    0 < (volume (Metric.closedBall x r)).toReal := by
  have hpos : 0 < volume (Metric.closedBall x r) :=
    Metric.measure_closedBall_pos volume x hr
  have hfin : volume (Metric.closedBall x r) ≠ (⊤ : ℝ≥0∞) :=
    (isCompact_closedBall x r).measure_lt_top.ne
  exact ENNReal.toReal_pos hpos.ne' hfin

private lemma compare_floor_integral
    {x : E4} {r b : ℝ} {W : E4 → Quat}
    (hc : ContinuousOn W (Metric.closedBall x r))
    (hfloor : ∀ z ∈ Metric.closedBall x r, b ≤ ‖W z‖) :
    (volume (Metric.closedBall x r)).toReal * b ≤
      ∫ z in Metric.closedBall x r, ‖W z‖ := by
  let K := Metric.closedBall x r
  have hK : IsCompact K := isCompact_closedBall x r
  have hconst : IntegrableOn (fun _ : E4 => b) K volume :=
    integrableOn_const hK.measure_lt_top.ne
  have hint : IntegrableOn (fun z => ‖W z‖) K volume :=
    hc.norm.integrableOn_compact hK
  calc
    (volume K).toReal * b = ∫ _z in K, b := by
      rw [setIntegral_const, measureReal_def, smul_eq_mul]
    _ ≤ ∫ z in K, ‖W z‖ :=
      setIntegral_mono_on hconst hint measurableSet_closedBall hfloor

private lemma bound_from_local_budget
    {x : E4} {r L A : ℝ} {O : Set E4} {W : E4 → Quat}
    (hr : 0 < r)
    (hL : 0 ≤ L)
    (hsmall : 16 * r * L ≤ 1)
    (hO : IsOpen O)
    (hKO : Metric.closedBall x r ⊆ O)
    (hd : ContDiffOn ℝ 1 W O)
    (hbudget : (∫ z in Metric.closedBall x r, ‖W z‖) ≤ A)
    (hrows : ∀ i : Fin 4, ∀ z ∈ Metric.closedBall x r,
      ‖fderiv ℝ W z (EuclideanSpace.single i (1 : ℝ))‖ ≤ L * (1 + ‖W z‖)) :
    ∀ z ∈ Metric.closedBall x r,
      ‖W z‖ ≤ 1 + 2 * A / (volume (Metric.closedBall x r)).toReal := by
  have hc := hd.continuousOn.mono hKO
  have hne : (Metric.closedBall x r).Nonempty :=
    ⟨x, Metric.mem_closedBall_self hr.le⟩
  obtain ⟨p, hp, hpeak⟩ :=
    (isCompact_closedBall x r).exists_isMaxOn hne hc.norm
  have hmax : ∀ z ∈ Metric.closedBall x r, ‖W z‖ ≤ ‖W p‖ :=
    fun _ hz => hpeak hz
  have hfloor := norm_floor_from_peak hL hsmall hO hKO hd hrows hp hmax
  have hmul : (volume (Metric.closedBall x r)).toReal * ((‖W p‖ - 1) / 2) ≤ A :=
    (compare_floor_integral hc hfloor).trans hbudget
  have hvol := ball_real_volume_pos (x := x) hr
  have hdiv : ‖W p‖ - 1 ≤ 2 * A / (volume (Metric.closedBall x r)).toReal := by
    apply (le_div_iff₀ hvol).2
    linarith only [hmul]
  intro z hz
  exact (hmax z hz).trans (by linarith only [hdiv])

/- Use C+1 as the scale for a modulus valid even when C vanishes.
All distances on the subtype are inherited from the physical ball. -/
private lemma equicontinuous_on_compact_set
    {K : Set E4} {C : ℝ}
    (h : ℕ → (↥K →ᵇ Quat))
    (hC : 0 ≤ C)
    (hlip : ∀ n, ∀ y z : ↥K, dist (h n y) (h n z) ≤ C * dist y z) :
    Equicontinuous (fun f : ↥(Set.range h) => (f.val : ↥K → Quat)) := by
  intro x
  apply Metric.equicontinuousAt_iff.mpr
  intro ε hε
  have hpos : 0 < C + 1 := by positivity
  refine ⟨ε / (C + 1), div_pos hε hpos, ?_⟩
  intro y hy f
  obtain ⟨n, hn⟩ := f.property
  rw [← hn]
  have hscale : dist y x * (C + 1) < ε :=
    (lt_div_iff₀ hpos).mp hy
  calc
    dist (h n x) (h n y) ≤ C * dist x y := hlip n x y
    _ ≤ (C + 1) * dist x y :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
    _ = dist y x * (C + 1) := by rw [dist_comm x y, mul_comm]
    _ < ε := hscale

private lemma compact_closure
    {K : Set E4} [CompactSpace ↥K] {C : ℝ}
    (h : ℕ → (↥K →ᵇ Quat))
    (hC : 0 ≤ C)
    (hb : ∀ n z, ‖h n z‖ ≤ C)
    (hlip : ∀ n, ∀ y z : ↥K, dist (h n y) (h n z) ≤ C * dist y z) :
    IsCompact (closure (Set.range h)) := by
  let S := Metric.closedBall (0 : Quat) C
  have hS : IsCompact S := isCompact_closedBall (0 : Quat) C
  have himage : ∀ (f : ↥K →ᵇ Quat) (z : ↥K), f ∈ Set.range h → f z ∈ S := by
    intro f z hf
    obtain ⟨n, rfl⟩ := hf
    apply Metric.mem_closedBall.mpr
    rw [dist_zero_right]
    exact hb n z
  have heq := equicontinuous_on_compact_set h hC hlip
  exact BoundedContinuousFunction.arzela_ascoli S hS (Set.range h) himage heq

/- Choose the indices in the space of functions first. It is essential
that evaluation at any z comes after the choice of t. -/
private lemma simultaneous_cauchy
    {K : Set E4} {C : ℝ}
    (hK : IsCompact K)
    (W : ℕ → E4 → Quat)
    (hc : ∀ n, ContinuousOn (W n) K)
    (hC : 0 ≤ C)
    (hb : ∀ n, ∀ z ∈ K, ‖W n z‖ ≤ C)
    (hlip : ∀ n, ∀ y ∈ K, ∀ z ∈ K,
      dist (W n y) (W n z) ≤ C * dist y z) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ z ∈ K, CauchySeq (fun n => W (t n) z) := by
  let _ : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  let c (n : ℕ) : C(↥K, Quat) :=
    ⟨fun z => W n z.val, continuousOn_iff_continuous_domRestrict.mp (hc n)⟩
  let h (n : ℕ) : ↥K →ᵇ Quat := BoundedContinuousFunction.mkOfCompact (c n)
  have heval (n : ℕ) (z : ↥K) : h n z = W n z.val := rfl
  have hbound (n : ℕ) (z : ↥K) : ‖h n z‖ ≤ C := by
    rw [heval]
    exact hb n z.val z.property
  have hcomparison (n : ℕ) (y z : ↥K) :
      dist (h n y) (h n z) ≤ C * dist y z := by
    rw [heval, heval]
    exact hlip n y.val y.property z.val z.property
  have hcomp := compact_closure h hC hbound hcomparison
  have hmem (n : ℕ) : h n ∈ closure (Set.range h) :=
    subset_closure ⟨n, rfl⟩
  obtain ⟨f, _, t, ht, hlim⟩ := hcomp.tendsto_subseq hmem
  have hu := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim
  refine ⟨t, ht, ?_⟩
  intro z hz
  exact (hu.tendsto_at (⟨z, hz⟩ : ↥K)).cauchySeq

/-- The local norm integral and four directional bounds give one
constant for the family and one subsequence on the entire closed ball. -/
theorem the_four_first_rows_bound_the_same_quaternion_subsequence_on_one_closed_ball :
  ∀ (x : E4) (r L A : ℝ),
    0 < r → 0 ≤ L → 0 ≤ A → 16 * r * L ≤ 1 →
    ∀ O : Set E4, IsOpen O →
    let K := Metric.closedBall x r
    K ⊆ O →
    ∀ W : ℕ → E4 → Quat,
    (∀ n, ContDiffOn ℝ 1 (W n) O) →
    (∀ n, (∫ z in K, ‖W n z‖) ≤ A) →
    (∀ n (i : Fin 4), ∀ z ∈ K,
      ‖fderiv ℝ (W n) z (EuclideanSpace.single i (1 : ℝ))‖ ≤ L * (1 + ‖W n z‖)) →
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ n, ∀ z ∈ K, ‖W n z‖ ≤ C ∧ ‖fderiv ℝ (W n) z‖ ≤ C) ∧
      (∀ n, ∀ y ∈ K, ∀ z ∈ K, dist (W n y) (W n z) ≤ C * dist y z) ∧
      ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ z ∈ K, CauchySeq (fun n => W (t n) z) := by
  intro x r L A hr hL hA hsmall O hO K hKO W hd hbudget hrows
  let H := 1 + 2 * A / (volume K).toReal
  let B := 4 * (L * (1 + H))
  let C := max H B
  have hvol : 0 < (volume K).toReal := ball_real_volume_pos (x := x) hr
  have hH : 0 ≤ H := by
    dsimp [H]
    positivity
  have hHC : H ≤ C := le_max_left _ _
  have hBC : B ≤ C := le_max_right _ _
  have hC := hH.trans hHC
  have hpeak : ∀ n, ∀ z ∈ K, ‖W n z‖ ≤ H := by
    intro n
    exact bound_from_local_budget (x := x) hr hL hsmall hO hKO
      (hd n) (hbudget n) (hrows n)
  have hb : ∀ n, ∀ z ∈ K, ‖W n z‖ ≤ C :=
    fun n z hz => (hpeak n z hz).trans hHC
  have hderiv : ∀ n, ∀ z ∈ K, ‖fderiv ℝ (W n) z‖ ≤ C := by
    intro n z hz
    have hdB : ‖fderiv ℝ (W n) z‖ ≤ B :=
      rows_at_point hL (hpeak n z hz) (fun i => hrows n i z hz)
    exact hdB.trans hBC
  have hlip : ∀ n, ∀ y ∈ K, ∀ z ∈ K,
      dist (W n y) (W n z) ≤ C * dist y z := by
    intro n
    exact closed_ball_variation (x := x) (r := r) hO hKO (hd n) (hderiv n)
  have hc : ∀ n, ContinuousOn (W n) K :=
    fun n => (hd n).continuousOn.mono hKO
  refine ⟨C, hC, fun n z hz => ⟨hb n z hz, hderiv n z hz⟩, hlip, ?_⟩
  exact simultaneous_cauchy (isCompact_closedBall x r) W hc hC hb hlip

private theorem checkedExpected :
  ∀ (x : E4) (r L A : ℝ),
    0 < r → 0 ≤ L → 0 ≤ A → 16 * r * L ≤ 1 →
    ∀ O : Set E4, IsOpen O →
    let K := Metric.closedBall x r
    K ⊆ O →
    ∀ W : ℕ → E4 → Quat,
    (∀ n, ContDiffOn ℝ 1 (W n) O) →
    (∀ n, (∫ z in K, ‖W n z‖) ≤ A) →
    (∀ n (i : Fin 4), ∀ z ∈ K,
      ‖fderiv ℝ (W n) z (EuclideanSpace.single i (1 : ℝ))‖ ≤ L * (1 + ‖W n z‖)) →
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ n, ∀ z ∈ K, ‖W n z‖ ≤ C ∧ ‖fderiv ℝ (W n) z‖ ≤ C) ∧
      (∀ n, ∀ y ∈ K, ∀ z ∈ K, dist (W n y) (W n z) ≤ C * dist y z) ∧
      ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ z ∈ K, CauchySeq (fun n => W (t n) z) := the_four_first_rows_bound_the_same_quaternion_subsequence_on_one_closed_ball

end KnotHolonomy.ProofExecution20261113.OriginalTheFourFirstRowsBoundTheSameQuaternionSubsequenceOnOneClosedBall
