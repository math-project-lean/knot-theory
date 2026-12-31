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
set_option maxHeartbeats 64000000
set_option maxRecDepth 26000

namespace KnotHolonomy.ProofExecution20261113.OriginalLocalUniformHolderBoundsAndActualUniformLimitsExtendOverEveryCompactPartOfAnOpenWindow

private theorem finite_half_cover
    {E : Type} [MetricSpace E]
    (K : Set E) (hK : IsCompact K)
    (r : K → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ s : Finset K, ∀ x ∈ K, ∃ i ∈ s, dist x i.val < r i / 2 := by
  let U : K → Set E := fun i => Metric.ball i.val (r i / 2)
  have hopen : ∀ i, IsOpen (U i) := by
    intro i
    exact Metric.isOpen_ball
  have hcover : K ⊆ ⋃ i, U i := by
    intro x hx
    let i : K := ⟨x, hx⟩
    have hpos : 0 < r i / 2 := half_pos (hr i)
    have hxU : x ∈ U i := Metric.mem_ball_self hpos
    exact Set.mem_iUnion.mpr ⟨i, hxU⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hopen hcover
  refine ⟨s, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs hx)
  obtain ⟨his, hxi⟩ := Set.mem_iUnion.mp hi
  exact ⟨i, his, Metric.mem_ball.mp hxi⟩

-- Starting with the pair (1,1) also covers an empty family of balls.
private theorem finite_common_scale_and_bound
    {I : Type} (r L : I → ℝ) (hr : ∀ i, 0 < r i)
    (s : Finset I) :
    ∃ b M : ℝ, 0 < b ∧ b ≤ 1 ∧ 0 < M ∧
      ∀ i ∈ s, b ≤ r i / 2 ∧ L i ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨1, 1, zero_lt_one, le_rfl, zero_lt_one, ?_⟩
      intro i hi
      exact (Finset.notMem_empty i hi).elim
  | @insert a t _ ih =>
      obtain ⟨b, M, hb, hb1, hM, hprev⟩ := ih
      have hnew : 0 < min b (r a / 2) :=
        lt_min hb (half_pos (hr a))
      have hsmall : min b (r a / 2) ≤ b := min_le_left _ _
      have hlarge : M ≤ max M (L a) := le_max_left _ _
      refine ⟨min b (r a / 2), max M (L a),
        hnew, hsmall.trans hb1, hM.trans_le hlarge, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with hia | hit
      · subst i
        exact ⟨min_le_right _ _, le_max_right _ _⟩
      · obtain ⟨hiR, hiL⟩ := hprev i hit
        exact ⟨hsmall.trans hiR, hiL.trans hlarge⟩

-- At distances at least b, the denominator b^p works for every q in (0,p].
private theorem distant_pair_estimate
    {F : Type} [NormedAddCommGroup F]
    {u v : F} {b M A p q d : ℝ}
    (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M)
    (hb : 0 < b) (hb1 : b ≤ 1) (hbd : b ≤ d)
    (hq : 0 < q) (hqp : q ≤ p)
    (hA : 0 < A) (hfar : 2 * M / b ^ p ≤ A) :
    ‖u - v‖ ≤ A * d ^ q := by
  have hpow : 0 < b ^ p := Real.rpow_pos_of_pos hb _
  have hscaled : 2 * M ≤ A * b ^ p :=
    (div_le_iff₀ hpow).mp hfar
  have hlow : b ^ p ≤ d ^ q := by
    calc
      b ^ p ≤ b ^ q :=
        Real.rpow_le_rpow_of_exponent_ge hb hb1 hqp
      _ ≤ d ^ q :=
        Real.rpow_le_rpow hb.le hbd hq.le
  calc
    ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le _ _
    _ ≤ M + M := add_le_add hu hv
    _ = 2 * M := (two_mul M).symm
    _ ≤ A * b ^ p := hscaled
    _ ≤ A * d ^ q := mul_le_mul_of_nonneg_left hlow hA.le

private theorem extend_one_function
    {E F : Type} [MetricSpace E] [NormedAddCommGroup F]
    (K : Set E) (r L : K → ℝ) (s : Finset K)
    (hcover : ∀ x ∈ K, ∃ i ∈ s, dist x i.val < r i / 2)
    (hr : ∀ i, 0 < r i)
    {b M A p q : ℝ}
    (hb : 0 < b) (hb1 : b ≤ 1)
    (hcommon : ∀ i ∈ s, b ≤ r i / 2 ∧ L i ≤ M)
    (hA : 0 < A) (hMA : M ≤ A) (hfar : 2 * M / b ^ p ≤ A)
    (hq : 0 < q) (hqp : q ≤ p)
    (f : E → F)
    (hf : ∀ i : K,
      (∀ x ∈ Metric.ball i.val (r i), ‖f x‖ ≤ L i) ∧
      ∀ x ∈ Metric.ball i.val (r i), ∀ y ∈ Metric.ball i.val (r i),
        ‖f x - f y‖ ≤ L i * dist x y ^ p) :
    (∀ x ∈ K, ‖f x‖ ≤ A) ∧
    ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ A * dist x y ^ q := by
  have hfull : ∀ (i : K) (x : E), dist x i.val < r i / 2 →
      x ∈ Metric.ball i.val (r i) := by
    intro i x hx
    exact Metric.mem_ball.mpr (hx.trans (half_lt_self (hr i)))
  have hvalue : ∀ x ∈ K, ‖f x‖ ≤ M := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := hcover x hx
    have hlocal := (hf i).1 x (hfull i x hxi)
    exact hlocal.trans (hcommon i hi).2
  constructor
  · intro x hx
    exact (hvalue x hx).trans hMA
  intro x hx y hy
  rcases lt_or_ge (dist x y) b with hnear | hdist
  · obtain ⟨i, hi, hxi⟩ := hcover x hx
    obtain ⟨hscale, hbound⟩ := hcommon i hi
    have hyx : dist y x < r i / 2 := by
      rw [dist_comm]
      exact hnear.trans_le hscale
    have hyi : y ∈ Metric.ball i.val (r i) := by
      apply Metric.mem_ball.mpr
      calc
        dist y i.val ≤ dist y x + dist x i.val :=
          dist_triangle _ _ _
        _ < r i / 2 + r i / 2 := add_lt_add hyx hxi
        _ = r i := add_halves _
    have hlocal := (hf i).2 x (hfull i x hxi) y hyi
    have hunit : dist x y ≤ 1 := hnear.le.trans hb1
    have hpower : dist x y ^ p ≤ dist x y ^ q :=
      Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hunit hq.le hqp
    calc
      ‖f x - f y‖ ≤ L i * dist x y ^ p := hlocal
      _ ≤ A * dist x y ^ p :=
        mul_le_mul_of_nonneg_right (hbound.trans hMA)
          (Real.rpow_nonneg dist_nonneg _)
      _ ≤ A * dist x y ^ q :=
        mul_le_mul_of_nonneg_left hpower hA.le
  · exact distant_pair_estimate (hvalue x hx) (hvalue y hy)
      hb hb1 hdist hq hqp hA hfar

private theorem uniform_limit_from_finite_cover
    {E F : Type} [MetricSpace E] [NormedAddCommGroup F]
    (K : Set E) (hK : IsCompact K)
    (w : ℕ → E → F) (z : E → F)
    (hloc : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧
      TendstoUniformlyOn w z atTop (Metric.ball x r)) :
    TendstoUniformlyOn w z atTop K := by
  have hex : ∀ i : K, ∃ r : ℝ, 0 < r ∧
      TendstoUniformlyOn w z atTop (Metric.ball i.val r) :=
    fun i => hloc i.val i.property
  let r : K → ℝ := fun i => Classical.choose (hex i)
  have hr : ∀ i, 0 < r i :=
    fun i => (Classical.choose_spec (hex i)).1
  have hconv : ∀ i : K,
      TendstoUniformlyOn w z atTop (Metric.ball i.val (r i)) :=
    fun i => (Classical.choose_spec (hex i)).2
  obtain ⟨s, hs⟩ := finite_half_cover K hK r hr
  intro u hu
  let P : K → ℕ → Prop := fun i n =>
    ∀ x ∈ Metric.ball i.val (r i), (z x, w n x) ∈ u
  have heach : ∀ i ∈ s, ∀ᶠ n in atTop, P i n := by
    intro i _
    exact hconv i u hu
  have hall : ∀ᶠ n in atTop, ∀ i ∈ s, P i n :=
    (Filter.eventually_all_finset s (p := P)).mpr heach
  apply hall.mono
  intro n hn x hx
  obtain ⟨i, hi, hxi⟩ := hs x hx
  have hxball : x ∈ Metric.ball i.val (r i) :=
    Metric.mem_ball.mpr (hxi.trans (half_lt_self (hr i)))
  exact hn i hi x hxball

theorem local_common_bounds_and_uniform_limits_pass_to_compact_sets_at_every_lower_positive_exponent :
  ∀ {E F : Type} [MetricSpace E] [NormedAddCommGroup F],
    ∀ (K : Set E), IsCompact K →
    ∀ (w : ℕ → E → F) (z : E → F),
    let good := fun (U : Set E) (p L : ℝ) (f : E → F) =>
      (∀ x ∈ U, ‖f x‖ ≤ L) ∧
      ∀ x ∈ U, ∀ y ∈ U, ‖f x - f y‖ ≤ L * dist x y ^ p
    (∀ p : ℝ, 0 < p →
      (∀ x ∈ K, ∃ r L : ℝ, 0 < r ∧ 0 < L ∧
        (∀ n, good (Metric.ball x r) p L (w n)) ∧ good (Metric.ball x r) p L z) →
      ∃ A : ℝ, 0 < A ∧ ∀ q : ℝ, 0 < q → q ≤ p →
        (∀ n, good K q A (w n)) ∧ good K q A z) ∧
    ((∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ TendstoUniformlyOn w z atTop (Metric.ball x r)) →
      TendstoUniformlyOn w z atTop K) := by
  intro E F instE instF K hK w z good
  constructor
  · intro p _ hloc
    have hex : ∀ i : K, ∃ r L : ℝ, 0 < r ∧ 0 < L ∧
        (∀ n, good (Metric.ball i.val r) p L (w n)) ∧
        good (Metric.ball i.val r) p L z :=
      fun i => hloc i.val i.property
    let r : K → ℝ := fun i => Classical.choose (hex i)
    have hexL : ∀ i : K, ∃ L : ℝ, 0 < r i ∧ 0 < L ∧
        (∀ n, good (Metric.ball i.val (r i)) p L (w n)) ∧
        good (Metric.ball i.val (r i)) p L z :=
      fun i => Classical.choose_spec (hex i)
    let L : K → ℝ := fun i => Classical.choose (hexL i)
    have hdata : ∀ i : K, 0 < r i ∧ 0 < L i ∧
        (∀ n, good (Metric.ball i.val (r i)) p (L i) (w n)) ∧
        good (Metric.ball i.val (r i)) p (L i) z :=
      fun i => Classical.choose_spec (hexL i)
    have hr : ∀ i, 0 < r i := fun i => (hdata i).1
    obtain ⟨s, hs⟩ := finite_half_cover K hK r hr
    obtain ⟨b, M, hb, hb1, hM, hcommon⟩ :=
      finite_common_scale_and_bound r L hr s
    let A := max M (2 * M / b ^ p)
    have hMA : M ≤ A := le_max_left _ _
    have hfar : 2 * M / b ^ p ≤ A := le_max_right _ _
    have hA : 0 < A := hM.trans_le hMA
    refine ⟨A, hA, ?_⟩
    intro q hq hqp
    have transfer : ∀ f : E → F,
        (∀ i : K, good (Metric.ball i.val (r i)) p (L i) f) →
        good K q A f := by
      intro f hf
      exact extend_one_function K r L s hs hr hb hb1 hcommon
        hA hMA hfar hq hqp f hf
    constructor
    · intro n
      apply transfer (w n)
      intro i
      exact (hdata i).2.2.1 n
    · apply transfer z
      intro i
      exact (hdata i).2.2.2
  · exact uniform_limit_from_finite_cover K hK w z

end KnotHolonomy.ProofExecution20261113.OriginalLocalUniformHolderBoundsAndActualUniformLimitsExtendOverEveryCompactPartOfAnOpenWindow
