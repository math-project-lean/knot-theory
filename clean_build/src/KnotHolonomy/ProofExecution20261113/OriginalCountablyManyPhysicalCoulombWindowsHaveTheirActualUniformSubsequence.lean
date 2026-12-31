import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapWindowsShareTheirActualSubsequence
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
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
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball V)
open OriginalCoulombOverlapHasItsActualRelativeGauge
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 15000000
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (μ)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
open scoped BoundedContinuousFunction
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence
open OriginalGoodBallCoulombHasItsSameHolderFields (WholeWeakRow)
open OriginalGoodBallCoulombHasItsSameHolderFields (SameHolderTransfer)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open scoped InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalCountablyManyPhysicalCoulombWindowsHaveTheirActualUniformSubsequence

universe u

/-- Intersect the scalar full-measure sets before evaluating at a common
subtype witness. This uses the restricted Lebesgue measure itself. -/
private theorem physical_reconstruction_ae
    {m : ℕ} (e : OrthonormalBasis (Fin m) ℝ V)
    {K : Set E4} (a : ℕ → Fin 4 → E4 → V)
    (w : ℕ → Fin m → Fin 4 → (↥K →ᵇ ℝ))
    (W : ℕ → Fin 4 → (↥K →ᵇ V))
    (hread : ∀ n c j, ∀ᵐ x ∂(volume : Measure E4).restrict K,
      ∀ hx : x ∈ K, w n c j ⟨x,hx⟩ = colorRead e c (a n j x))
    (hsum : ∀ n j x, W n j x = ∑ c : Fin m, w n c j x • e c) :
    ∀ n j, ∀ᵐ x ∂(volume : Measure E4).restrict K,
      ∀ hx : x ∈ K, W n j ⟨x,hx⟩ = a n j x := by
  intro n j
  have hall : ∀ᵐ x ∂(volume : Measure E4).restrict K,
      ∀ c : Fin m, ∀ hx : x ∈ K,
        w n c j ⟨x,hx⟩ = colorRead e c (a n j x) :=
    ae_all_iff.mpr fun c => hread n c j
  filter_upwards [hall] with x hx
  intro hK
  calc
    W n j ⟨x,hK⟩ = ∑ c : Fin m, w n c j ⟨x,hK⟩ • e c :=
      hsum n j ⟨x,hK⟩
    _ = ∑ c : Fin m, e.repr (a n j x) c • e c := by
      apply Finset.sum_congr rfl
      intro c _
      exact congrArg (fun z : ℝ => z • e c) (hx c hK)
    _ = a n j x := e.sum_repr _

/-- Use the same finite sum estimate for a value and for an increment.
The dimension factor is independent of the sequence index. -/
private theorem physical_bounds_of_scalar_bounds
    {m : ℕ} (e : OrthonormalBasis (Fin m) ℝ V)
    {K : Set E4} (H : ℝ)
    (w : ℕ → Fin m → Fin 4 → (↥K →ᵇ ℝ))
    (W : ℕ → Fin 4 → (↥K →ᵇ V))
    (hb : ∀ n c j (x : ↥K), ‖w n c j x‖ ≤ H)
    (hd : ∀ n c j (x y : ↥K),
      ‖w n c j x - w n c j y‖ ≤ H * dist x y ^ (1 / 3 : ℝ))
    (hsum : ∀ n j x, W n j x = ∑ c : Fin m, w n c j x • e c) :
    ∀ n j (x y : ↥K), ‖W n j x‖ ≤ (m : ℝ) * H ∧
      ‖W n j x - W n j y‖ ≤ ((m : ℝ) * H) * dist x y ^ (1 / 3 : ℝ) := by
  have hfinite (v : Fin m → ℝ) (B : ℝ) (hv : ∀ c, ‖v c‖ ≤ B) :
      ‖∑ c : Fin m, v c • e c‖ ≤ (m : ℝ) * B := by
    calc
      _ ≤ ∑ c : Fin m, ‖v c • e c‖ := norm_sum_le _ _
      _ ≤ ∑ _c : Fin m, B := by
        apply Finset.sum_le_sum
        intro c _
        rw [norm_smul, e.norm_eq_one, mul_one]
        exact hv c
      _ = (m : ℝ) * B := by simp
  intro n j x y
  constructor
  · rw [hsum n j x]
    exact hfinite (fun c => w n c j x) H (fun c => hb n c j x)
  · have hdiff : W n j x - W n j y =
        ∑ c : Fin m, (w n c j x - w n c j y) • e c := by
      rw [hsum n j x, hsum n j y, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro c _
      exact (sub_smul _ _ _).symm
    rw [hdiff, mul_assoc (m : ℝ) H]
    exact hfinite (fun c => w n c j x - w n c j y)
      (H * dist x y ^ (1 / 3 : ℝ)) (fun c => hd n c j x y)

/-- Compactness concerns the entire range, so that subsequent selections
can use an arbitrary increasing sequence already fixed elsewhere. -/
private theorem compact_physical_range
    {K : Set E4} (hK : IsCompact K)
    (f : ℕ → (↥K →ᵇ V)) (D : ℝ)
    (hb : ∀ n (x y : ↥K), ‖f n x‖ ≤ D ∧
      ‖f n x - f n y‖ ≤ D * dist x y ^ (1 / 3 : ℝ)) :
    IsCompact (closure (range f)) := by
  letI : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  let b : ℝ → ℝ := fun t => D * t ^ (1 / 3 : ℝ)
  have hcontinuous : Continuous b :=
    continuous_const.mul (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3))
  have hzero : b 0 = 0 := by
    dsimp [b]
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0), mul_zero]
  have hlim : Tendsto b (𝓝 0) (𝓝 0) := by
    have h := hcontinuous.tendsto 0
    rw [hzero] at h
    exact h
  have hequi : Equicontinuous ((↑) : range f → ↥K → V) := by
    apply Metric.equicontinuous_of_continuity_modulus b hlim
    rintro x y ⟨_, n, rfl⟩
    change dist (f n x) (f n y) ≤ b (dist x y)
    rw [dist_eq_norm]
    have hinc : ‖f n x - f n y‖ ≤ D * dist x y ^ (1 / 3 : ℝ) :=
      (hb n x y).2
    exact hinc
  have hball : ∀ (g : ↥K →ᵇ V) (x : ↥K), g ∈ range f →
      g x ∈ Metric.closedBall (0 : V) D := by
    rintro _ x ⟨n, rfl⟩
    have hvalue : ‖f n x‖ ≤ D := (hb n x x).1
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hvalue
  have hcompact : IsCompact (Metric.closedBall (0 : V) D) :=
    isCompact_closedBall _ _
  exact BoundedContinuousFunction.arzela_ascoli
    (Metric.closedBall (0 : V) D) hcompact
    (range f) hball hequi

/-- First form the product of compact sets over the four components.
The outer product runs over the given countable family of windows. -/
private theorem simultaneous_physical_selection
    {I : Type u} [Countable I] (K : I → Set E4)
    (W : ∀ i, ℕ → Fin 4 → (↥(K i) →ᵇ V))
    (hc : ∀ i j, IsCompact (closure (range (fun n => W i n j))))
    (s : ℕ → ℕ) :
    ∃ (r : ℕ → ℕ) (p : ∀ i, Fin 4 → (↥(K i) →ᵇ V)),
      StrictMono r ∧
      ∀ i j, Tendsto (fun n => W i (s (r n)) j) atTop (𝓝 (p i j)) := by
  let A : ∀ i, Fin 4 → Set (↥(K i) →ᵇ V) :=
    fun i j => closure (range (fun n => W i n j))
  let B : ∀ i, Set (Fin 4 → (↥(K i) →ᵇ V)) :=
    fun i => Set.pi univ (A i)
  have hB (i : I) : IsCompact (B i) :=
    isCompact_univ_pi (s := A i) (fun j => hc i j)
  have hprod : IsCompact (Set.pi univ B) :=
    isCompact_univ_pi (s := B) hB
  let F : ℕ → ∀ i, Fin 4 → (↥(K i) →ᵇ V) :=
    fun n i j => W i (s n) j
  have hmem (n : ℕ) : F n ∈ Set.pi univ B := by
    intro i _
    show F n i ∈ Set.pi univ (A i)
    intro j _
    have hentry : F n i j ∈ range (fun k => W i k j) := by
      refine ⟨s n, ?_⟩
      rfl
    exact subset_closure hentry
  have hsub : ∃ p ∈ Set.pi univ B, ∃ r : ℕ → ℕ,
      StrictMono r ∧ Tendsto (F ∘ r) atTop (𝓝 p) :=
    hprod.tendsto_subseq (x := F) hmem
  obtain ⟨p, _, r, hr, hp⟩ := hsub
  refine ⟨r, p, hr, ?_⟩
  intro i j
  have hi : Tendsto (fun n => F (r n) i) atTop (𝓝 (p i)) :=
    tendsto_pi_nhds.mp hp i
  have hij : Tendsto (fun n => F (r n) i j) atTop (𝓝 (p i j)) :=
    tendsto_pi_nhds.mp hi j
  exact hij

/-- Point evaluation is continuous for the uniform metric. Both closed
inequalities pass through it with exactly the original constant. -/
private theorem physical_limit_bounds
    {K : Set E4} (f : ℕ → (↥K →ᵇ V)) (p : ↥K →ᵇ V)
    (D : ℝ) (hf : Tendsto f atTop (𝓝 p))
    (hb : ∀ n (x y : ↥K), ‖f n x‖ ≤ D ∧
      ‖f n x - f n y‖ ≤ D * dist x y ^ (1 / 3 : ℝ)) :
    ∀ x y : ↥K, ‖p x‖ ≤ D ∧
      ‖p x - p y‖ ≤ D * dist x y ^ (1 / 3 : ℝ) := by
  have hev (z : ↥K) : Tendsto (fun n => f n z) atTop (𝓝 (p z)) :=
    ((BoundedContinuousFunction.lipschitz_eval_const z).continuous.tendsto p).comp hf
  intro x y
  have hnorm : Tendsto (fun n => ‖f n x‖) atTop (𝓝 ‖p x‖) :=
    (hev x).norm
  have hdiff : Tendsto (fun n => ‖f n x - f n y‖) atTop (𝓝 ‖p x - p y‖) :=
    ((hev x).sub (hev y)).norm
  constructor
  · have hle : ∀ᶠ n in atTop, ‖f n x‖ ≤ D := by
      apply Eventually.of_forall
      intro n
      exact (hb n x y).1
    exact le_of_tendsto hnorm hle
  · have hle : ∀ᶠ n in atTop,
        ‖f n x - f n y‖ ≤ D * dist x y ^ (1 / 3 : ℝ) := by
      apply Eventually.of_forall
      intro n
      exact (hb n x y).2
    exact le_of_tendsto hdiff hle

theorem the_actual_coloured_physical_windows_have_one_uniform_subsequence_after_any_increasing_selection :
  ∀ {I : Type u} [Countable I] {m : ℕ} (e : OrthonormalBasis (Fin m) ℝ V)
    (K : I → Set E4) (a : I → ℕ → Fin 4 → E4 → V),
    (∀ i, IsCompact (K i)) →
    (∀ i, ∃ H : ℝ, 0 ≤ H ∧
      ∃ (w : ℕ → Fin m → Fin 4 → (↥(K i) →ᵇ ℝ)) (s : ℕ → ℕ)
        (l : Fin m → Fin 4 → (↥(K i) →ᵇ ℝ)) (W : ℕ → Fin 4 → (↥(K i) →ᵇ V)),
        SameHolderTransfer H (fun n c j x => colorRead e c (a i n j x)) w s l ∧
        ∀ n j x, W n j x = ∑ c : Fin m, w n c j x • e c) →
    ∃ W : ∀ i, ℕ → Fin 4 → (↥(K i) →ᵇ V),
      (∀ i n j, ∀ᵐ x ∂(volume : Measure E4).restrict (K i),
        ∀ hx : x ∈ K i, W i n j ⟨x,hx⟩ = a i n j x) ∧
      ∀ s : ℕ → ℕ, StrictMono s →
        ∃ (r : ℕ → ℕ) (p : ∀ i, Fin 4 → (↥(K i) →ᵇ V)),
          StrictMono r ∧
          (∀ i j, Tendsto (fun n => W i (s (r n)) j) atTop (𝓝 (p i j))) ∧
          ∀ i, ∃ D : ℝ, 0 ≤ D ∧
            (∀ n j (x y : ↥(K i)), ‖W i n j x‖ ≤ D ∧
              ‖W i n j x - W i n j y‖ ≤ D * dist x y ^ (1 / 3 : ℝ)) ∧
            ∀ j (x y : ↥(K i)), ‖p i j x‖ ≤ D ∧
              ‖p i j x - p i j y‖ ≤ D * dist x y ^ (1 / 3 : ℝ) := by
  intro I _ m e K a hK hdata
  classical
  -- Select physical representatives once, before the incoming sequence.
  have local_data (i : I) :
      ∃ W : ℕ → Fin 4 → (↥(K i) →ᵇ V),
        (∀ n j, ∀ᵐ x ∂(volume : Measure E4).restrict (K i),
          ∀ hx : x ∈ K i, W n j ⟨x,hx⟩ = a i n j x) ∧
        ∃ D : ℝ, 0 ≤ D ∧ ∀ n j (x y : ↥(K i)),
          ‖W n j x‖ ≤ D ∧
          ‖W n j x - W n j y‖ ≤ D * dist x y ^ (1 / 3 : ℝ) := by
    obtain ⟨H, hH, w, t, l, W, hw, hW⟩ := hdata i
    have hread : ∀ n c j, ∀ᵐ x ∂(volume : Measure E4).restrict (K i),
        ∀ hx : x ∈ K i, w n c j ⟨x,hx⟩ = colorRead e c (a i n j x) :=
      hw.2.1
    have hae : ∀ n j, ∀ᵐ x ∂(volume : Measure E4).restrict (K i),
        ∀ hx : x ∈ K i, W n j ⟨x,hx⟩ = a i n j x :=
      physical_reconstruction_ae e (a i) w W hread hW
    have hval : ∀ n c j (x : ↥(K i)), ‖w n c j x‖ ≤ H :=
      hw.2.2.1
    have hmod : ∀ n c j (x y : ↥(K i)),
        ‖w n c j x - w n c j y‖ ≤ H * dist x y ^ (1 / 3 : ℝ) :=
      hw.2.2.2.1
    have hD : 0 ≤ (m : ℝ) * H :=
      mul_nonneg (Nat.cast_nonneg _) hH
    refine ⟨W, hae, (m : ℝ) * H, hD, ?_⟩
    exact physical_bounds_of_scalar_bounds e H w W hval hmod hW
  let W : ∀ i, ℕ → Fin 4 → (↥(K i) →ᵇ V) :=
    fun i => (local_data i).choose
  have hrep (i : I) : ∀ n j, ∀ᵐ x ∂(volume : Measure E4).restrict (K i),
      ∀ hx : x ∈ K i, W i n j ⟨x,hx⟩ = a i n j x :=
    (local_data i).choose_spec.1
  have hbounds (i : I) : ∃ D : ℝ, 0 ≤ D ∧
      ∀ n j (x y : ↥(K i)), ‖W i n j x‖ ≤ D ∧
        ‖W i n j x - W i n j y‖ ≤ D * dist x y ^ (1 / 3 : ℝ) :=
    (local_data i).choose_spec.2
  have hc (i : I) (j : Fin 4) :
      IsCompact (closure (range (fun n => W i n j))) := by
    obtain ⟨D, _, hb⟩ := hbounds i
    exact compact_physical_range (hK i) (fun n => W i n j) D
      (fun n => hb n j)
  refine ⟨W, hrep, ?_⟩
  intro s _hs
  obtain ⟨r, p, hr, hp⟩ := simultaneous_physical_selection K W hc s
  refine ⟨r, p, hr, hp, ?_⟩
  intro i
  obtain ⟨D, hD, hb⟩ := hbounds i
  refine ⟨D, hD, hb, ?_⟩
  intro j
  have hsample : ∀ n (x y : ↥(K i)),
      ‖W i (s (r n)) j x‖ ≤ D ∧
      ‖W i (s (r n)) j x - W i (s (r n)) j y‖ ≤
        D * dist x y ^ (1 / 3 : ℝ) := by
    intro n x y
    exact hb (s (r n)) j x y
  exact physical_limit_bounds (fun n => W i (s (r n)) j) (p i j) D
    (hp i j) hsample

end KnotHolonomy.ProofExecution20261113.OriginalCountablyManyPhysicalCoulombWindowsHaveTheirActualUniformSubsequence
