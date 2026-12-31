import KnotHolonomy.ProofExecution20261113.OriginalGaugeCarriesItsActualSelfDualForcing
import Mathlib.Analysis.LocallyConvex.Separation

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalFilledForcingHasItsActualBoundedWeakLimit

universe u

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball μ)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues)
open OriginalGaugeCarriesItsActualSelfDualForcing (conjugateForcing)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

abbrev UnitL2 (W : Type u) [NormedAddCommGroup W] := Lp W 2 μ

abbrev SameForcing (W : Type u) [NormedAddCommGroup W] := Fin 6 → UnitL2 W

def EssentialBound {W : Type u} [Norm W] (ν : Measure E4) (M : ℝ) (f : E4 → W) : Prop :=
  ∀ᵐ x ∂ν, ‖f x‖ ≤ M

def truncateTest (ψ : E4 → ℝ) (k : ℕ) : E4 → ℝ :=
  {x | ‖ψ x‖ ≤ (k : ℝ)}.indicator ψ

def ExpectedActualEssentialBallIsStronglyClosed : Prop :=
  ∀ (W : Type u) [NormedAddCommGroup W] (M : ℝ),
    IsClosed {a : UnitL2 W | EssentialBound μ M a}

def ExpectedActualEssentialBallIsConvex : Prop :=
  ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] (M : ℝ),
    Convex ℝ {a : UnitL2 W | EssentialBound μ M a}

def ExpectedActualUniformEssentialBoundSurvivesAllWeakTests : Prop :=
  ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] (M : ℝ)
    (l : Filter ℕ) (a : ℕ → UnitL2 W) (A : UnitL2 W),
    l.NeBot → (∀ᶠ n in l, EssentialBound μ M (a n)) →
    (∀ f : UnitL2 W →L[ℝ] ℝ, Tendsto (fun n => f (a n)) l (nhds (f A))) →
    EssentialBound μ M A

def ExpectedActualEssentialBoundReturnsItsLinftyRead : Prop :=
  ∀ (W : Type u) [NormedAddCommGroup W] (M : ℝ) (a : UnitL2 W),
    EssentialBound μ M a → MemLp a ⊤ μ ∧ eLpNorm a ⊤ μ ≤ ENNReal.ofReal M

def ExpectedActualL1TestsHaveTheirBoundedL2Truncations : Prop :=
  ∀ ψ : E4 → ℝ, Integrable ψ μ →
    (∀ k, MemLp (truncateTest ψ k) 2 μ) ∧
    Tendsto (fun k : ℕ => ∫ x, ‖ψ x - truncateTest ψ k x‖ ∂μ) atTop (nhds 0)

def ExpectedActualL2TestIsItsExactContinuousLinearFunctional : Prop :=
  ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ψ : E4 → ℝ) (L : W →L[ℝ] ℝ),
    MemLp ψ 2 μ →
      ∃ f : UnitL2 W →L[ℝ] ℝ, ∀ a, f a = ∫ x, ψ x * L (a x) ∂μ

def ExpectedActualWeakLimitKeepsAllL1Tests : Prop :=
  ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] (M : ℝ)
    (l : Filter ℕ) (a : ℕ → UnitL2 W) (A : UnitL2 W),
    0 ≤ M → l.NeBot → (∀ n, EssentialBound μ M (a n)) →
    (∀ f : UnitL2 W →L[ℝ] ℝ, Tendsto (fun n => f (a n)) l (nhds (f A))) →
    ∀ (ψ : E4 → ℝ) (L : W →L[ℝ] ℝ), Integrable ψ μ →
      Tendsto (fun n => ∫ x, ψ x * L (a n x) ∂μ) l (nhds (∫ x, ψ x * L (A x) ∂μ))

def ExpectedActualPositiveDensityKeepsTheSameEssentialBound : Prop :=
  ∀ (W : Type u) [NormedAddCommGroup W] (ρ : E4 → ℝ) (M : ℝ) (a : UnitL2 W),
    Measurable ρ → (∀ x ∈ Ball, 0 < ρ x) →
    (EssentialBound μ M a ↔ EssentialBound (physicalVolume Ball ρ) M a) ∧
      (EssentialBound μ M a →
        MemLp a ⊤ (physicalVolume Ball ρ) ∧
         eLpNorm a ⊤ (physicalVolume Ball ρ) ≤ ENNReal.ofReal M)

def ExpectedActualPhysicalDensityInsertsItselfInTheSameTests : Prop :=
  ∀ (ρ ψ : E4 → ℝ), Measurable ρ → (∀ x ∈ Ball, 0 < ρ x) →
    (Integrable ψ (physicalVolume Ball ρ) ↔ Integrable (fun x => ρ x * ψ x) μ) ∧
    (∫ x, ψ x ∂physicalVolume Ball ρ) = ∫ x, ρ x * ψ x ∂μ

def ExpectedActualExteriorGaugeHasTheSameBoundedRows : Prop :=
  ∀ (ρ : E4 → ℝ) (U : E4 → SU2) (ξ : E4 → PairValues)
    (a : SameForcing V) (M : ℝ), Measurable ρ → (∀ x ∈ Ball, 0 < ρ x) →
    Measurable U → 0 ≤ M →
    (∀ p, MemLp (fun x => ξ x p) ⊤ (physicalVolume Ball ρ) ∧
      eLpNorm (fun x => ξ x p) ⊤ (physicalVolume Ball ρ) ≤ ENNReal.ofReal M) →
    (∀ p, (fun x => a p x) =ᵐ[μ] fun x => conjugateForcing (U x) (ξ x) p) →
    ∀ p, EssentialBound μ M (a p)

def ExpectedActualSeamErrorIsZeroAgainstTheSamePhysicalL2Tests : Prop :=
  ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ ψ : E4 → ℝ) (L : W →L[ℝ] ℝ) (e : ℕ → UnitL2 W) (l : Filter ℕ),
    Measurable ρ → (∀ x ∈ Ball, 0 < ρ x) →
    MemLp (fun x => ρ x * ψ x) 2 μ → Tendsto e l (nhds 0) →
    Tendsto (fun n => ∫ x, ψ x * L (e n x) ∂physicalVolume Ball ρ) l (nhds 0)

def ExpectedActualFilledGaugeForcingHasOnePhysicalBoundedWeakLimit : Prop :=
  ∀ (ρ : E4 → ℝ) (U : ℕ → E4 → SU2) (ξ : ℕ → E4 → PairValues)
    (a e : ℕ → SameForcing V) (A : SameForcing V) (s : ℕ → ℕ) (M : ℝ),
    Measurable ρ → (∀ x ∈ Ball, 0 < ρ x) → (∀ x ∈ Ball, ρ x ≤ 2) →
    (∀ n, Measurable (U n)) → 0 ≤ M → StrictMono s →
    (∀ n p, MemLp (fun x => ξ n x p) ⊤ (physicalVolume Ball ρ) ∧
      eLpNorm (fun x => ξ n x p) ⊤ (physicalVolume Ball ρ) ≤ ENNReal.ofReal M) →
    (∀ n p, (fun x => a n p x) =ᵐ[μ] fun x => conjugateForcing (U n x) (ξ n x) p) →
    (∀ f : SameForcing V →L[ℝ] ℝ, Tendsto (fun k => f (a (s k))) atTop (nhds (f A))) →
    Tendsto (e ∘ s) atTop (nhds 0) →
    (∀ p, MemLp (A p) ⊤ (physicalVolume Ball ρ) ∧
      eLpNorm (A p) ⊤ (physicalVolume Ball ρ) ≤ ENNReal.ofReal M) ∧
    (∀ (p : Fin 6) (ψ : E4 → ℝ) (L : V →L[ℝ] ℝ), Integrable ψ (physicalVolume Ball ρ) →
      Tendsto (fun k => ∫ x, ψ x * L (a (s k) p x) ∂physicalVolume Ball ρ) atTop
        (nhds (∫ x, ψ x * L (A p x) ∂physicalVolume Ball ρ))) ∧
    ∀ (p : Fin 6) (ψ : E4 → ℝ) (L : V →L[ℝ] ℝ),
      Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun k => ∫ x, ψ x * L ((a (s k) p + e (s k) p) x) ∂physicalVolume Ball ρ) atTop
        (nhds (∫ x, ψ x * L (A p x) ∂physicalVolume Ball ρ))

open OriginalGaugeCarriesItsActualSelfDualForcing
  (the_same_actual_conjugated_forcing_preserves_its_essential_bounds)

local instance : IsFiniteMeasure μ where
  measure_univ_lt_top := by
    rw [μ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact measure_ball_lt_top

theorem the_actual_essential_ball_is_strongly_closed :
    ExpectedActualEssentialBallIsStronglyClosed.{u} := by
  intro W _ M
  apply isSeqClosed_iff_isClosed.mp
  intro a A ha hA
  obtain ⟨s, _, hs⟩ := (tendstoInMeasure_of_tendsto_Lp hA).exists_seq_tendsto_ae
  have hBound : ∀ᵐ x ∂μ, ∀ n, ‖a (s n) x‖ ≤ M :=
    ae_all_iff.2 fun n => ha (s n)
  filter_upwards [hs, hBound] with x hx hax
  exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hx) (Eventually.of_forall hax)

theorem the_actual_essential_ball_is_convex :
    ExpectedActualEssentialBallIsConvex.{u} := by
  intro W _ _ M x hx y hy α β hα hβ hab
  filter_upwards [hx, hy, Lp.coeFn_add (α • x) (β • y),
    Lp.coeFn_smul α x, Lp.coeFn_smul β y] with q hqx hqy hadd hf hg
  change ‖(α • x + β • y : UnitL2 W) q‖ ≤ M
  rw [hadd, Pi.add_apply, hf, hg, Pi.smul_apply, Pi.smul_apply]
  calc
    ‖α • x q + β • y q‖ ≤ ‖α • x q‖ + ‖β • y q‖ := norm_add_le _ _
    _ = α * ‖x q‖ + β * ‖y q‖ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
    _ ≤ α * M + β * M := add_le_add (mul_le_mul_of_nonneg_left hqx hα)
      (mul_le_mul_of_nonneg_left hqy hβ)
    _ = M := by rw [← add_mul, hab, one_mul]

theorem the_uniform_essential_bound_survives_all_original_weak_tests :
    ExpectedActualUniformEssentialBoundSurvivesAllWeakTests.{u} := by
  intro W _ _ M l a A hl ha hWeak
  let _ : l.NeBot := hl
  let B : Set (UnitL2 W) := {x | EssentialBound μ M x}
  change A ∈ B
  by_contra hA
  obtain ⟨f, r, hf, hr⟩ := geometric_hahn_banach_closed_point
    (the_actual_essential_ball_is_convex W M) (the_actual_essential_ball_is_strongly_closed W M) hA
  have hLower : ∀ᶠ n in l, f (a n) ≤ r :=
    ha.mono fun n hn => (hf (a n) hn).le
  exact (not_lt_of_ge (le_of_tendsto (hWeak f) hLower)) hr

private theorem linfty_of_bound {W : Type u} [NormedAddCommGroup W] {ν : Measure E4}
    {f : E4 → W} {M : ℝ} (hf : AEStronglyMeasurable f ν) (hb : EssentialBound ν M f) :
    MemLp f ⊤ ν ∧ eLpNorm f ⊤ ν ≤ ENNReal.ofReal M := by
  refine ⟨memLp_top_of_bound hf M hb, ?_⟩
  rw [eLpNorm_exponent_top hf]
  exact eLpNormEssSup_le_of_ae_bound hb

theorem the_actual_essential_bound_returns_its_linfty_read :
    ExpectedActualEssentialBoundReturnsItsLinftyRead.{u} := by
  intro W _ M a ha
  exact linfty_of_bound (Lp.aestronglyMeasurable a) ha

/-! A bounded scalar truncation supplies L² tests on the original finite measure. -/

private theorem truncate_aestronglyMeasurable {ψ : E4 → ℝ} (hψ : Integrable ψ μ) (k : ℕ) :
    AEStronglyMeasurable (truncateTest ψ k) μ := by
  classical
  let f := hψ.aestronglyMeasurable.mk ψ
  have hf : Measurable f := hψ.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have ht : Measurable (truncateTest f k) :=
    hf.indicator (measurableSet_le hf.norm measurable_const)
  refine ht.aestronglyMeasurable.congr ?_
  filter_upwards [hψ.aestronglyMeasurable.ae_eq_mk] with x hx
  change ψ x = f x at hx
  simp [truncateTest, Set.indicator_apply, ← hx]

private theorem norm_truncate_le (ψ : E4 → ℝ) (k : ℕ) (x : E4) :
    ‖truncateTest ψ k x‖ ≤ (k : ℝ) := by
  classical
  by_cases hx : |ψ x| ≤ (k : ℝ) <;> simp [truncateTest, hx]

private theorem norm_sub_truncate_le (ψ : E4 → ℝ) (k : ℕ) (x : E4) :
    ‖ψ x - truncateTest ψ k x‖ ≤ ‖ψ x‖ := by
  classical
  by_cases hx : |ψ x| ≤ (k : ℝ) <;> simp [truncateTest, hx]

theorem the_actual_l1_tests_have_their_bounded_l2_truncations :
    ExpectedActualL1TestsHaveTheirBoundedL2Truncations := by
  intro ψ hψ
  have hm (k : ℕ) := truncate_aestronglyMeasurable hψ k
  refine ⟨fun k => MemLp.of_bound (hm k) (k : ℝ) (Eventually.of_forall (norm_truncate_le ψ k)), ?_⟩
  have hlim (x : E4) : Tendsto (fun k => ‖ψ x - truncateTest ψ k x‖) atTop (𝓝 (0 : ℝ)) := by
    apply tendsto_const_nhds.congr'
    obtain ⟨N, hN⟩ := exists_nat_ge ‖ψ x‖
    refine eventually_atTop.2 ⟨N, fun k hk => ?_⟩
    have h : |ψ x| ≤ (k : ℝ) := hN.trans (Nat.cast_le.mpr hk)
    simp [truncateTest, h]
  simpa only [integral_zero] using
    (tendsto_integral_filter_of_dominated_convergence
      (F := fun k x => ‖ψ x - truncateTest ψ k x‖) (f := fun _ => (0 : ℝ))
      (fun x => ‖ψ x‖)
      (Eventually.of_forall fun k => (hψ.aestronglyMeasurable.sub (hm k)).norm)
      (Eventually.of_forall fun k => Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact norm_sub_truncate_le ψ k x)
      hψ.norm (Eventually.of_forall hlim))

theorem the_actual_l2_test_is_its_exact_continuous_linear_functional :
    ExpectedActualL2TestIsItsExactContinuousLinearFunctional.{u} := by
  intro W _ _ ψ L hψ
  refine ⟨(innerSL ℝ (hψ.toLp ψ)).comp (L.compLpL 2 μ), fun a => ?_⟩
  change inner ℝ (hψ.toLp ψ) (L.compLpL 2 μ a) = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hψ.coeFn_toLp, L.coeFn_compLpL (p := 2) (μ := μ) a] with x hx hy
  simp only [hx, hy, Real.inner_apply]


private theorem l2_scalar_read {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : W →L[ℝ] ℝ) (a : UnitL2 W) : MemLp (fun x => L (a x)) 2 μ :=
  (Lp.memLp (L.compLp a)).ae_eq (L.coeFn_compLp a)

private theorem test_mul_bound {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : W →L[ℝ] ℝ) (a : UnitL2 W) (ψ : E4 → ℝ) {M : ℝ} (h : EssentialBound μ M a) :
    ∀ᵐ x ∂μ, ‖ψ x * L (a x)‖ ≤ (‖L‖ * M) * ‖ψ x‖ := by
  filter_upwards [h] with x hx
  rw [norm_mul]
  have hL : ‖L (a x)‖ ≤ ‖L‖ * M :=
    (L.le_opNorm (a x)).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg L))
  exact (mul_le_mul_of_nonneg_left hL (norm_nonneg _)).trans_eq (mul_comm _ _)

private theorem test_integrable_of_bound {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : W →L[ℝ] ℝ) (a : UnitL2 W) {ψ : E4 → ℝ} {M : ℝ}
    (hψ : Integrable ψ μ) (ha : EssentialBound μ M a) :
    Integrable (fun x => ψ x * L (a x)) μ :=
  (hψ.norm.const_mul (‖L‖ * M)).mono'
    (hψ.aestronglyMeasurable.mul (l2_scalar_read L a).aestronglyMeasurable)
    (test_mul_bound L a ψ ha)

private theorem dist_tests_le {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : W →L[ℝ] ℝ) (a : UnitL2 W) {ψ φ : E4 → ℝ} {M : ℝ}
    (hψ : Integrable ψ μ) (hφ : Integrable φ μ) (ha : EssentialBound μ M a) :
    dist (∫ x, ψ x * L (a x) ∂μ) (∫ x, φ x * L (a x) ∂μ) ≤
      (‖L‖ * M) * ∫ x, ‖ψ x - φ x‖ ∂μ := by
  calc
    _ = ‖∫ x, (ψ x - φ x) * L (a x) ∂μ‖ := by
      rw [dist_eq_norm, ← integral_sub (test_integrable_of_bound L a hψ ha)
        (test_integrable_of_bound L a hφ ha)]
      simp only [sub_mul]
    _ ≤ ∫ x, (‖L‖ * M) * ‖ψ x - φ x‖ ∂μ :=
      norm_integral_le_of_norm_le ((hψ.sub hφ).norm.const_mul (‖L‖ * M))
        (test_mul_bound L a (fun x => ψ x - φ x) ha)
    _ = _ := integral_const_mul _ _

theorem the_actual_weak_limit_keeps_all_original_l1_tests :
    ExpectedActualWeakLimitKeepsAllL1Tests.{u} := by
  intro W _ _ M l a A _hM hl ha hWeak ψ L hψ
  let _ : l.NeBot := hl
  have hA := the_uniform_essential_bound_survives_all_original_weak_tests W M l a A
    hl (Eventually.of_forall ha) hWeak
  obtain ⟨hTrunc, hErr⟩ := the_actual_l1_tests_have_their_bounded_l2_truncations ψ hψ
  let I (φ : E4 → ℝ) (b : UnitL2 W) : ℝ := ∫ x, φ x * L (b x) ∂μ
  let E (k : ℕ) : ℝ := ∫ x, ‖ψ x - truncateTest ψ k x‖ ∂μ
  let C := ‖L‖ * M
  have hE : Tendsto (fun k => C * E k) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hErr
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hthird : 0 < ε / 3 := by positivity
  obtain ⟨k, hsmall⟩ := ((Metric.tendsto_nhds.mp hE) (ε / 3) hthird).exists
  have hsmall' : C * E k < ε / 3 := by
    exact (le_abs_self (C * E k)).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hsmall)
  let φ := truncateTest ψ k
  have hφ : Integrable φ μ := (hTrunc k).integrable (by norm_num)
  obtain ⟨f, hf⟩ := the_actual_l2_test_is_its_exact_continuous_linear_functional W φ L (hTrunc k)
  have hφLim : Tendsto (fun n => I φ (a n)) l (𝓝 (I φ A)) := by
    simpa only [hf, I] using hWeak f
  filter_upwards [(Metric.tendsto_nhds.mp hφLim) (ε / 3) hthird] with n hn
  change dist (I ψ (a n)) (I ψ A) < ε
  have h1 : dist (I ψ (a n)) (I φ (a n)) ≤ C * E k := dist_tests_le L (a n) hψ hφ (ha n)
  have h3 : dist (I φ A) (I ψ A) ≤ C * E k := by
    rw [dist_comm]
    exact dist_tests_le L A hψ hφ hA
  linarith only [dist_triangle (I ψ (a n)) (I φ (a n)) (I ψ A),
    dist_triangle (I φ (a n)) (I φ A) (I ψ A), h1, hn, h3, hsmall']

/-! Positive physical densities preserve the same almost-everywhere statements. -/

private theorem ae_mem_ball : ∀ᵐ x ∂μ, x ∈ Ball :=
  ae_restrict_mem Metric.isOpen_ball.measurableSet

private theorem physical_ae_iff {ρ : E4 → ℝ} (hρ : Measurable ρ)
    (hpos : ∀ x ∈ Ball, 0 < ρ x) {p : E4 → Prop} :
    (∀ᵐ x ∂physicalVolume Ball ρ, p x) ↔ ∀ᵐ x ∂μ, p x := by
  change (∀ᵐ x ∂μ.withDensity (fun x => ENNReal.ofReal (ρ x)), p x) ↔ _
  rw [ae_withDensity_iff (p := p) hρ.ennreal_ofReal]
  refine ⟨fun h => ?_, fun h => h.mono fun _ hx _ => hx⟩
  filter_upwards [h, ae_mem_ball] with x hx hm
  exact hx (ENNReal.ofReal_pos.2 (hpos x hm)).ne'

theorem the_actual_positive_density_keeps_the_same_essential_bound :
    ExpectedActualPositiveDensityKeepsTheSameEssentialBound.{u} := by
  intro W _ ρ M a hρ hpos
  have he : EssentialBound μ M a ↔ EssentialBound (physicalVolume Ball ρ) M a :=
    (physical_ae_iff hρ hpos (p := fun x => ‖a x‖ ≤ M)).symm
  refine ⟨he, fun h => ?_⟩
  have hac : physicalVolume Ball ρ ≪ μ := withDensity_absolutelyContinuous μ _
  exact linfty_of_bound ((Lp.aestronglyMeasurable a).mono_ac hac) (he.mp h)

theorem the_actual_physical_density_is_inserted_in_the_same_tests :
    ExpectedActualPhysicalDensityInsertsItselfInTheSameTests := by
  intro ρ ψ hρ hpos
  let d (x : E4) := ENNReal.ofReal (ρ x)
  have hd : Measurable d := hρ.ennreal_ofReal
  have hdFinite : ∀ᵐ x ∂μ, d x < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hRead : (fun x => (d x).toReal • ψ x) =ᵐ[μ] fun x => ρ x * ψ x := by
    filter_upwards [ae_mem_ball] with x hx
    change (ENNReal.ofReal (ρ x)).toReal * ψ x = ρ x * ψ x
    rw [ENNReal.toReal_ofReal (hpos x hx).le]
  change (Integrable ψ (μ.withDensity d) ↔ _) ∧ (∫ x, ψ x ∂μ.withDensity d) = _
  exact ⟨(integrable_withDensity_iff_integrable_smul' hd hdFinite).trans (integrable_congr hRead),
    (integral_withDensity_eq_integral_toReal_smul hd hdFinite ψ).trans (integral_congr_ae hRead)⟩

private theorem bound_of_linfty {W : Type u} [NormedAddCommGroup W] {ν : Measure E4}
    {M : ℝ} {f : E4 → W} (hM : 0 ≤ M) (hf : MemLp f ⊤ ν)
    (hbound : eLpNorm f ⊤ ν ≤ ENNReal.ofReal M) : EssentialBound ν M f := by
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable] at hbound
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := ν)] with x hx
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hx.trans hbound)
  simpa only [toReal_enorm, ENNReal.toReal_ofReal hM] using h

theorem the_actual_exterior_gauge_has_the_same_bounded_rows :
    ExpectedActualExteriorGaugeHasTheSameBoundedRows := by
  intro ρ U ξ a M hρ hpos hU hM hξ ha p
  have hb := (the_same_actual_conjugated_forcing_preserves_its_essential_bounds
    (physicalVolume Ball ρ) U ξ M hU hM hξ).1 p
  have hq : EssentialBound (physicalVolume Ball ρ) M (fun x => conjugateForcing (U x) (ξ x) p) :=
    bound_of_linfty hM hb.1 (hb.2.le.trans (hξ p).2)
  have hq' := (physical_ae_iff hρ hpos).mp hq
  filter_upwards [ha p, hq'] with x hx hn
  rw [hx]
  exact hn


private theorem physical_test_value {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ρ : E4 → ℝ} (hρ : Measurable ρ) (hpos : ∀ x ∈ Ball, 0 < ρ x)
    (ψ : E4 → ℝ) (L : W →L[ℝ] ℝ) (a : UnitL2 W) :
    (∫ x, ψ x * L (a x) ∂physicalVolume Ball ρ) = ∫ x, (ρ x * ψ x) * L (a x) ∂μ := by
  rw [(the_actual_physical_density_is_inserted_in_the_same_tests ρ
    (fun x => ψ x * L (a x)) hρ hpos).2]
  simp only [mul_assoc]

theorem the_actual_seam_error_vanishes_against_the_same_physical_l2_tests :
    ExpectedActualSeamErrorIsZeroAgainstTheSamePhysicalL2Tests.{u} := by
  intro W _ _ ρ ψ L e l hρ hpos hψ he
  obtain ⟨f, hRead⟩ := the_actual_l2_test_is_its_exact_continuous_linear_functional
    W (fun x => ρ x * ψ x) L hψ
  have hlim : Tendsto (fun n => f (e n)) l (𝓝 (0 : ℝ)) := by
    change Tendsto ((f : UnitL2 W → ℝ) ∘ e) l (𝓝 (0 : ℝ))
    simpa only [map_zero] using f.continuous.continuousAt.tendsto.comp he
  have htest (n : ℕ) : f (e n) = ∫ x, ψ x * L (e n x) ∂physicalVolume Ball ρ :=
    (hRead (e n)).trans (physical_test_value hρ hpos ψ L (e n)).symm
  simpa only [htest] using hlim

private theorem weighted_compact_test_memLp {ρ ψ : E4 → ℝ}
    (hρ : Measurable ρ) (hpos : ∀ x ∈ Ball, 0 < ρ x) (hupper : ∀ x ∈ Ball, ρ x ≤ 2)
    (hψ : Continuous ψ) (hcs : HasCompactSupport ψ) :
    MemLp (fun x => ρ x * ψ x) 2 μ := by
  have hψVol : MemLp ψ 2 (volume : Measure E4) := hψ.memLp_of_hasCompactSupport hcs
  have hψLp : MemLp ψ 2 μ := hψVol.mono_measure Measure.restrict_le_self
  have hmul : ∀ᵐ x ∂μ, ‖ρ x * ψ x‖ ≤ 2 * ‖ψ x‖ := by
    filter_upwards [ae_mem_ball] with x hx
    rw [norm_mul, Real.norm_of_nonneg (hpos x hx).le]
    exact mul_le_mul_of_nonneg_right (hupper x hx) (norm_nonneg _)
  exact hψLp.of_le_mul (hρ.aestronglyMeasurable.mul hψLp.aestronglyMeasurable) hmul

private theorem physical_test_add {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ρ ψ : E4 → ℝ} (hρ : Measurable ρ) (hpos : ∀ x ∈ Ball, 0 < ρ x)
    (hψ : MemLp (fun x => ρ x * ψ x) 2 μ) (L : W →L[ℝ] ℝ) (a e : UnitL2 W) :
    (∫ x, ψ x * L ((a + e) x) ∂physicalVolume Ball ρ) =
      (∫ x, ψ x * L (a x) ∂physicalVolume Ball ρ) +
        ∫ x, ψ x * L (e x) ∂physicalVolume Ball ρ := by
  have hI (b : UnitL2 W) : Integrable (fun x => (ρ x * ψ x) * L (b x)) μ := by
    refine (L2.integrable_inner (𝕜 := ℝ) (hψ.toLp _) (L.compLp b)).congr ?_
    filter_upwards [hψ.coeFn_toLp, L.coeFn_compLp b] with x hx hy
    rw [Real.inner_apply, hx, hy]
  rw [physical_test_value hρ hpos ψ L (a + e), physical_test_value hρ hpos ψ L a,
    physical_test_value hρ hpos ψ L e, ← integral_add (hI a) (hI e)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add a e] with x hx
  simp only [hx, Pi.add_apply, map_add, mul_add]

theorem the_same_filled_gauge_forcing_has_its_physical_bounded_weak_limit :
    ExpectedActualFilledGaugeForcingHasOnePhysicalBoundedWeakLimit := by
  intro ρ U ξ a e A s M hρ hpos hupper hU hM _hs hξ ha hWeak he
  let π (p : Fin 6) : SameForcing V →L[ℝ] UnitL2 V := ContinuousLinearMap.proj p
  have hBound (n : ℕ) (p : Fin 6) : EssentialBound μ M (a n p) :=
    the_actual_exterior_gauge_has_the_same_bounded_rows ρ (U n) (ξ n) (a n) M
      hρ hpos (hU n) hM (hξ n) (ha n) p
  have hRowWeak (p : Fin 6) (f : UnitL2 V →L[ℝ] ℝ) :
      Tendsto (fun k => f (a (s k) p)) atTop (𝓝 (f (A p))) :=
    hWeak (f.comp (π p))
  have hEnd (p : Fin 6) : EssentialBound μ M (A p) :=
    the_uniform_essential_bound_survives_all_original_weak_tests V M atTop
      (fun k => a (s k) p) (A p) inferInstance
      (Eventually.of_forall fun k => hBound (s k) p) (hRowWeak p)
  have hPhys (p : Fin 6) (ψ : E4 → ℝ) (L : V →L[ℝ] ℝ)
      (hψ : Integrable ψ (physicalVolume Ball ρ)) :
      Tendsto (fun k => ∫ x, ψ x * L (a (s k) p x) ∂physicalVolume Ball ρ) atTop
        (𝓝 (∫ x, ψ x * L (A p x) ∂physicalVolume Ball ρ)) := by
    have hWeighted := (the_actual_physical_density_is_inserted_in_the_same_tests ρ ψ hρ hpos).1.mp hψ
    have hLim := the_actual_weak_limit_keeps_all_original_l1_tests V M atTop
      (fun k => a (s k) p) (A p) hM inferInstance (fun k => hBound (s k) p)
      (hRowWeak p) (fun x => ρ x * ψ x) L hWeighted
    have hEq : (fun k => ∫ x, ψ x * L (a (s k) p x) ∂physicalVolume Ball ρ) =
        fun k => ∫ x, (ρ x * ψ x) * L (a (s k) p x) ∂μ :=
      funext fun k => physical_test_value hρ hpos ψ L (a (s k) p)
    rwa [hEq, physical_test_value hρ hpos ψ L (A p)]
  refine ⟨fun p => (the_actual_positive_density_keeps_the_same_essential_bound
    V ρ M (A p) hρ hpos).2 (hEnd p), hPhys, ?_⟩
  intro p ψ L hψ hcs
  have hw := weighted_compact_test_memLp hρ hpos hupper hψ hcs
  have hwInt : Integrable (fun x => ρ x * ψ x) μ := hw.integrable (by norm_num)
  have hi := (the_actual_physical_density_is_inserted_in_the_same_tests ρ ψ hρ hpos).1.mpr hwInt
  have heRow : Tendsto (fun k => e (s k) p) atTop (𝓝 0) := by
    have ht : Tendsto (fun k => π p ((e ∘ s) k)) atTop (𝓝 (π p 0)) :=
      (π p).continuous.continuousAt.tendsto.comp he
    rw [map_zero] at ht
    exact ht
  have hSeam := the_actual_seam_error_vanishes_against_the_same_physical_l2_tests
    V ρ ψ L (fun k => e (s k) p) atTop hρ hpos hw heRow
  have hLim := (hPhys p ψ L hi).add hSeam
  simpa only [physical_test_add hρ hpos hw L, add_zero] using hLim

end KnotHolonomy.ProofExecution20261113.OriginalFilledForcingHasItsActualBoundedWeakLimit
