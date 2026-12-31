import KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Holder

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000

namespace KnotHolonomy.ProofExecution20261113.OriginalCriticalUnitBallJetsHaveTheirActualWeakLimits

universe u v

open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (E4 μ L3 Jet weak weakJet)

abbrev L2 (W : Type u) [NormedAddCommGroup W] := Lp W 2 μ

def ExpectedActualCriticalCarrierHasItsSameL2Read : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W],
    ∃ (J : L3 W →L[ℝ] L2 W) (C : ℝ), 0 < C ∧ ‖J‖ ≤ C ∧
      ∀ u : L3 W, (fun x : E4 => J u x) =ᵐ[μ] fun x => u x

def ExpectedActualFiniteHilbertBallHasCommonWeakCluster : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ι : Type v) [Fintype ι] (u : ℕ → ι → H) (M : ℝ),
    0 ≤ M → (∀ n i, ‖u n i‖ ≤ M) →
    ∃ (l : Filter ℕ) (v : ι → H), l.NeBot ∧ l ≤ atTop ∧
      (∀ i, ‖v i‖ ≤ M) ∧
      ∀ i (φ : H), Tendsto (fun n => inner ℝ φ (u n i)) l (𝓝 (inner ℝ φ (v i)))

def ExpectedActualWeakL2ReadRetainsCriticalBound : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (W : Type u) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (l : Filter ℕ) (u : ℕ → L3 W) (q : ℕ → L2 W) (v : L2 W) (M : ℝ),
    l.NeBot → 0 ≤ M → (∀ n, ‖u n‖ ≤ M) →
    (∀ n, (fun x : E4 => q n x) =ᵐ[μ] fun x => u n x) →
    (∀ φ : L2 W, Tendsto (fun n => inner ℝ φ (q n)) l (𝓝 (inner ℝ φ v))) →
    ∃ w : L3 W, (fun x : E4 => w x) =ᵐ[μ] (fun x => v x) ∧ ‖w‖ ≤ M

def ExpectedActualAllCriticalCoordinatesHaveSameCommonWeakLimit : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (W : Type u) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (ι : Type v) [Fintype ι] (u : ℕ → ι → L3 W) (M : ℝ),
    0 ≤ M → (∀ n i, ‖u n i‖ ≤ M) →
    ∃ (l : Filter ℕ) (J : L3 W →L[ℝ] L2 W) (v : ι → L3 W),
      l.NeBot ∧ l ≤ atTop ∧ (∀ w : L3 W, (fun x : E4 => J w x) =ᵐ[μ] fun x => w x) ∧
      (∀ i, ‖v i‖ ≤ M) ∧
      ∀ i (φ : L2 W),
        Tendsto (fun n => inner ℝ φ (J (u n i))) l (𝓝 (inner ℝ φ (J (v i))))

def ExpectedActualStrongValuesKeepTheirCommonWeakDerivative : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (W : Type u) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (l : Filter ℕ) (J : L3 W →L[ℝ] L2 W) (u d : ℕ → L3 W) (a b : L3 W) (i : Fin 4),
    l.NeBot → (∀ f : L3 W, (fun x : E4 => J f x) =ᵐ[μ] fun x => f x) →
    (∀ n, weak (u n) (d n) i) → Tendsto u l (𝓝 a) →
    (∀ φ : L2 W, Tendsto (fun n => inner ℝ φ (J (d n))) l (𝓝 (inner ℝ φ (J b)))) →
    weak a b i

def ExpectedActualWeakSecondGraphKeepsSameStrongValuesAndFirstJets : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (W : Type u) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (u : ℕ → Jet W) (a : L3 W) (d : Fin 4 → L3 W) (M : ℝ),
    (∀ n, weakJet (u n)) → Tendsto (fun n => (u n).1) atTop (𝓝 a) →
    (∀ i, Tendsto (fun n => (u n).2.1 i) atTop (𝓝 (d i))) →
    0 ≤ M → (∀ n i j, ‖(u n).2.2 i j‖ ≤ M) →
    ∃ (l : Filter ℕ) (J : L3 W →L[ℝ] L2 W) (q : Fin 4 → Fin 4 → L3 W),
      l.NeBot ∧ l ≤ atTop ∧ weakJet (a, d, q) ∧
      (∀ f : L3 W, (fun x : E4 => J f x) =ᵐ[μ] fun x => f x) ∧
      (∀ i j, ‖q i j‖ ≤ M) ∧
      ∀ i j (φ : L2 W),
        Tendsto (fun n => inner ℝ φ (J ((u n).2.2 i j))) l (𝓝 (inner ℝ φ (J (q i j))))

open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry
  (TestDerivative the_same_bounded_weak_test_is_an_actual_continuous_linear_map)

open private compact_test_bound test_mul_integrable test_derivative_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry

set_option Elab.async false
set_option maxRecDepth 4096

private instance finiteBallVolume : IsFiniteMeasure μ := by
  constructor
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact measure_ball_lt_top

private theorem bounded_memLp {W : Type u} [NormedAddCommGroup W] {f : E4 → W}
    (p : ℝ≥0∞) (hf : AEStronglyMeasurable f μ) (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) :
    MemLp f p μ :=
  (memLp_top_of_bound hf B (Filter.Eventually.of_forall hB)).mono_exponent le_top

private def sameL2CLM {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (3 : ℝ≥0∞))] : L3 W →L[ℝ] L2 W :=
  let A : L3 W →ₗ[ℝ] L2 W :=
    { toFun := fun f => ⟨f.val, Lp.antitone (by norm_num : (2 : ℝ≥0∞) ≤ 3) f.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  A.mkContinuous (μ univ ^ (1 / 6 : ℝ)).toReal <| by
    intro f
    have hExp : 1 / (2 : ℝ≥0∞).toReal - 1 / (3 : ℝ≥0∞).toReal = (1 / 6 : ℝ) := by
      norm_num
    have hLp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (by norm_num : (2 : ℝ≥0∞) ≤ 3) (Lp.aestronglyMeasurable f)
    rw [hExp] at hLp
    have hFactor : μ univ ^ (1 / 6 : ℝ) ≠ (⊤ : ℝ≥0∞) :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6) (measure_ne_top μ univ)
    change (eLpNorm f 2 μ).toReal ≤ (μ univ ^ (1 / 6 : ℝ)).toReal * (eLpNorm f 3 μ).toReal
    rw [mul_comm, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) hFactor) hLp

theorem the_same_critical_carrier_has_its_actual_l2_read :
    ExpectedActualCriticalCarrierHasItsSameL2Read.{u} := by
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro W _ _
  let J : L3 W →L[ℝ] L2 W := sameL2CLM
  exact ⟨J, ‖J‖ + 1, add_pos_of_nonneg_of_pos (ContinuousLinearMap.opNorm_nonneg J) zero_lt_one,
    le_add_of_nonneg_right zero_le_one, fun _ => Filter.EventuallyEq.rfl⟩

theorem the_same_finite_hilbert_ball_has_its_actual_common_weak_cluster :
    ExpectedActualFiniteHilbertBallHasCommonWeakCluster.{u,v} := by
  intro H _ _ _ ι _ u M _ hBound
  let s : Set (WeakDual ℝ H) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) M
  let f : ℕ → ι → WeakDual ℝ H := fun n i =>
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (u n i))
  have hs : IsCompact s := WeakDual.isCompact_closedBall _ _
  have hprod : IsCompact {g : ι → WeakDual ℝ H | ∀ i, g i ∈ s} :=
    isCompact_pi_infinite (fun _ => hs)
  have hf (n : ℕ) : ∀ i, f n i ∈ s := by
    intro i
    change InnerProductSpace.toDual ℝ H (u n i) ∈ Metric.closedBall (0 : StrongDual ℝ H) M
    rw [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
    exact hBound n i
  obtain ⟨z, hz, hCluster⟩ := hprod.exists_mapClusterPt
    (f := (atTop : Filter ℕ)) (u := f) (by
      rw [le_principal_iff]
      change ∀ᶠ n in (atTop : Filter ℕ), ∀ i, f n i ∈ s
      exact Filter.Eventually.of_forall hf)
  let l := (atTop : Filter ℕ) ⊓ Filter.comap f (𝓝 z)
  have hl : l.NeBot := Filter.neBot_inf_comap_iff_map.mpr (by
    simpa only [ClusterPt, inf_comm] using hCluster.clusterPt)
  have hLim : Tendsto f l (𝓝 z) := Filter.map_le_iff_le_comap.mpr inf_le_right
  let w : ι → H := fun i => (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual (z i))
  refine ⟨l, w, hl, inf_le_left, ?_, ?_⟩
  · intro i
    have hi := hz i
    change WeakDual.toStrongDual (z i) ∈ Metric.closedBall (0 : StrongDual ℝ H) M at hi
    rw [Metric.mem_closedBall, dist_zero_right] at hi
    change ‖(InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual (z i))‖ ≤ M
    rw [LinearIsometryEquiv.norm_map]
    exact hi
  · intro i φ
    have hE : Continuous (fun z : ι → WeakDual ℝ H => z i φ) :=
      (WeakDual.eval_continuous φ).comp (continuous_apply i)
    have hT := hE.continuousAt.tendsto.comp hLim
    have hSeq (n : ℕ) : f n i φ = inner ℝ φ (u n i) := by
      change InnerProductSpace.toDual ℝ H (u n i) φ = _
      rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
    have hVal : z i φ = inner ℝ φ (w i) := by
      change WeakDual.toStrongDual (z i) φ = _
      calc
        _ = inner ℝ (w i) φ := (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
          (x := φ) (y := WeakDual.toStrongDual (z i))).symm
        _ = _ := real_inner_comm φ (w i)
    change Tendsto (fun n => f n i φ) l (𝓝 (z i φ)) at hT
    simpa only [hSeq, hVal] using hT

private theorem same_l2_pair_read {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (f g : L2 W) {f₀ g₀ : E4 → W}
    (hf : (fun x : E4 => f x) =ᵐ[μ] f₀) (hg : (fun x : E4 => g x) =ᵐ[μ] g₀) :
    (fun x : E4 => inner ℝ (f x) (g x)) =ᵐ[μ] fun x => inner ℝ (f₀ x) (g₀ x) := by
  filter_upwards [hf, hg] with x hfx hgx
  exact congrArg₂ (inner ℝ) hfx hgx

private def cubicCut {W : Type u} [NormedAddCommGroup W] (v : E4 → W) (N : ℕ) : E4 → ℝ :=
  {x | ‖v x‖ ≤ (N : ℝ)}.indicator (fun x => ‖v x‖ ^ (3 : ℕ))

private theorem critical_norm_integral {W : Type u} [NormedAddCommGroup W] (f : L3 W) :
    (∫ x : E4, ‖f x‖ ^ (3 : ℝ) ∂μ) ^ (1 / 3 : ℝ) = ‖f‖ := by
  have h := (Lp.memLp f).eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)
  have hNonneg : 0 ≤ ∫ x : E4, ‖f x‖ ^ (3 : ℝ) ∂μ :=
    integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [Lp.norm_def f, h]
  norm_num only [ENNReal.toReal_ofNat, one_div]
  exact (ENNReal.toReal_ofReal (Real.rpow_nonneg hNonneg _)).symm

private theorem cube_root_cancel {x : ℝ} (hx : 0 ≤ x) : (x ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private theorem cubic_bound_of_holder {I M : ℝ} (hI : 0 ≤ I) (hM : 0 ≤ M)
    (h : I ≤ M * I ^ (2 / 3 : ℝ)) : I ≤ M ^ (3 : ℕ) := by
  rcases eq_or_lt_of_le hI with hzero | hPos
  · rw [← hzero]
    positivity
  have hPow : 0 < I ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hPos _
  have hDiv : I / I ^ (2 / 3 : ℝ) ≤ M := (div_le_iff₀ hPow).mpr h
  have hRoot : I ^ (1 / 3 : ℝ) = I / I ^ (2 / 3 : ℝ) := by
    calc
      _ = I ^ ((1 : ℝ) - 2 / 3) := by
        congr 1
        norm_num
      _ = _ := by rw [Real.rpow_sub hPos, Real.rpow_one]
  apply (Real.rpow_le_rpow_iff hI (pow_nonneg hM _) (by norm_num : (0 : ℝ) < 1 / 3)).mp
  rw [cube_root_cancel hM, hRoot]
  exact hDiv

private theorem cubic_cut_integral_bound {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] (l : Filter ℕ) [l.NeBot]
    (u : ℕ → L3 W) (q : ℕ → L2 W) (v : L2 W) (M : ℝ) (hM : 0 ≤ M)
    (hBound : ∀ n, ‖u n‖ ≤ M)
    (hRead : ∀ n, (fun x : E4 => q n x) =ᵐ[μ] fun x => u n x)
    (hWeak : ∀ φ : L2 W, Tendsto (fun n => inner ℝ φ (q n)) l (𝓝 (inner ℝ φ v)))
    (N : ℕ) :
    Integrable (cubicCut (fun x : E4 => v x) N) μ ∧
      (∫ x : E4, cubicCut (fun y : E4 => v y) N x ∂μ) ≤ M ^ (3 : ℕ) := by
  let s : Set E4 := {x | ‖v x‖ ≤ (N : ℝ)}
  let t : E4 → W := s.indicator (fun x => ‖v x‖ • v x)
  have hs : MeasurableSet s := measurableSet_le (Lp.stronglyMeasurable v).norm.measurable measurable_const
  have ht : StronglyMeasurable t :=
    ((Lp.stronglyMeasurable v).norm.smul (Lp.stronglyMeasurable v)).indicator hs
  have hTBound (x : E4) : ‖t x‖ ≤ (N : ℝ) ^ (2 : ℕ) := by
    by_cases hx : x ∈ s
    · have hx' : ‖v x‖ ≤ (N : ℝ) := hx
      simp only [t, indicator_of_mem hx, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      rw [pow_two]
      exact mul_le_mul hx' hx' (norm_nonneg _) (Nat.cast_nonneg _)
    · simp only [t, indicator_of_notMem hx, norm_zero]
      positivity
  have hT₂ : MemLp t 2 μ := bounded_memLp 2 ht.aestronglyMeasurable _ hTBound
  have hTₚ : MemLp t (ENNReal.ofReal (3 / 2 : ℝ)) μ :=
    bounded_memLp _ ht.aestronglyMeasurable _ hTBound
  let φ : L2 W := hT₂.toLp t
  let b := cubicCut (fun x : E4 => v x) N
  let I := ∫ x : E4, b x ∂μ
  have hb (x : E4) : 0 ≤ b x := by
    by_cases hx : x ∈ s
    · change 0 ≤ s.indicator (fun y => ‖v y‖ ^ (3 : ℕ)) x
      rw [indicator_of_mem hx]
      positivity
    · change 0 ≤ s.indicator (fun y => ‖v y‖ ^ (3 : ℕ)) x
      rw [indicator_of_notMem hx]
  have hbPow (x : E4) : ‖t x‖ ^ (3 / 2 : ℝ) = b x := by
    change ‖s.indicator (fun y => ‖v y‖ • v y) x‖ ^ (3 / 2 : ℝ) =
      s.indicator (fun y => ‖v y‖ ^ (3 : ℕ)) x
    by_cases hx : x ∈ s
    · simp only [indicator_of_mem hx, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      rw [← pow_two, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg (v x))]
      norm_num [Real.rpow_natCast]
    · simp only [indicator_of_notMem hx, norm_zero, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  have hIntB : Integrable b μ := by
    have hP : (ENNReal.ofReal (3 / 2 : ℝ)).toReal = (3 / 2 : ℝ) := by norm_num
    have h := hTₚ.integrable_norm_rpow (by positivity) (by simp)
    rw [hP] at h
    exact h.congr (Filter.Eventually.of_forall hbPow)
  have hInnerB (x : E4) : inner ℝ (t x) (v x) = b x := by
    change inner ℝ (s.indicator (fun y => ‖v y‖ • v y) x) (v x) =
      s.indicator (fun y => ‖v y‖ ^ (3 : ℕ)) x
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, indicator_of_mem hx, real_inner_smul_left, real_inner_self_eq_norm_sq]
      ring
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, inner_zero_left]
  have hPair : inner ℝ φ v = I := by
    rw [MeasureTheory.L2.inner_def]
    exact integral_congr_ae
      ((same_l2_pair_read φ v hT₂.coeFn_toLp Filter.EventuallyEq.rfl).trans
        (Filter.Eventually.of_forall hInnerB))
  have hConj : (3 / 2 : ℝ).HolderConjugate 3 :=
    (Real.holderConjugate_iff_eq_conjExponent (by norm_num)).mpr (by norm_num)
  have hPairBound (n : ℕ) : inner ℝ φ (q n) ≤ M * I ^ (2 / 3 : ℝ) := by
    have hAE := same_l2_pair_read φ (q n) hT₂.coeFn_toLp (hRead n)
    have hInt := (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) φ (q n)).congr hAE
    have hu3 : MemLp (fun x : E4 => u n x) (ENNReal.ofReal (3 : ℝ)) μ := by
      simpa only [ENNReal.ofReal_ofNat] using Lp.memLp (u n)
    let _ : ENNReal.HolderConjugate (ENNReal.ofReal (3 / 2 : ℝ)) (ENNReal.ofReal (3 : ℝ)) :=
      hConj.ennrealOfReal
    have hMul := hTₚ.norm.integrable_mul hu3.norm
    calc
      inner ℝ φ (q n) = ∫ x : E4, inner ℝ (t x) (u n x) ∂μ := by
        rw [MeasureTheory.L2.inner_def, integral_congr_ae hAE]
      _ ≤ ∫ x : E4, ‖t x‖ * ‖u n x‖ ∂μ :=
        integral_mono_ae hInt hMul (Filter.Eventually.of_forall fun x => real_inner_le_norm _ _)
      _ ≤ (∫ x : E4, ‖t x‖ ^ (3 / 2 : ℝ) ∂μ) ^ (1 / (3 / 2) : ℝ) *
            (∫ x : E4, ‖u n x‖ ^ (3 : ℝ) ∂μ) ^ (1 / 3 : ℝ) :=
        integral_mul_norm_le_Lp_mul_Lq hConj hTₚ hu3
      _ = I ^ (2 / 3 : ℝ) * ‖u n‖ := by
        simp_rw [hbPow]
        rw [critical_norm_integral (u n)]
        congr 2
        norm_num
      _ ≤ M * I ^ (2 / 3 : ℝ) := by
        rw [mul_comm M]
        exact mul_le_mul_of_nonneg_left (hBound n)
          (Real.rpow_nonneg (integral_nonneg hb) _)
  have hLim := le_of_tendsto' (hWeak φ) hPairBound
  rw [hPair] at hLim
  exact ⟨hIntB, cubic_bound_of_holder (integral_nonneg hb) hM hLim⟩

private theorem cubic_cut_lintegral_limit {W : Type u} [NormedAddCommGroup W]
    (v : L2 W) (M : ℝ)
    (h : ∀ N, Integrable (cubicCut (fun x : E4 => v x) N) μ ∧
      (∫ x : E4, cubicCut (fun y : E4 => v y) N x ∂μ) ≤ M ^ (3 : ℕ)) :
    (∫⁻ x : E4, ENNReal.ofReal (‖v x‖ ^ (3 : ℕ)) ∂μ) ≤ ENNReal.ofReal (M ^ (3 : ℕ)) := by
  let F : ℕ → E4 → ℝ≥0∞ := fun N x => ENNReal.ofReal (cubicCut (fun y : E4 => v y) N x)
  have hMeas (N : ℕ) : Measurable (F N) :=
    (((Lp.stronglyMeasurable v).norm.measurable.pow_const 3).indicator
      (measurableSet_le (Lp.stronglyMeasurable v).norm.measurable measurable_const)).ennreal_ofReal
  have hMono : Monotone F := by
    intro N K hNK x
    have hNK' : (N : ℝ) ≤ (K : ℝ) := by exact_mod_cast hNK
    change ENNReal.ofReal ({y : E4 | ‖v y‖ ≤ (N : ℝ)}.indicator (fun y => ‖v y‖ ^ (3 : ℕ)) x) ≤
      ENNReal.ofReal ({y : E4 | ‖v y‖ ≤ (K : ℝ)}.indicator (fun y => ‖v y‖ ^ (3 : ℕ)) x)
    by_cases hx : x ∈ {y : E4 | ‖v y‖ ≤ (N : ℝ)}
    · have hx' : ‖v x‖ ≤ (N : ℝ) := hx
      have hKx : x ∈ {y : E4 | ‖v y‖ ≤ (K : ℝ)} := hx'.trans hNK'
      rw [indicator_of_mem hx, indicator_of_mem hKx]
    · rw [indicator_of_notMem hx, ENNReal.ofReal_zero]
      exact zero_le
  have hSup : (fun x => ⨆ N, F N x) = fun x : E4 => ENNReal.ofReal (‖v x‖ ^ (3 : ℕ)) := by
    funext x
    apply le_antisymm
    · apply iSup_le
      intro N
      by_cases hx : x ∈ {y : E4 | ‖v y‖ ≤ (N : ℝ)}
      · simp only [F, cubicCut, indicator_of_mem hx, le_refl]
      · simp only [F, cubicCut, indicator_of_notMem hx, ENNReal.ofReal_zero, zero_le]
    · obtain ⟨N, hN⟩ := exists_nat_ge ‖v x‖
      have hAt : F N x = ENNReal.ofReal (‖v x‖ ^ (3 : ℕ)) := by
        have hx : x ∈ {y : E4 | ‖v y‖ ≤ (N : ℝ)} := hN
        simp only [F, cubicCut, indicator_of_mem hx]
      rw [← hAt]
      exact le_iSup (fun K => F K x) N
  rw [← hSup, lintegral_iSup hMeas hMono]
  apply iSup_le
  intro N
  have hNonneg (x : E4) : 0 ≤ cubicCut (fun y : E4 => v y) N x := by
    unfold cubicCut
    by_cases hx : x ∈ {y : E4 | ‖v y‖ ≤ (N : ℝ)}
    · rw [indicator_of_mem hx]
      positivity
    · rw [indicator_of_notMem hx]
  change (∫⁻ x : E4, ENNReal.ofReal (cubicCut (fun y : E4 => v y) N x) ∂μ) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal (h N).1 (Filter.Eventually.of_forall hNonneg)]
  exact ENNReal.ofReal_le_ofReal (h N).2

theorem the_same_weak_l2_read_retains_its_actual_critical_bound :
    ExpectedActualWeakL2ReadRetainsCriticalBound.{u} := by
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro W _ _ _ l u q v M hl hM hBound hRead hWeak
  let _ : l.NeBot := hl
  have hBulk := cubic_cut_lintegral_limit v M
    (fun N => cubic_cut_integral_bound l u q v M hM hBound hRead hWeak N)
  have hNorm : eLpNorm (fun x : E4 => v x) 3 μ ≤ ENNReal.ofReal M := by
    have hE (x : E4) : ‖v x‖ₑ ^ (3 : ℝ) = ENNReal.ofReal (‖v x‖ ^ (3 : ℕ)) := by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)]
      exact congrArg ENNReal.ofReal (Real.rpow_natCast ‖v x‖ 3)
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)
      (Lp.aestronglyMeasurable v)]
    norm_num only [ENNReal.toReal_ofNat]
    simp_rw [hE]
    refine (ENNReal.rpow_le_rpow hBulk (by norm_num : (0 : ℝ) ≤ 1 / 3)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hM _)
      (by norm_num : (0 : ℝ) ≤ 1 / 3), cube_root_cancel hM]
  have hMem : MemLp (fun x : E4 => v x) 3 μ :=
    hNorm.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hMem.toLp _, hMem.coeFn_toLp, ?_⟩
  rw [Lp.norm_toLp]
  simpa only [ENNReal.toReal_ofReal hM] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hNorm

set_option backward.isDefEq.respectTransparency false in
theorem the_same_actual_critical_coordinates_have_one_common_weak_limit :
    ExpectedActualAllCriticalCoordinatesHaveSameCommonWeakLimit.{u,v} := by
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro W _ _ _ ι _ u M hM hBound
  obtain ⟨J, C, hC, hJ, hRead⟩ := the_same_critical_carrier_has_its_actual_l2_read W
  have hJBound (n : ℕ) (i : ι) : ‖J (u n i)‖ ≤ C * M :=
    (J.le_of_opNorm_le hJ _).trans (mul_le_mul_of_nonneg_left (hBound n i) hC.le)
  obtain ⟨l, z, hl, hAt, _, hWeak⟩ :=
    the_same_finite_hilbert_ball_has_its_actual_common_weak_cluster
      (L2 W) ι (fun n i => J (u n i)) (C * M) (mul_nonneg hC.le hM) hJBound
  have hSteps (i : ι) : ∃ w : L3 W,
      (fun x : E4 => w x) =ᵐ[μ] (fun x => z i x) ∧ ‖w‖ ≤ M :=
    the_same_weak_l2_read_retains_its_actual_critical_bound W l
      (fun n => u n i) (fun n => J (u n i)) (z i) M hl hM (fun n => hBound n i)
      (fun n => hRead (u n i)) (hWeak i)
  choose w hVal hNorm using hSteps
  refine ⟨l, J, w, hl, hAt, hRead, hNorm, ?_⟩
  intro i φ
  have hJw : J (w i) = z i := Lp.ext ((hRead (w i)).trans (hVal i))
  rw [hJw]
  exact hWeak i φ

set_option backward.isDefEq.respectTransparency false in
theorem the_same_actual_strong_values_keep_their_common_weak_derivative :
    ExpectedActualStrongValuesKeepTheirCommonWeakDerivative.{u} := by
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro W _ _ _ l J u d a b i hl hRead hRows hStrong hWeak
  let _ : l.NeBot := hl
  intro ψ hψ hK hBall
  obtain ⟨M, _, hBound⟩ := compact_test_bound ψ hψ.continuous hK
  have hψDerivative := (test_derivative_smooth hψ i).continuous
  obtain ⟨MD, hMD, hBoundD⟩ :=
    compact_test_bound (TestDerivative ψ i) hψDerivative (hK.fderiv_apply ℝ _)
  obtain ⟨_, _, hOperators⟩ := the_same_bounded_weak_test_is_an_actual_continuous_linear_map W
  obtain ⟨D, hD, _⟩ :=
    hOperators (TestDerivative ψ i) MD hψDerivative.aestronglyMeasurable hMD
      (Filter.Eventually.of_forall hBoundD)
  apply ext_inner_left ℝ
  intro k
  have hsPair (x : E4) : ‖ψ x • k‖ ≤ M * ‖k‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hBound x) (norm_nonneg _)
  have hK₂ : MemLp (fun x : E4 => ψ x • k) 2 μ :=
    bounded_memLp 2 (hψ.continuous.smul continuous_const).aestronglyMeasurable _ hsPair
  let φ : L2 W := hK₂.toLp _
  have hPair (f : L3 W) : inner ℝ φ (J f) = inner ℝ k (∫ x : E4, ψ x • f x ∂μ) := by
    have hAE := same_l2_pair_read φ (J f) hK₂.coeFn_toLp (hRead f)
    have hInt := test_mul_integrable f hψ.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall hBound)
    calc
      _ = ∫ x : E4, inner ℝ (ψ x • k) (f x) ∂μ := by
        rw [MeasureTheory.L2.inner_def, integral_congr_ae hAE]
      _ = ∫ x : E4, inner ℝ k (ψ x • f x) ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          change inner ℝ (ψ x • k) (f x) = inner ℝ k (ψ x • f x)
          rw [real_inner_smul_left, real_inner_smul_right]
      _ = _ := (innerSL ℝ k).integral_comp_comm hInt
  have hLeft :
      Tendsto (fun n => inner ℝ k (∫ x : E4, ψ x • d n x ∂μ)) l
        (𝓝 (inner ℝ k (∫ x : E4, ψ x • b x ∂μ))) := by
    simpa only [hPair] using hWeak φ
  let A : L3 W →L[ℝ] ℝ := (innerSL ℝ k).comp (-D)
  have hRight : Tendsto (fun n => A (u n)) l (𝓝 (A a)) :=
    A.continuous.continuousAt.tendsto.comp hStrong
  have hEval (f : L3 W) : A f = inner ℝ k (-(∫ x : E4, TestDerivative ψ i x • f x ∂μ)) := by
    change inner ℝ k ((-D) f) = _
    rw [neg_apply, hD]
  have hSeq : (fun n => A (u n)) = fun n => inner ℝ k (∫ x : E4, ψ x • d n x ∂μ) := by
    funext n
    rw [hEval, hRows n ψ hψ hK hBall]
  rw [hSeq, hEval a] at hRight
  exact tendsto_nhds_unique hLeft hRight

set_option backward.isDefEq.respectTransparency false in
theorem the_same_actual_second_weak_graph_keeps_its_strong_values_and_first_jets :
    ExpectedActualWeakSecondGraphKeepsSameStrongValuesAndFirstJets.{u} := by
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro W _ _ _ u a d M hWeak hValue hFirst hM hBound
  obtain ⟨l, J, v, hl, hAt, hRead, hNorm, hLim⟩ :=
    the_same_actual_critical_coordinates_have_one_common_weak_limit W (Fin 4 × Fin 4)
      (fun n ij => (u n).2.2 ij.1 ij.2) M hM (fun n ij => hBound n ij.1 ij.2)
  let q : Fin 4 → Fin 4 → L3 W := fun i j => v (i, j)
  have hValue' := hValue.mono_left hAt
  have hFirst' (i : Fin 4) := (hFirst i).mono_left hAt
  have hRows₁ (i : Fin 4) : weak a (d i) i := by
    apply the_same_actual_strong_values_keep_their_common_weak_derivative W l J
      (fun n => (u n).1) (fun n => (u n).2.1 i) a (d i) i hl hRead
      (fun n => (hWeak n).1 i) hValue'
    intro φ
    exact ((innerSL ℝ φ).comp J).continuous.continuousAt.tendsto.comp (hFirst' i)
  have hRows₂ (i j : Fin 4) : weak (d i) (q i j) j :=
    the_same_actual_strong_values_keep_their_common_weak_derivative W l J
      (fun n => (u n).2.1 i) (fun n => (u n).2.2 i j) (d i) (q i j) j hl hRead
      (fun n => (hWeak n).2 i j) (hFirst' i) (hLim (i, j))
  exact ⟨l, J, q, hl, hAt, ⟨hRows₁, hRows₂⟩, hRead,
    fun i j => hNorm (i, j), fun i j => hLim (i, j)⟩

#print axioms the_same_critical_carrier_has_its_actual_l2_read
#print axioms the_same_finite_hilbert_ball_has_its_actual_common_weak_cluster
#print axioms the_same_weak_l2_read_retains_its_actual_critical_bound
#print axioms the_same_actual_critical_coordinates_have_one_common_weak_limit
#print axioms the_same_actual_strong_values_keep_their_common_weak_derivative
#print axioms the_same_actual_second_weak_graph_keeps_its_strong_values_and_first_jets

end KnotHolonomy.ProofExecution20261113.OriginalCriticalUnitBallJetsHaveTheirActualWeakLimits
