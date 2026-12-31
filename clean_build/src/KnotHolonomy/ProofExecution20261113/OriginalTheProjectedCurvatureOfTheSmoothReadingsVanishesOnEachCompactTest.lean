import KnotHolonomy.ProofExecution20261113.OriginalZeroPositiveCurvatureTestsTheCorrectedRowWithoutDifferentiatingIt

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000000

open scoped ContDiff InnerProductSpace Classical Topology
open MeasureTheory Filter
open KnotHolonomy.ProofExecution20261113
open OriginalZeroPositiveCurvatureTestsTheCorrectedRowWithoutDifferentiatingIt

namespace KnotHolonomy.ProofExecution20261113.OriginalTheProjectedCurvatureOfTheSmoothReadingsVanishesOnEachCompactTest

private abbrev X := EuclideanSpace ℝ (Fin 4)
private abbrev Q := Quaternion ℝ
private abbrev FieldQ := X → Q
private abbrev Conn := Fin 4 → FieldQ
private abbrev Weights := Fin 4 → Fin 4 → X → ℝ

private def d (i : Fin 4) (v : FieldQ) (x : X) : Q :=
  fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))

private abbrev Jet := Fin 4 → Fin 4 → FieldQ

private def curvature (z : Jet) (C : Conn) (x : X) (i j : Fin 4) : Q :=
  z i j x - z j i x + C i x * C j x - C j x * C i x

private def firstJet (C : Conn) : Jet := fun i j => d i (C j)

private def project (c : Weights) (z : Jet) (C : Conn) (x : X) : Q :=
  ∑ i, ∑ j, c i j x • curvature z C x i j

private def SmallError (ν : Measure X) (f : ℕ → FieldQ) : Prop :=
  (∀ n, MemLp (f n) 2 ν) ∧ Tendsto (fun n => eLpNorm (f n) 2 ν) atTop (𝓝 0)

section
open scoped ENNReal
variable {ν : Measure X} {f g : ℕ → FieldQ}

private theorem transfer (hf : SmallError ν f) (he : ∀ n, f n =ᵐ[ν] g n) :
    SmallError ν g := by
  refine ⟨fun n => (memLp_congr_ae (he n)).mp (hf.1 n), ?_⟩
  exact hf.2.congr' (Eventually.of_forall fun n => eLpNorm_congr_ae (he n))

private theorem add_small (hf : SmallError ν f) (hg : SmallError ν g) :
    SmallError ν (fun n x => f n x + g n x) := by
  refine ⟨fun n => (hf.1 n).add (hg.1 n), ?_⟩
  have h := hf.2.add hg.2
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) (fun n => ?_)
  exact eLpNorm_add_le (f := f n) (g := g n) (by norm_num : (1 : ℝ≥0∞) ≤ 2)

private theorem sub_small (hf : SmallError ν f) (hg : SmallError ν g) :
    SmallError ν (fun n x => f n x - g n x) := by
  refine ⟨fun n => (hf.1 n).sub (hg.1 n), ?_⟩
  have h := hf.2.add hg.2
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) (fun n => ?_)
  exact eLpNorm_sub_le (f := f n) (g := g n) (by norm_num : (1 : ℝ≥0∞) ≤ 2)

private theorem sum_small (a : Fin 4 → ℕ → FieldQ)
    (ha : ∀ i, SmallError ν (a i)) :
    SmallError ν (fun n x => ∑ i, a i n x) := by
  refine ⟨fun n => memLp_finsetSum (f := fun i => a i n) Finset.univ
    (fun i _ => (ha i).1 n), ?_⟩
  have h := tendsto_finsetSum Finset.univ (fun i _ => (ha i).2)
  simp only [Finset.sum_const_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) (fun n => ?_)
  have he : (fun x => ∑ i, a i n x) = ∑ i, a i n := by
    funext x
    rw [Finset.sum_apply]
  exact le_trans (congrArg (fun f : FieldQ => eLpNorm f 2 ν) he).le
    (eLpNorm_sum_le (μ := ν) (s := Finset.univ) (f := fun i => a i n)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2))

private theorem dominated_small (hf : SmallError ν f) (L : ℝ)
    (hm : ∀ n, AEStronglyMeasurable (g n) ν)
    (hb : ∀ n, ∀ᵐ x ∂ν, ‖g n x‖ ≤ L * ‖f n x‖) :
    SmallError ν g := by
  have hle (n : ℕ) : eLpNorm (g n) 2 ν ≤ ‖L‖ₑ * eLpNorm (f n) 2 ν := by
    rw [← eLpNorm_const_smul L (f n) 2 ν]
    refine eLpNorm_mono_ae (hm n) ?_
    filter_upwards [hb n] with x hx
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    exact hx.trans (mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _))
  have ht := ENNReal.Tendsto.const_mul (a := ‖L‖ₑ) hf.2 (Or.inr enorm_ne_top)
  rw [mul_zero] at ht
  refine ⟨fun n => ?_, tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds ht (fun _ => bot_le) hle⟩
  exact (hle n).trans_lt (ENNReal.mul_lt_top (Ne.lt_top enorm_ne_top) (hf.1 n))

-- Choose a positive radius whose constant function already fits the L² budget.
private theorem constant_radius [IsFiniteMeasure ν] (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ eLpNorm (fun _ : X => δ) 2 ν ≤ ε := by
  let u : X → ℝ := fun _ => 1
  have hu : MemLp u 2 ν := memLp_const _
  have ht : Tendsto (fun t : ℝ => ‖t‖ₑ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [Real.enorm_eq_ofReal_abs, norm_zero, Real.norm_eq_abs, abs_zero, ENNReal.ofReal_zero] using
      (ENNReal.tendsto_ofReal h.norm)
  have hb := ENNReal.Tendsto.mul_const (b := eLpNorm u 2 ν) ht (Or.inr hu.ne)
  rw [zero_mul] at hb
  have hp : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hd⟩ := (hp.and (ENNReal.tendsto_nhds_zero.mp hb ε hε)).exists
  refine ⟨δ, hδ, ?_⟩
  rw [← eLpNorm_const_smul δ u 2 ν] at hd
  have he : δ • u = (fun _ : X => δ) := by
    funext x
    simp [u]
  rwa [he] at hd

end

private theorem bound_one {K : Set X} (hK : IsCompact K)
    (v : FieldQ) (vn : ℕ → FieldQ) (hv : ContinuousOn v K)
    (hn : ∀ n, Continuous (vn n)) (ht : TendstoUniformlyOn vn v atTop K) :
    ∃ L : ℝ, (∀ x ∈ K, ‖v x‖ ≤ L) ∧ ∀ n, ∀ x ∈ K, ‖vn n x‖ ≤ L := by
  obtain ⟨C, hc⟩ := hK.exists_bound_of_continuousOn hv
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (Metric.tendstoUniformlyOn_iff.mp ht 1 zero_lt_one)
  choose b hb using fun n : Fin N =>
    hK.exists_bound_of_continuousOn (hn n.val).continuousOn
  obtain ⟨M, hM⟩ := Finite.bddAbove_range b
  refine ⟨max M (C + 1), ?_, ?_⟩
  · intro x hx
    exact (hc x hx).trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))
  intro n x hx
  rcases lt_or_ge n N with h | h
  · let k : Fin N := ⟨n, h⟩
    exact (hb k x hx).trans ((hM (Set.mem_range_self k)).trans (le_max_left _ _))
  · have hd := hN n h x hx
    rw [dist_comm, dist_eq_norm] at hd
    calc
      ‖vn n x‖ = ‖v x + (vn n x - v x)‖ := by rw [add_comm, sub_add_cancel]
      _ ≤ ‖v x‖ + ‖vn n x - v x‖ := norm_add_le _ _
      _ ≤ C + 1 := add_le_add (hc x hx) hd.le
      _ ≤ max M (C + 1) := le_max_right _ _

private theorem bound_all {K : Set X} (hK : IsCompact K)
    (A : Conn) (An : ℕ → Conn) (hA : ∀ i, ContinuousOn (A i) K)
    (hn : ∀ n i, Continuous (An n i))
    (ht : ∀ i, TendstoUniformlyOn (fun n => An n i) (A i) atTop K) :
    ∃ L : ℝ, (∀ i, ∀ x ∈ K, ‖A i x‖ ≤ L) ∧
      ∀ n i, ∀ x ∈ K, ‖An n i x‖ ≤ L := by
  choose b hb hb' using fun i =>
    bound_one hK (A i) (fun n => An n i) (hA i) (fun n => hn n i) (ht i)
  obtain ⟨L, hL⟩ := Finite.bddAbove_range b
  exact ⟨L, fun i x hx => (hb i x hx).trans (hL (Set.mem_range_self i)),
    fun n i x hx => (hb' i n x hx).trans (hL (Set.mem_range_self i))⟩

private theorem uniform_small {K : Set X} (hK : IsCompact K)
    (v : FieldQ) (vn : ℕ → FieldQ) (hv : ContinuousOn v K)
    (hn : ∀ n, Continuous (vn n)) (ht : TendstoUniformlyOn vn v atTop K) :
    SmallError (volume.restrict K) (fun n x => vn n x - v x) := by
  let ν : Measure X := volume.restrict K
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hc (n : ℕ) : ContinuousOn (fun x => vn n x - v x) K :=
    (hn n).continuousOn.sub hv
  have hm (n : ℕ) : AEStronglyMeasurable (fun x => vn n x - v x) ν :=
    (hc n).aestronglyMeasurable_of_isCompact hK hK.measurableSet
  refine ⟨fun n => ?_, ENNReal.tendsto_nhds_zero.mpr ?_⟩
  · obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hc n)
    exact MemLp.of_bound (hm n) M ((ae_restrict_mem hK.measurableSet).mono hM)
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := constant_radius (ν := ν) ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht δ hδ] with n h
  refine le_trans (eLpNorm_mono_ae_real (hm n) ?_) hd
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  have he := h x hx
  rw [dist_comm, dist_eq_norm] at he
  exact he.le

private theorem product_error (u v a b : Q) :
    (u - a) * v + a * (v - b) = u * v - a * b := by
  rw [sub_mul, mul_sub]
  abel

-- Multiplication on either side is kept in the indicated quaternion order.
private theorem product_small {K : Set X} (hK : IsCompact K)
    (A : Conn) (An : ℕ → Conn) (hA : ∀ i, ContinuousOn (A i) K)
    (hn : ∀ n i, Continuous (An n i)) (L : ℝ)
    (hL : ∀ i, ∀ x ∈ K, ‖A i x‖ ≤ L)
    (hLn : ∀ n i, ∀ x ∈ K, ‖An n i x‖ ≤ L)
    (hs : ∀ i, SmallError (volume.restrict K) (fun n x => An n i x - A i x))
    (i j : Fin 4) :
    SmallError (volume.restrict K) (fun n x => An n i x * An n j x - A i x * A j x) := by
  let e := fun (k : Fin 4) (n : ℕ) (x : X) => An n k x - A k x
  have hm (k n) : AEStronglyMeasurable (e k n) (volume.restrict K) :=
    ((hs k).1 n).aestronglyMeasurable
  have hl : SmallError (volume.restrict K) (fun n x => e i n x * An n j x) := by
    refine dominated_small (hs i) L (fun n =>
      (hm i n).mul (hn n j).aestronglyMeasurable) ?_
    intro n
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    refine (norm_mul_le _ _).trans ?_
    rw [mul_comm L]
    exact mul_le_mul_of_nonneg_left (hLn n j x hx) (norm_nonneg _)
  have hr : SmallError (volume.restrict K) (fun n x => A i x * e j n x) := by
    have ha : AEStronglyMeasurable (A i) (volume.restrict K) :=
      (hA i).aestronglyMeasurable_of_isCompact hK hK.measurableSet
    refine dominated_small (hs j) L (fun n => ha.mul (hm j n)) ?_
    intro n
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hL i x hx) (norm_nonneg _))
  refine transfer (add_small hl hr) (fun n => Eventually.of_forall fun x => ?_)
  exact product_error (An n i x) (An n j x) (A i x) (A j x)

private theorem weight_small {K : Set X} (hK : IsCompact K)
    (u : X → ℝ) (hu : Continuous u) {f : ℕ → FieldQ}
    (hf : SmallError (volume.restrict K) f) :
    SmallError (volume.restrict K) (fun n x => u x • f n x) := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hu.continuousOn
  refine dominated_small hf M (fun n =>
    hu.aestronglyMeasurable.smul (hf.1 n).aestronglyMeasurable) ?_
  intro n
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _)

private theorem curvature_error (A C : Conn) (a : Jet) (i j : Fin 4) (x : X) :
    (d i (C j) x - a i j x) - (d j (C i) x - a j i x) +
      (C i x * C j x - A i x * A j x) - (C j x * C i x - A j x * A i x) =
    curvature (firstJet C) C x i j - curvature a A x i j := by
  dsimp only [curvature, firstJet]
  abel

private theorem curvature_small {ν : Measure X} (A : Conn) (An : ℕ → Conn) (a : Jet)
    (hd : ∀ i j, SmallError ν (fun n x => d i (An n j) x - a i j x))
    (hp : ∀ i j, SmallError ν (fun n x => An n i x * An n j x - A i x * A j x))
    (i j : Fin 4) :
    SmallError ν (fun n x => curvature (firstJet (An n)) (An n) x i j - curvature a A x i j) := by
  have h := sub_small (add_small (sub_small (hd i j) (hd j i)) (hp i j)) (hp j i)
  refine transfer h (fun n => Eventually.of_forall fun x => ?_)
  exact curvature_error A (An n) a i j x

private theorem project_small {K : Set X} (hK : IsCompact K)
    (A : Conn) (An : ℕ → Conn) (a : Jet) (c : Weights)
    (hc : ∀ i j, Continuous (c i j))
    (he : ∀ i j, SmallError (volume.restrict K)
      (fun n x => curvature (firstJet (An n)) (An n) x i j - curvature a A x i j))
    (hz : ∀ᵐ x ∂volume.restrict K, project c a A x = 0) :
    SmallError (volume.restrict K) (fun n => project c (firstJet (An n)) (An n)) := by
  let term := fun (i j : Fin 4) (n : ℕ) (x : X) =>
    c i j x • (curvature (firstJet (An n)) (An n) x i j - curvature a A x i j)
  have ht (i j) : SmallError (volume.restrict K) (term i j) :=
    weight_small hK (c i j) (hc i j) (he i j)
  have hs := sum_small (fun i n x => ∑ j, term i j n x)
    (fun i => sum_small (term i) (ht i))
  refine transfer hs (fun n => ?_)
  filter_upwards [hz] with x hx
  simp only [term, smul_sub, Finset.sum_sub_distrib]
  change project c (firstJet (An n)) (An n) x - project c a A x = _
  rw [hx, sub_zero]

private theorem one_connection {K : Set X} (hK : IsCompact K)
    (A : Conn) (An : ℕ → Conn) (a : Jet) (c : Weights)
    (hA : ∀ i, ContinuousOn (A i) K)
    (hn : ∀ n i, ContDiff ℝ ∞ (An n i))
    (hc : ∀ i j, ContDiff ℝ ∞ (c i j))
    (ht : ∀ i, TendstoUniformlyOn (fun n => An n i) (A i) atTop K)
    (hd : ∀ i j, SmallError (volume.restrict K) (fun n x => d i (An n j) x - a i j x))
    (hz : ∀ᵐ x ∂volume.restrict K, project c a A x = 0) :
    ∃ L : ℝ, (∀ n i, ∀ x ∈ K, ‖An n i x‖ ≤ L) ∧
      (∀ i, SmallError (volume.restrict K) (fun n x => An n i x - A i x)) ∧
      SmallError (volume.restrict K) (fun n => project c (firstJet (An n)) (An n)) := by
  have hn' (n : ℕ) (i : Fin 4) : Continuous (An n i) :=
    (hn n i).continuous
  obtain ⟨L, hL, hLn⟩ := bound_all hK A An hA hn' ht
  have hs (i : Fin 4) :
      SmallError (volume.restrict K) (fun n x => An n i x - A i x) :=
    uniform_small hK (A i) (fun n => An n i) (hA i) (fun n => hn' n i) (ht i)
  have hp (i j : Fin 4) :
      SmallError (volume.restrict K)
        (fun n x => An n i x * An n j x - A i x * A j x) :=
    product_small hK A An hA hn' L hL hLn hs i j
  have he (i j : Fin 4) :
      SmallError (volume.restrict K)
        (fun n x => curvature (firstJet (An n)) (An n) x i j - curvature a A x i j) :=
    curvature_small A An a hd hp i j
  exact ⟨L, hLn, hs,
    project_small hK A An a c (fun i j => (hc i j).continuous) he hz⟩

theorem the_projected_curvature_of_the_smooth_readings_vanishes_on_each_compact_test :
∀ (A B : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (An Bn : ℕ → Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (c : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ)
    (φ : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (U : Set (EuclideanSpace ℝ (Fin 4))),
  IsOpen U → tsupport φ ⊆ U →
  (∀ i, ContinuousOn (A i) U) → (∀ i, ContinuousOn (B i) U) →
  (∀ n i, ContDiff ℝ ∞ (An n i)) → (∀ n i, ContDiff ℝ ∞ (Bn n i)) →
  (∀ i j, ContDiff ℝ ∞ (c i j)) →
  ContDiff ℝ ∞ φ → HasCompactSupport φ →
  let d := fun (i : Fin 4) (v : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) =>
      fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
  let D := fun (C E : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (i : Fin 4) (v : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ) x =>
      d i v x + E i x * v x - v x * C i x
  let ψ := fun (i j : Fin 4) x => c i j x • φ x
  let F := fun (C : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (i j : Fin 4) =>
      d i (C j) x - d j (C i) x + C i x * C j x - C j x * C i x
  let P := fun (C : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ) x =>
    ∑ i, ∑ j, c i j x • F C x i j
  let μ := volume.restrict U
  let ν := volume.restrict (tsupport φ)
  let small := fun (f : ℕ → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ) =>
    (∀ n, MemLp (f n) 2 ν) ∧ Tendsto (fun n => eLpNorm (f n) 2 ν) atTop (𝓝 0)
  ∀ (a b : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
  let J := fun (z : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (C : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (i j : Fin 4) =>
      z i j x - z j i x + C i x * C j x - C j x * C i x
  (∀ i, TendstoUniformlyOn (fun n => An n i) (A i) atTop (tsupport φ)) →
  (∀ i, TendstoUniformlyOn (fun n => Bn n i) (B i) atTop (tsupport φ)) →
  (∀ i j, small (fun n x => d i (An n j) x - a i j x)) →
  (∀ i j, small (fun n x => d i (Bn n j) x - b i j x)) →
  (∀ᵐ x ∂ν, ∑ i, ∑ j, c i j x • J a A x i j = 0) →
  (∀ᵐ x ∂ν, ∑ i, ∑ j, c i j x • J b B x i j = 0) →
  ∀ (w : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (r : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
  MemLp w 2 μ → (∀ i, MemLp (r i) 2 μ) →
  (∀ (i : Fin 4) (v : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
    ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ U →
      (∫ x, ⟪r i x, v x⟫_ℝ ∂μ) + (∫ x, ⟪w x, D A B i v x⟫_ℝ ∂μ) = 0) →
  ∑ i, ∑ j, ((∫ x, ⟪r i x, D A B j (ψ i j) x⟫_ℝ ∂μ) -
    ∫ x, ⟪r j x, D A B i (ψ i j) x⟫_ℝ ∂μ) = 0 := by
  intro A B An Bn c φ U ho hu hA hB ha hb hc hφ hk d D ψ F P μ ν small a b J
    hta htb hda hdb hza hzb w r hw hr hd
  obtain ⟨L, hl, he, hp⟩ := one_connection (K := tsupport φ) hk A An a c
    (fun i => (hA i).mono hu) ha hc hta hda hza
  obtain ⟨M, hm, hf, hq⟩ := one_connection (K := tsupport φ) hk B Bn b c
    (fun i => (hB i).mono hu) hb hc htb hdb hzb
  refine zero_positive_curvature_tests_the_corrected_row_without_differentiating_it
    A B An Bn c φ U ho hu hA hB ha hb hc hφ hk hp hq he hf ?_ w r hw hr hd
  exact ⟨max L M, fun n k x hx =>
    ⟨(hl n k x hx).trans (le_max_left _ _), (hm n k x hx).trans (le_max_right _ _)⟩⟩

private theorem checkedExpected :
  ∀ (A B : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (An Bn : ℕ → Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (c : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ)
    (φ : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (U : Set (EuclideanSpace ℝ (Fin 4))),
  IsOpen U → tsupport φ ⊆ U →
  (∀ i, ContinuousOn (A i) U) → (∀ i, ContinuousOn (B i) U) →
  (∀ n i, ContDiff ℝ ∞ (An n i)) → (∀ n i, ContDiff ℝ ∞ (Bn n i)) →
  (∀ i j, ContDiff ℝ ∞ (c i j)) →
  ContDiff ℝ ∞ φ → HasCompactSupport φ →
  let d := fun (i : Fin 4) (v : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) =>
      fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
  let D := fun (C E : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (i : Fin 4) (v : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ) x =>
      d i v x + E i x * v x - v x * C i x
  let ψ := fun (i j : Fin 4) x => c i j x • φ x
  let F := fun (C : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (i j : Fin 4) =>
      d i (C j) x - d j (C i) x + C i x * C j x - C j x * C i x
  let P := fun (C : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ) x =>
    ∑ i, ∑ j, c i j x • F C x i j
  let μ := volume.restrict U
  let ν := volume.restrict (tsupport φ)
  let small := fun (f : ℕ → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ) =>
    (∀ n, MemLp (f n) 2 ν) ∧ Tendsto (fun n => eLpNorm (f n) 2 ν) atTop (𝓝 0)
  ∀ (a b : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
  let J := fun (z : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (C : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (i j : Fin 4) =>
      z i j x - z j i x + C i x * C j x - C j x * C i x
  (∀ i, TendstoUniformlyOn (fun n => An n i) (A i) atTop (tsupport φ)) →
  (∀ i, TendstoUniformlyOn (fun n => Bn n i) (B i) atTop (tsupport φ)) →
  (∀ i j, small (fun n x => d i (An n j) x - a i j x)) →
  (∀ i j, small (fun n x => d i (Bn n j) x - b i j x)) →
  (∀ᵐ x ∂ν, ∑ i, ∑ j, c i j x • J a A x i j = 0) →
  (∀ᵐ x ∂ν, ∑ i, ∑ j, c i j x • J b B x i j = 0) →
  ∀ (w : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (r : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
  MemLp w 2 μ → (∀ i, MemLp (r i) 2 μ) →
  (∀ (i : Fin 4) (v : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
    ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ U →
      (∫ x, ⟪r i x, v x⟫_ℝ ∂μ) + (∫ x, ⟪w x, D A B i v x⟫_ℝ ∂μ) = 0) →
  ∑ i, ∑ j, ((∫ x, ⟪r i x, D A B j (ψ i j) x⟫_ℝ ∂μ) -
    ∫ x, ⟪r j x, D A B i (ψ i j) x⟫_ℝ ∂μ) = 0 := the_projected_curvature_of_the_smooth_readings_vanishes_on_each_compact_test

end KnotHolonomy.ProofExecution20261113.OriginalTheProjectedCurvatureOfTheSmoothReadingsVanishesOnEachCompactTest
