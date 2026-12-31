import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothRadialCutoffsLoseNoPhysicalEnergyOnTheCodimensionTwoAxis

universe u

private def dyadicRadius (k : ℕ) : ℝ := ((2 : ℝ) ^ k)⁻¹

private def radialStep (k : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition ((2 : ℝ) ^ (k + 1) * t - 1)

private def radialAverage (n : ℕ) (t : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (n + 1), radialStep k t) / ((n : ℝ) + 1)

private theorem transition_smooth : ContDiff ℝ ∞ Real.smoothTransition :=
  Real.smoothTransition.contDiff

private theorem step_smooth (k : ℕ) : ContDiff ℝ ∞ (radialStep k) :=
  transition_smooth.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private theorem average_smooth (n : ℕ) : ContDiff ℝ ∞ (radialAverage n) :=
  (ContDiff.sum (fun k _ => step_smooth k)).div_const _

private theorem step_lower_scale (k : ℕ) :
    (2 : ℝ) ^ (k + 1) * dyadicRadius (k + 1) = 1 := by
  exact mul_inv_cancel₀ (show ((2 : ℝ) ^ (k + 1)) ≠ 0 by positivity)

private theorem step_upper_scale (k : ℕ) :
    (2 : ℝ) ^ (k + 1) * dyadicRadius k = 2 := by
  rw [pow_succ, mul_comm ((2 : ℝ) ^ k) 2, mul_assoc]
  unfold dyadicRadius
  rw [mul_inv_cancel₀ (show ((2 : ℝ) ^ k) ≠ 0 by positivity), mul_one]

private theorem step_lower_arg {k : ℕ} {t : ℝ} (ht : t ≤ dyadicRadius (k + 1)) :
    (2 : ℝ) ^ (k + 1) * t - 1 ≤ 0 := by
  apply sub_nonpos.mpr
  calc
    _ ≤ (2 : ℝ) ^ (k + 1) * dyadicRadius (k + 1) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = 1 := step_lower_scale k

private theorem step_upper_arg {k : ℕ} {t : ℝ} (ht : dyadicRadius k ≤ t) :
    1 ≤ (2 : ℝ) ^ (k + 1) * t - 1 := by
  have h : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) * t := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ (k + 1) * dyadicRadius k := (step_upper_scale k).symm
      _ ≤ (2 : ℝ) ^ (k + 1) * t := mul_le_mul_of_nonneg_left ht (by positivity)
  linarith

private theorem step_deriv (k : ℕ) (t : ℝ) :
    deriv (radialStep k) t =
      deriv Real.smoothTransition ((2 : ℝ) ^ (k + 1) * t - 1) * (2 : ℝ) ^ (k + 1) := by
  have h₁ : HasDerivAt (fun s : ℝ => (2 : ℝ) ^ (k + 1) * s - 1) ((2 : ℝ) ^ (k + 1)) t := by
    simpa using (((hasDerivAt_id t).const_mul ((2 : ℝ) ^ (k + 1))).sub_const 1)
  have h₂ := (transition_smooth.differentiable (by simp)).differentiableAt
    (x := (2 : ℝ) ^ (k + 1) * t - 1)
  exact (h₂.hasDerivAt.comp t h₁).deriv

private theorem transition_deriv_left {t : ℝ} (ht : t ≤ 0) :
    deriv Real.smoothTransition t = 0 := by
  have hd : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
    (transition_smooth.differentiable (by simp)).differentiableAt.hasDerivAt
  have hc : HasDerivWithinAt Real.smoothTransition 0 (Iic t) t :=
    (hasDerivWithinAt_const t (Iic t) (0 : ℝ)).congr_of_mem
      (fun s hs => Real.smoothTransition.zero_of_nonpos (hs.trans ht)) self_mem_Iic
  exact ((hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic t)).symm.trans
    (hc.derivWithin (uniqueDiffWithinAt_Iic t)))

private theorem transition_deriv_right {t : ℝ} (ht : 1 ≤ t) :
    deriv Real.smoothTransition t = 0 := by
  have hd : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
    (transition_smooth.differentiable (by simp)).differentiableAt.hasDerivAt
  have hc : HasDerivWithinAt Real.smoothTransition 0 (Ici t) t :=
    (hasDerivWithinAt_const t (Ici t) (1 : ℝ)).congr_of_mem
      (fun s hs => Real.smoothTransition.one_of_one_le (ht.trans hs)) self_mem_Ici
  exact ((hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici t)).symm.trans
    (hc.derivWithin (uniqueDiffWithinAt_Ici t)))

private theorem step_deriv_shell {k : ℕ} {t : ℝ} (h : deriv (radialStep k) t ≠ 0) :
    dyadicRadius (k + 1) < t ∧ t < dyadicRadius k := by
  constructor
  · contrapose! h
    rw [step_deriv, transition_deriv_left (step_lower_arg h), zero_mul]
  · contrapose! h
    rw [step_deriv, transition_deriv_right (step_upper_arg h), zero_mul]

private theorem step_shell_unique {j k : ℕ} {t : ℝ}
    (hj : deriv (radialStep j) t ≠ 0) (hk : deriv (radialStep k) t ≠ 0) : j = k := by
  have h : ∀ {a b : ℕ}, a < b → deriv (radialStep a) t ≠ 0 →
      deriv (radialStep b) t ≠ 0 → False := by
    intro a b hab ha hb
    have hrad : dyadicRadius b ≤ dyadicRadius (a + 1) :=
      inv_pow_le_inv_pow_of_le (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_of_lt hab)
    exact ((step_deriv_shell hb).2.trans_le hrad).not_gt (step_deriv_shell ha).1
  rcases lt_trichotomy j k with hjk | he | hkj
  · exact (h hjk hj hk).elim
  · exact he
  · exact (h hkj hk hj).elim

private theorem transition_deriv_bounded :
    ∃ M : ℝ, ∀ t : ℝ, ‖deriv Real.smoothTransition t‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    (transition_smooth.continuous_deriv (by simp)).continuousOn
  refine ⟨max M 0, fun t => ?_⟩
  by_cases hl : t ≤ 0
  · rw [transition_deriv_left hl, norm_zero]
    exact le_max_right _ _
  by_cases hr : 1 ≤ t
  · rw [transition_deriv_right hr, norm_zero]
    exact le_max_right _ _
  exact (hM t ⟨(lt_of_not_ge hl).le, (lt_of_not_ge hr).le⟩).trans (le_max_left _ _)

private theorem step_deriv_bound {M : ℝ} (hM : ∀ t : ℝ, ‖deriv Real.smoothTransition t‖ ≤ M)
    (k : ℕ) (t : ℝ) : ‖deriv (radialStep k) t‖ ≤ M * (2 : ℝ) ^ (k + 1) := by
  rw [step_deriv, norm_mul, Real.norm_eq_abs ((2 : ℝ) ^ (k + 1)),
    abs_of_pos (by positivity : 0 < (2 : ℝ) ^ (k + 1))]
  exact mul_le_mul_of_nonneg_right (hM _) (by positivity)

private theorem average_deriv (n : ℕ) (t : ℝ) :
    deriv (radialAverage n) t =
      (∑ k ∈ Finset.range (n + 1), deriv (radialStep k) t) / ((n : ℝ) + 1) := by
  apply HasDerivAt.deriv
  exact (HasDerivAt.fun_sum (fun k _ =>
    ((step_smooth k).differentiable (by simp)).differentiableAt.hasDerivAt)).div_const _

private theorem step_energy_sum (s : Finset ℕ) (t : ℝ) :
    (∑ k ∈ s, deriv (radialStep k) t) ^ 2 = ∑ k ∈ s, (deriv (radialStep k) t) ^ 2 := by
  classical
  by_cases h : ∃ k ∈ s, deriv (radialStep k) t ≠ 0
  · obtain ⟨k, hk, hdk⟩ := h
    have hz (j : ℕ) (_ : j ∈ s) (hjk : j ≠ k) : deriv (radialStep j) t = 0 := by
      by_contra hdj
      exact hjk (step_shell_unique hdj hdk)
    rw [Finset.sum_eq_single_of_mem k hk hz,
      Finset.sum_eq_single_of_mem k hk (fun j hj hjk => by rw [hz j hj hjk, zero_pow (by decide)])]
  · push Not at h
    rw [Finset.sum_eq_zero h, Finset.sum_eq_zero (fun k hk => by rw [h k hk, zero_pow (by decide)]),
      zero_pow (by decide)]

private theorem average_values (n : ℕ) :
    (∀ t : ℝ, 0 ≤ radialAverage n t ∧ radialAverage n t ≤ 1) ∧
    (∃ a : ℝ, 0 < a ∧ ∀ t ≤ a, radialAverage n t = 0) ∧
    (∀ t : ℝ, 1 ≤ t → radialAverage n t = 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcard : (∑ _k ∈ Finset.range (n + 1), (1 : ℝ)) = (n : ℝ) + 1 := by simp
  refine ⟨fun t => ⟨div_nonneg (Finset.sum_nonneg (fun k _ =>
    Real.smoothTransition.nonneg _)) hn.le, ?_⟩, ⟨dyadicRadius (n + 1), by
    unfold dyadicRadius
    positivity, ?_⟩, ?_⟩
  · apply (div_le_iff₀ hn).mpr
    rw [one_mul, ← hcard]
    exact Finset.sum_le_sum (fun k _ => Real.smoothTransition.le_one _)
  · intro t ht
    unfold radialAverage
    rw [Finset.sum_eq_zero, zero_div]
    intro k hk
    have hkn : k + 1 ≤ n + 1 := by have := Finset.mem_range.mp hk; omega
    have hrad : dyadicRadius (n + 1) ≤ dyadicRadius (k + 1) :=
      inv_pow_le_inv_pow_of_le (by norm_num : (1 : ℝ) ≤ 2) hkn
    exact Real.smoothTransition.zero_of_nonpos (step_lower_arg (ht.trans hrad))
  · intro t ht
    have hOne (k : ℕ) : radialStep k t = 1 := by
      have hr : dyadicRadius k ≤ 1 := by
        simpa [dyadicRadius] using
          (inv_pow_le_inv_pow_of_le (by norm_num : (1 : ℝ) ≤ 2) (Nat.zero_le k))
      exact Real.smoothTransition.one_of_one_le (step_upper_arg (hr.trans ht))
    unfold radialAverage
    simp [hOne, hcard, hn.ne']

private theorem average_limit {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => radialAverage n t) atTop (𝓝 1) := by
  have hr : Tendsto dyadicRadius atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  have hStep : ∀ᶠ k : ℕ in atTop, radialStep k t = 1 := by
    filter_upwards [hr.eventually (Iio_mem_nhds ht)] with k hk
    exact Real.smoothTransition.one_of_one_le (step_upper_arg (mem_Iio.mp hk).le)
  obtain ⟨K, hK⟩ := eventually_atTop.mp hStep
  let S : ℝ := ∑ k ∈ Finset.range K, (1 - radialStep k t)
  have hTail : Tendsto (fun n : ℕ => S / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat S).comp (tendsto_add_atTop_nat 1)
  have hLim : Tendsto (fun n : ℕ => 1 - S / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hTail
  apply hLim.congr'
  filter_upwards [eventually_ge_atTop K] with n hn
  have hSum : S = ∑ k ∈ Finset.range (n + 1), (1 - radialStep k t) := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k _ hk
    have hge : K ≤ k := Nat.le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))
    rw [hK k hge, sub_self]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Nat.cast_add, Nat.cast_one] at hSum
  symm
  calc
    radialAverage n t = ((n : ℝ) + 1 - S) / ((n : ℝ) + 1) := by
      unfold radialAverage
      congr 1
      linarith
    _ = 1 - S / ((n : ℝ) + 1) := by
      rw [sub_div, div_self (by positivity : (n : ℝ) + 1 ≠ 0)]

private def stepEnergy (k : ℕ) (t : ℝ) : ENNReal :=
  ENNReal.ofReal ((deriv (radialStep k) t) ^ 2)

private theorem step_energy_measurable (k : ℕ) : Measurable (stepEnergy k) :=
  (((step_smooth k).continuous_deriv (by simp)).measurable.pow_const 2).ennreal_ofReal

private theorem step_energy_bound {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (r : Ω → ℝ) (hr : Measurable r) {C M : ℝ}
    (hM : ∀ t : ℝ, ‖deriv Real.smoothTransition t‖ ≤ M)
    (hTube : ∀ k : ℕ, μ {p | r p ≤ dyadicRadius k} ≤
      ENNReal.ofReal (C * dyadicRadius k ^ 2)) (k : ℕ) :
    (∫⁻ p, stepEnergy k (r p) ∂μ) ≤ ENNReal.ofReal (4 * M ^ 2 * C) := by
  let tube : Set Ω := {p | r p ≤ dyadicRadius k}
  have htube : MeasurableSet tube := measurableSet_le hr measurable_const
  let A : ℝ := M * (2 : ℝ) ^ (k + 1)
  calc
    (∫⁻ p, stepEnergy k (r p) ∂μ) ≤
        ∫⁻ p, tube.indicator (fun _ => ENNReal.ofReal (A ^ 2)) p ∂μ := by
      apply lintegral_mono
      intro p
      by_cases hp : p ∈ tube
      · rw [Set.indicator_of_mem hp]
        apply ENNReal.ofReal_le_ofReal
        have h := step_deriv_bound hM k (r p)
        have hSq := pow_le_pow_left₀ (norm_nonneg _) h 2
        simpa only [stepEnergy, A, Real.norm_eq_abs, sq_abs] using hSq
      · rw [Set.indicator_of_notMem hp]
        have hz : deriv (radialStep k) (r p) = 0 := by
          by_contra hn
          exact hp (step_deriv_shell hn).2.le
        simp [stepEnergy, hz]
    _ = ENNReal.ofReal (A ^ 2) * μ tube := lintegral_indicator_const htube _
    _ ≤ ENNReal.ofReal (A ^ 2) * ENNReal.ofReal (C * dyadicRadius k ^ 2) :=
      by gcongr; exact hTube k
    _ = ENNReal.ofReal (4 * M ^ 2 * C) := by
      rw [← ENNReal.ofReal_mul (sq_nonneg A)]
      congr 1
      have hs := step_upper_scale k
      change (M * (2 : ℝ) ^ (k + 1)) ^ 2 * (C * dyadicRadius k ^ 2) = _
      rw [show (M * (2 : ℝ) ^ (k + 1)) ^ 2 * (C * dyadicRadius k ^ 2) =
          M ^ 2 * C * (((2 : ℝ) ^ (k + 1)) * dyadicRadius k) ^ 2 by ring, hs]
      ring

private theorem average_energy_bound {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (r : Ω → ℝ) (hr : Measurable r) {H : ℝ}
    (hH : ∀ k, (∫⁻ p, stepEnergy k (r p) ∂μ) ≤ ENNReal.ofReal H) (n : ℕ) :
    (∫⁻ p, ENNReal.ofReal ((deriv (radialAverage n) (r p)) ^ 2) ∂μ) ≤
      ENNReal.ofReal (H / ((n : ℝ) + 1)) := by
  let s := Finset.range (n + 1)
  let N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by dsimp [N]; positivity
  have hPoint (p : Ω) : ENNReal.ofReal ((deriv (radialAverage n) (r p)) ^ 2)
      = (ENNReal.ofReal (N ^ 2))⁻¹ * ∑ k ∈ s, stepEnergy k (r p) := by
    rw [average_deriv, div_pow, step_energy_sum]
    change ENNReal.ofReal ((∑ k ∈ s, (deriv (radialStep k) (r p)) ^ 2) / N ^ 2) = _
    rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos hN), ENNReal.div_eq_inv_mul]
    congr 1
    exact ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)
  have hSum : Measurable (fun p : Ω => ∑ k ∈ s, stepEnergy k (r p)) :=
    Finset.measurable_fun_sum _ (fun k _ => (step_energy_measurable k).comp hr)
  simp_rw [hPoint]
  rw [lintegral_const_mul _ hSum,
    lintegral_finsetSum (μ := μ) s (f := fun k p => stepEnergy k (r p))
      (fun k _ => (step_energy_measurable k).comp hr)]
  calc
    _ ≤ (ENNReal.ofReal (N ^ 2))⁻¹ * ∑ _k ∈ s, ENNReal.ofReal H :=
      by gcongr with k hk; exact hH k
    _ = ENNReal.ofReal (H / N) := by
      have hc : (s.card : ℝ) = N := by simp [s, N]
      rw [Finset.sum_const, ← ENNReal.ofReal_nsmul, nsmul_eq_mul, hc, ← ENNReal.div_eq_inv_mul,
        ← ENNReal.ofReal_div_of_pos (sq_pos_of_pos hN)]
      congr 1
      field_simp [hN.ne']

private theorem energy_enorm (a : ℝ) : ‖a‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (a ^ 2) := by
  calc
    _ = ‖a‖ₑ ^ (2 : ℕ) := by simpa only [Nat.cast_two] using ENNReal.rpow_natCast ‖a‖ₑ 2
    _ = _ := by rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg a), Real.norm_eq_abs, sq_abs]

theorem one_smooth_sequence_of_radial_cutoffs_has_vanishing_l_two_derivative_for_the_actual_quadratic_tube_bound :
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) (r : Ω → ℝ) (C : ℝ),
    Measurable r → (∀ᵐ p ∂μ, 0 < r p) → 0 ≤ C →
    (∀ k : ℕ, μ {p | r p ≤ ((2:ℝ)^k)⁻¹} ≤
      ENNReal.ofReal (C * (((2:ℝ)^k)⁻¹)^2)) →
    ∃ ψ : ℕ → ℝ → ℝ,
      (∀ n, let f := ψ n
            ContDiff ℝ ∞ f ∧ (∀ t, 0 ≤ f t ∧ f t ≤ 1) ∧
        (∃ a : ℝ, 0 < a ∧ ∀ t ≤ a, f t = 0) ∧ (∀ t, 1 ≤ t → f t = 1)) ∧
      (∀ t, 0 < t → Tendsto (fun n => ψ n t) atTop (𝓝 1)) ∧
      (∀ n, MemLp (fun p => deriv (ψ n) (r p)) 2 μ) ∧
      Tendsto (fun n => eLpNorm (fun p => deriv (ψ n) (r p)) 2 μ) atTop (𝓝 0) := by
  intro Ω _ μ r C hr _ _ hTube
  obtain ⟨M, hM⟩ := transition_deriv_bounded
  let H : ℝ := 4 * M ^ 2 * C
  have hStep (k : ℕ) : (∫⁻ p, stepEnergy k (r p) ∂μ) ≤ ENNReal.ofReal H :=
    step_energy_bound μ r hr hM hTube k
  have hMeas (n : ℕ) : AEStronglyMeasurable (fun p => deriv (radialAverage n) (r p)) μ :=
    (((average_smooth n).continuous_deriv (by simp)).measurable.comp hr).aestronglyMeasurable
  let energy := fun n => ∫⁻ p, ENNReal.ofReal ((deriv (radialAverage n) (r p)) ^ 2) ∂μ
  have hBound (n : ℕ) : energy n ≤ ENNReal.ofReal (H / ((n : ℝ) + 1)) :=
    average_energy_bound μ r hr hStep n
  have hNorm (n : ℕ) : eLpNorm (fun p => deriv (radialAverage n) (r p)) 2 μ =
      (energy n) ^ (1 / 2 : ℝ) := by
    have h := eLpNorm_eq_lintegral_rpow_enorm_toReal (p := (2 : ENNReal))
      (by norm_num) (by norm_num) (hMeas n)
    simpa only [ENNReal.toReal_ofNat, energy_enorm, energy] using h
  refine ⟨radialAverage, fun n => ⟨average_smooth n, (average_values n).1,
      (average_values n).2.1, (average_values n).2.2⟩, fun _ ht => average_limit ht, ?_, ?_⟩
  · intro n
    change eLpNorm (fun p => deriv (radialAverage n) (r p)) 2 μ < ⊤
    rw [hNorm]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      ((hBound n).trans_lt ENNReal.ofReal_lt_top).ne
  · have hReal : Tendsto (fun n : ℕ => H / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_const_div_atTop_nhds_zero_nat H).comp (tendsto_add_atTop_nat 1)
    have hENN : Tendsto (fun n : ℕ => ENNReal.ofReal (H / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hReal
    have hEnergy : Tendsto energy atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hENN
        (fun _ => bot_le) hBound
    have hRoot := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).continuousAt.tendsto.comp hEnergy
    simpa only [Function.comp_def, ← hNorm, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using hRoot

end KnotHolonomy.ProofExecution20261113.OriginalSmoothRadialCutoffsLoseNoPhysicalEnergyOnTheCodimensionTwoAxis
