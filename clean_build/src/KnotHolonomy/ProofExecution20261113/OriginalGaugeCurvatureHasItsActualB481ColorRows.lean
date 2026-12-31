import KnotHolonomy.ProofExecution20261113.OriginalGaugeCarriesItsActualSelfDualForcing

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1800000

namespace KnotHolonomy.ProofExecution20261113.OriginalGaugeCurvatureHasItsActualB481ColorRows

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball Sphere μ MetricField)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (FieldJet)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket curvatureRow actualAd)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (Gram PairValues nativePairRead positiveProjectedPair firstPairs)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalGaugeCarriesItsActualSelfDualForcing (conjugateForcing)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open FourCoordinatePhysicalHodgeCoefficients (physicalHodgeCoefficient)

def bracketColorConstant {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (c d e : Fin m) : ℝ := colorRead b c (bracket (b d) (b e))

def originalPairCurvatureColor {m : ℕ} (κ : Fin m → Fin m → Fin m → ℝ)
    (u : Fin m → Fin 4 → E4 → ℝ) (J : Fin m → Fin 4 → Fin 4 → E4 → ℝ)
    (c : Fin m) (p : Fin 6) (x : E4) : ℝ :=
  J c (pairFirst p) (pairSecond p) x - J c (pairSecond p) (pairFirst p) x +
    ∑ d : Fin m, ∑ e : Fin m, κ c d e * u d (pairFirst p) x * u e (pairSecond p) x

def originalUnmultipliedPositiveColor {m : ℕ} (g : Gram)
    (F : Fin m → Fin 6 → ℝ) (c : Fin m) (p : Fin 6) : ℝ :=
  (1 / 2 : ℝ) * (F c p + ∑ k : Fin 6, physicalHodgeCoefficient g p k * F c k)

def ExpectedActualBracketColorIsItsOriginalFullExpansion : Prop :=
  ∀ (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V) (v w : V) (c : Fin m),
    colorRead b c (bracket v w) =
      ∑ d : Fin m, ∑ e : Fin m, bracketColorConstant b c d e * colorRead b d v * colorRead b e w

def ExpectedActualPairCurvatureColorKeepsTheOriginalOrder : Prop :=
  ∀ (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V)
    (a : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V),
    let u := fun c i x => colorRead b c (a i x)
    let j := fun c i k x => colorRead b c (J i k x)
    ∀ c p x,
      originalPairCurvatureColor (bracketColorConstant b) u j c p x =
        colorRead b c (nativePairRead (curvatureRow (fun i => a i x) (fun i k => J i k x)) p)

def ExpectedActualNativeSelfdualColorKeepsItsOriginalHalf : Prop :=
  ∀ (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V) (g : Gram) (F : PairValues) (c : Fin m) (p : Fin 6),
    originalUnmultipliedPositiveColor g (fun d k => colorRead b d (F k)) c p =
      colorRead b c (positiveProjectedPair g F p)

def ExpectedActualScaledColorNormsControlTheirOriginalAdjointValue : Prop :=
  ∀ (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V) (dV : Measure E4)
    (ξ : E4 → PairValues) (R : ℝ), 0 ≤ R →
    (∀ c p, MemLp (fun x => colorRead b c (ξ x p)) ⊤ dV) →
    (∀ c p, ∀ᵐ x ∂dV, ‖colorRead b c (ξ x p)‖ ≤ R) →
    ∀ p, MemLp (fun x => ξ x p) ⊤ dV ∧ eLpNorm (fun x => ξ x p) ⊤ dV ≤ ENNReal.ofReal ((m : ℝ) * R)

def ExpectedActualSameGaugeForcingReadsTheUnmultipliedColorRows : Prop :=
  ∀ (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V)
    (g G : MetricField) (d : E4 → ℝ) (n : Sphere → Fin 4 → ℝ)
    (F : Fin 4 → Fin 4 → E4 → V) (a : FieldJet 2)
    (U : E4 → SU2) (ξ : E4 → PairValues) (s M : ℝ),
    physicalCoefficientRows g d G n → Measurable U → 0 ≤ M →
    let dV := physicalVolume Ball d
    (∀ c p, MemLp (fun x => colorRead b c (ξ x p)) ⊤ dV) →
    (∀ c p, ∀ᵐ x ∂dV, ‖colorRead b c (ξ x p)‖ ≤ s ^ 2 * M) →
    (∀ᵐ x ∂dV, ∀ p, positiveProjectedPair (g x) (nativePairRead (fun i j => F i j x)) p = ξ x p) →
    (∀ᵐ x ∂μ, ∀ i j, curvatureRow (fun i => (a i).1 x) (fun j i => (a i).2 j x) i j =
      actualAd (U x) (F i j x)) →
    let u := fun c i x => colorRead b c ((a i).1 x)
    let J := fun c j i x => colorRead b c ((a i).2 j x)
    let ζ := fun c p x => colorRead b c (conjugateForcing (U x) (ξ x) p)
    let f := originalPairCurvatureColor (bracketColorConstant b) u J
    (∀ c p, MemLp (ζ c p) ⊤ μ ∧ MemLp (ζ c p) ⊤ dV) ∧
    (∀ c p, ∀ᵐ x ∂μ, ‖ζ c p x‖ ≤ s ^ 2 * ((m : ℝ) * M)) ∧
    (∀ᵐ x ∂μ, ∀ c p,
      originalUnmultipliedPositiveColor (g x) (fun d q => f d q x) c p = ζ c p x) ∧
    (∀ᵐ x ∂dV, ∀ c p,
      originalUnmultipliedPositiveColor (g x) (fun d q => f d q x) c p = ζ c p x)


set_option Elab.async false
set_option maxRecDepth 4096

open OriginalCoulombGraphKeepsItsActualPhysicalColorJets
  (the_same_actual_color_reads_preserve_the_original_adjoint_values)
open OriginalGaugeCarriesItsActualSelfDualForcing
  (the_same_actual_coulomb_gauge_carries_its_physical_selfdual_forcing)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (ClosedBall)
open OriginalPhysicalCoulombHasItsSameLocalW16
  (the_same_physical_density_preserves_the_actual_weak_jet)

private theorem bracket_in_original_basis {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (v w : V) :
    bracket v w = ∑ d : Fin m, ∑ e : Fin m,
      (colorRead b d v * colorRead b e w) • bracket (b d) (b e) := by
  have hReassemble := (the_same_actual_color_reads_preserve_the_original_adjoint_values m b).2.1
  calc
    bracket v w = ∑ d : Fin m, colorRead b d v • bracket (b d) w := by
      change bracket.flip w v = _
      conv_lhs => rw [← hReassemble v, map_sum]
      simp only [map_smul, ContinuousLinearMap.flip_apply]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      conv_lhs => rw [← hReassemble w, map_sum]
      simp only [map_smul, Finset.smul_sum, smul_smul]

theorem the_actual_bracket_color_is_its_original_full_expansion :
    ExpectedActualBracketColorIsItsOriginalFullExpansion := by
  intro m b v w c
  rw [bracket_in_original_basis b]
  simp only [map_sum, map_smul, smul_eq_mul, bracketColorConstant]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
  ring

theorem the_actual_pair_curvature_color_keeps_the_original_order :
    ExpectedActualPairCurvatureColorKeepsTheOriginalOrder := by
  intro m b a J u j c p x
  simp only [originalPairCurvatureColor, nativePairRead, curvatureRow, map_add, map_sub]
  rw [the_actual_bracket_color_is_its_original_full_expansion m b]

theorem the_actual_native_selfdual_color_keeps_its_original_half :
    ExpectedActualNativeSelfdualColorKeepsItsOriginalHalf := by
  intro m b g F c p
  simp only [originalUnmultipliedPositiveColor, positiveProjectedPair, map_smul,
    map_add, map_sum, smul_eq_mul]

private theorem reassembled_pair_is_aestronglyMeasurable
    (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V) (dV : Measure E4)
    (v : E4 → V) (h : ∀ c, MemLp (fun x => colorRead b c (v x)) ⊤ dV) :
    AEStronglyMeasurable v dV := by
  have hTerm (c : Fin m) : AEStronglyMeasurable (fun x => colorRead b c (v x) • b c) dV := by
    have hSmul : Continuous (fun t : ℝ => t • b c) := continuous_id.smul continuous_const
    exact hSmul.comp_aestronglyMeasurable (h c).aestronglyMeasurable
  have hSum : AEStronglyMeasurable (fun x => ∑ c : Fin m, colorRead b c (v x) • b c) dV :=
    Finset.univ.aestronglyMeasurable_fun_sum (fun c _ => hTerm c)
  have hReassemble := (the_same_actual_color_reads_preserve_the_original_adjoint_values m b).2.1
  exact hSum.congr (Eventually.of_forall fun x => hReassemble (v x))

private theorem norm_le_sum_original_colors (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V)
    (A : V) : ‖A‖ ≤ ∑ c : Fin m, ‖colorRead b c A‖ := by
  have hReassemble := (the_same_actual_color_reads_preserve_the_original_adjoint_values m b).2.1
  calc
    ‖A‖ = ‖∑ c : Fin m, colorRead b c A • b c‖ := by rw [hReassemble]
    _ ≤ ∑ c : Fin m, ‖colorRead b c A • b c‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_smul, b.norm_eq_one, mul_one]

theorem the_actual_scaled_color_norms_control_their_original_adjoint_value :
    ExpectedActualScaledColorNormsControlTheirOriginalAdjointValue := by
  intro m b dV ξ R _hR hMem hBound p
  have hMeas : AEStronglyMeasurable (fun x => ξ x p) dV :=
    reassembled_pair_is_aestronglyMeasurable m b dV (fun x => ξ x p) (fun c => hMem c p)
  have hAll : ∀ᵐ x ∂dV, ∀ c : Fin m, ‖colorRead b c (ξ x p)‖ ≤ R :=
    Filter.eventually_all.mpr (fun c => hBound c p)
  have hPointwise : ∀ᵐ x ∂dV, ‖ξ x p‖ ≤ (m : ℝ) * R := by
    filter_upwards [hAll] with x hx
    calc
      ‖ξ x p‖ ≤ ∑ c : Fin m, ‖colorRead b c (ξ x p)‖ :=
        norm_le_sum_original_colors m b (ξ x p)
      _ ≤ ∑ _c : Fin m, R := Finset.sum_le_sum (fun c _ => hx c)
      _ = (m : ℝ) * R := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨memLp_top_of_bound hMeas _ hPointwise, ?_⟩
  rw [eLpNorm_exponent_top hMeas]
  exact eLpNormEssSup_le_of_ae_bound hPointwise

private theorem native_volume_ac (g G : MetricField) (d : E4 → ℝ)
    (n : Sphere → Fin 4 → ℝ) (hRows : physicalCoefficientRows g d G n) :
    μ ≪ physicalVolume Ball d := by
  have hCompact : IsCompact ClosedBall := isCompact_closedBall (0 : E4) 1
  have hNonempty : ClosedBall.Nonempty := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
  obtain ⟨xmin, hxmin, hmin⟩ := hCompact.exists_isMinOn hNonempty hRows.1.continuous.continuousOn
  obtain ⟨xmax, _, hmax⟩ := hCompact.exists_isMaxOn hNonempty hRows.1.continuous.continuousOn
  have hBounds (x : E4) (hx : x ∈ Ball) : d xmin ≤ d x ∧ d x ≤ d xmax :=
    ⟨isMinOn_iff.mp hmin x (Metric.ball_subset_closedBall hx),
      isMaxOn_iff.mp hmax x (Metric.ball_subset_closedBall hx)⟩
  exact (the_same_physical_density_preserves_the_actual_weak_jet Ball d (d xmin) (d xmax)
    Metric.isOpen_ball hRows.1.contDiffOn (hRows.2.2.1 xmin hxmin).1 hBounds).2.1

private theorem color_norm_le_adjoint_norm (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V)
    (c : Fin m) (A : V) : ‖colorRead b c A‖ ≤ ‖A‖ := by
  have hOp := (the_same_actual_color_reads_preserve_the_original_adjoint_values m b).1 c
  calc
    ‖colorRead b c A‖ ≤ ‖colorRead b c‖ * ‖A‖ := ContinuousLinearMap.le_opNorm (colorRead b c) A
    _ ≤ 1 * ‖A‖ := mul_le_mul_of_nonneg_right hOp (norm_nonneg A)
    _ = ‖A‖ := one_mul _

private theorem ae_bound_from_top_norm (dV : Measure E4) (v : E4 → V) (R : ℝ)
    (hR : 0 ≤ R) (hMem : MemLp v ⊤ dV) (hBound : eLpNorm v ⊤ dV ≤ ENNReal.ofReal R) :
    ∀ᵐ x ∂dV, ‖v x‖ ≤ R := by
  rw [eLpNorm_exponent_top hMem.aestronglyMeasurable] at hBound
  filter_upwards [ae_le_eLpNormEssSup (μ := dV) (f := v)] with x hx
  exact (ENNReal.ofReal_le_ofReal_iff hR).mp
    (by simpa only [ofReal_norm] using hx.trans hBound)

theorem the_same_actual_gauge_forcing_reads_its_unmultiplied_color_rows :
    ExpectedActualSameGaugeForcingReadsTheUnmultipliedColorRows := by
  intro m b g G d n F a U ξ s M hRows hU hM dV hMem hBound hProjection hCurvature u J ζ f
  let R : ℝ := s ^ 2 * ((m : ℝ) * M)
  have hR : 0 ≤ R := mul_nonneg (sq_nonneg s) (mul_nonneg (Nat.cast_nonneg m) hM)
  have hScale : (m : ℝ) * (s ^ 2 * M) = R := mul_left_comm _ _ _
  have hOriginal := the_actual_scaled_color_norms_control_their_original_adjoint_value
    m b dV ξ (s ^ 2 * M) (mul_nonneg (sq_nonneg s) hM) hMem hBound
  rw [hScale] at hOriginal
  let ξU : E4 → PairValues := fun x => conjugateForcing (U x) (ξ x)
  let aV : Fin 4 → E4 → V := fun i x => (a i).1 x
  let JV : Fin 4 → Fin 4 → E4 → V := fun j i x => (a i).2 j x
  let fC : E4 → PairValues := fun x => nativePairRead
    (curvatureRow (fun i => aV i x) (fun j i => JV j i x))
  obtain ⟨hProjectedμ, hProjectedPhysical, hGauged, _⟩ :=
    the_same_actual_coulomb_gauge_carries_its_physical_selfdual_forcing g G d n F a U ξ R
      hRows hU hR hOriginal hProjection hCurvature
  have hLebesgue : μ ≪ dV := native_volume_ac g G d n hRows
  have hGaugedBound (p : Fin 6) : ∀ᵐ x ∂dV, ‖ξU x p‖ ≤ R :=
    ae_bound_from_top_norm dV (fun x => ξU x p) R hR (hGauged p).1
      ((hGauged p).2.trans_le (hOriginal p).2)
  have hScalarBound (c : Fin m) (p : Fin 6) : ∀ᵐ x ∂dV, ‖ζ c p x‖ ≤ R :=
    (hGaugedBound p).mono fun x hx => (color_norm_le_adjoint_norm m b c (ξU x p)).trans hx
  have hColorMeas (c : Fin m) (p : Fin 6) : AEStronglyMeasurable (ζ c p) dV :=
    (colorRead b c).continuous.comp_aestronglyMeasurable (hGauged p).1.aestronglyMeasurable
  have hRead (ν : Measure E4)
      (h : ∀ᵐ x ∂ν, ∀ p, positiveProjectedPair (g x) (fC x) p = ξU x p) :
      ∀ᵐ x ∂ν, ∀ c p,
        originalUnmultipliedPositiveColor (g x) (fun d q => f d q x) c p = ζ c p x := by
    filter_upwards [h] with x hx
    have hPair : (fun d q => f d q x) = fun d q => colorRead b d (fC x q) := by
      funext e q
      exact the_actual_pair_curvature_color_keeps_the_original_order m b aV JV e q x
    intro c p
    rw [hPair, the_actual_native_selfdual_color_keeps_its_original_half m b, hx p]
  refine ⟨?_, fun c p => hLebesgue.ae_le (hScalarBound c p),
    hRead μ hProjectedμ, hRead dV hProjectedPhysical⟩
  intro c p
  exact ⟨memLp_top_of_bound ((hColorMeas c p).mono_ac hLebesgue) R (hLebesgue.ae_le (hScalarBound c p)),
    memLp_top_of_bound (hColorMeas c p) R (hScalarBound c p)⟩
end KnotHolonomy.ProofExecution20261113.OriginalGaugeCurvatureHasItsActualB481ColorRows
