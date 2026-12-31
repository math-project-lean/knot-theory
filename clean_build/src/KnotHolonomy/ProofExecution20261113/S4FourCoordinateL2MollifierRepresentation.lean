import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace KnotHolonomy.ProofExecution20261113.S4FourCoordinateL2MollifierRepresentation

open Set Function Filter MeasureTheory
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped ContDiff MeasureTheory ENNReal Pointwise Convolution InnerProductSpace

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B266:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_440d02e40cdc_B266_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B266" then
    IO.FS.withFile "B266_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Coords := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev μ := (volume : Measure E4)
private abbrev L2Coords := Lp Coords 2 μ

private def dilatedKernel (k : E4 → ℝ) (ε : ℝ) (y : E4) : ℝ :=
  k (ε⁻¹ • y)

private theorem support_dilatedKernel (k : E4 → ℝ) (ε : ℝ)
    (hk : tsupport k ⊆ Metric.closedBall (0 : E4) 1) (hε : 0 < ε) :
    tsupport (dilatedKernel k ε) ⊆ Metric.closedBall (0 : E4) ε := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro y hy
  have hz : ε⁻¹ • y ∈ support k := hy
  have hzBall := hk (subset_closure hz)
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hε.le)] at hzBall
  rw [Metric.mem_closedBall, dist_zero_right]
  calc
    ‖y‖ = ε * (ε⁻¹ * ‖y‖) := by rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hzBall hε.le
    _ = ε := mul_one _

private theorem scaled_convolution (k : E4 → ℝ) (hk : ContDiff ℝ ∞ k)
    (hkBall : tsupport k ⊆ Metric.closedBall (0 : E4) 1)
    (K : Set E4) (u : E4 → Coords) (hu : MemLp u 2 μ)
    (hK : IsCompact K) (huK : support u ⊆ K) (ε : ℝ) (hε : 0 < ε) :
    let m := fun x : E4 => ∫ z : E4, k z • u (x - ε • z) ∂μ;
    ContDiff ℝ ∞ m ∧ HasCompactSupport m ∧
      tsupport m ⊆ K + Metric.closedBall (0 : E4) ε ∧
      ∀ x : E4, Integrable (fun z : E4 => k z • u (x - ε • z)) μ := by
  let q := dilatedKernel k ε
  let D : ℝ := ε ^ Module.finrank ℝ E4
  let g := fun y : E4 => D⁻¹ * q y
  let L : ℝ →L[ℝ] Coords →L[ℝ] Coords := ContinuousLinearMap.lsmul ℝ ℝ
  let m := fun x : E4 => ∫ z : E4, k z • u (x - ε • z) ∂μ
  haveI : μ.IsNegInvariant := ⟨by
    change Measure.map (fun x : E4 => -x) μ = μ
    simpa only [neg_one_smul, abs_inv, abs_neg_one_pow, inv_one, ENNReal.ofReal_one, one_smul]
      using Measure.map_addHaar_smul μ (r := (-1 : ℝ)) (by norm_num)⟩
  have hqBall : tsupport q ⊆ Metric.closedBall (0 : E4) ε :=
    support_dilatedKernel k ε hkBall hε
  have hqCompact : HasCompactSupport q :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hqBall
  have hqSmooth : ContDiff ℝ ∞ q :=
    hk.comp (ContDiff.const_smul ε⁻¹ contDiff_id)
  have hgSmooth : ContDiff ℝ ∞ g := contDiff_const.mul hqSmooth
  have hgBall : support g ⊆ Metric.closedBall (0 : E4) ε := by
    intro y hy
    apply hqBall
    apply subset_closure
    by_contra hz
    have hz0 : q y = 0 := notMem_support.mp hz
    exact hy (by simp only [g, hz0, mul_zero])
  have hgCompact : HasCompactSupport g :=
    (isCompact_closedBall _ _).closure_of_subset hgBall
  have huLoc : LocallyIntegrable u μ := hu.locallyIntegrable (by norm_num)
  have hm : m = g ⋆[L, μ] u := by
    funext x
    have hScale := Measure.integral_comp_inv_smul_of_nonneg μ
      (fun z : E4 => k z • u (x - ε • z)) (R := ε) hε.le
    have hChange :
        (∫ y : E4, q y • u (x - y) ∂μ) = D • m x := by
      simpa only [q, dilatedKernel, smul_smul, mul_inv_cancel₀ hε.ne', one_smul, D, m]
        using hScale
    symm
    rw [convolution_def]
    change (∫ y : E4, (D⁻¹ * q y) • u (x - y) ∂μ) = m x
    calc
      (∫ y : E4, (D⁻¹ * q y) • u (x - y) ∂μ) =
          D⁻¹ • ∫ y : E4, q y • u (x - y) ∂μ := by
        rw [← integral_smul D⁻¹ (fun y : E4 => q y • u (x - y))]
        apply integral_congr_ae
        exact Eventually.of_forall fun y => mul_smul D⁻¹ (q y) (u (x - y))
      _ = D⁻¹ • (D • m x) := congrArg (fun c : Coords => D⁻¹ • c) hChange
      _ = m x := by
        have hD : D ≠ 0 := pow_ne_zero _ hε.ne'
        rw [← mul_smul, inv_mul_cancel₀ hD, one_smul]
  have hmBall : tsupport m ⊆ K + Metric.closedBall (0 : E4) ε := by
    rw [hm]
    refine closure_minimal ?_ (hK.add (isCompact_closedBall _ _)).isClosed
    have h := support_convolution_subset (μ := μ) (f := g) (g := u) L
    exact h.trans (by simpa only [add_comm] using Set.add_subset_add hgBall huK)
  refine ⟨?_, (hK.add (isCompact_closedBall _ _)).of_isClosed_subset isClosed_closure hmBall,
    hmBall, ?_⟩
  · change ContDiff ℝ ∞ m
    rw [hm]
    exact hgCompact.contDiff_convolution_left L hgSmooth huLoc
  · intro x
    have hqInt : Integrable (fun y : E4 => q y • u (x - y)) μ :=
      hqCompact.convolutionExists_left L hqSmooth.continuous huLoc x
    simpa only [q, dilatedKernel, smul_smul, inv_mul_cancel₀ hε.ne', one_smul] using
      hqInt.comp_smul hε.ne'

run_cmd recordBoundary "SCALED_CONVOLUTION_SMOOTH_SUPPORT_END"

private theorem integrable_weighted_inner (k : E4 → ℝ) (hk : Continuous k)
    (hkInt : Integrable k μ) (u : E4 → Coords) (hu : MemLp u 2 μ)
    (ε : ℝ) (v : L2Coords) :
    Integrable (Function.uncurry
      (fun z x : E4 => k z • inner ℂ (v x) (u (x - ε • z)))) (μ.prod μ) := by
  let F (z x : E4) : ℂ := k z • inner ℂ (v x) (u (x - ε • z))
  have translate (z : E4) : MeasurePreserving (fun x : E4 => x - ε • z) μ μ :=
    measurePreserving_sub_right μ (ε • z)
  have hShear : Measure.QuasiMeasurePreserving (fun p : E4 × E4 => p.2 - ε • p.1) (μ.prod μ) μ :=
    QuasiMeasurePreserving.prod_of_right (by fun_prop)
      (Eventually.of_forall fun z => (translate z).quasiMeasurePreserving)
  have hMeas : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) := by
    exact (hk.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).smul
      (((Lp.aestronglyMeasurable v).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).inner
        (hu.aestronglyMeasurable.comp_quasiMeasurePreserving hShear))
  have hvSq : Integrable (fun x : E4 => ‖v x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).1 (Lp.memLp v)
  have huSq : Integrable (fun x : E4 => ‖u x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
  have hTranslatedSq (z : E4) : Integrable (fun x : E4 => ‖u (x - ε • z)‖ ^ 2) μ :=
    (translate z).integrable_comp_of_integrable huSq
  let bound (z x : E4) := ‖k z‖ * (‖v x‖ ^ 2 + ‖u (x - ε • z)‖ ^ 2)
  have hBound (z : E4) : Integrable (bound z) μ :=
    (hvSq.add (hTranslatedSq z)).const_mul ‖k z‖
  have hLe (z x : E4) : ‖F z x‖ ≤ bound z x := by
    change ‖k z • inner ℂ (v x) (u (x - ε • z))‖ ≤
      ‖k z‖ * (‖v x‖ ^ 2 + ‖u (x - ε • z)‖ ^ 2)
    rw [norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (norm_inner_le_norm _ _).trans ?_
    nlinarith [sq_nonneg (‖v x‖ - ‖u (x - ε • z)‖),
      mul_nonneg (norm_nonneg (v x)) (norm_nonneg (u (x - ε • z)))]
  have hSlice (z : E4) : Integrable (F z) μ := by
    apply (hBound z).mono' _ (Eventually.of_forall (hLe z))
    have hkz : AEStronglyMeasurable (fun _ : E4 => k z) μ := aestronglyMeasurable_const
    have hShift : AEStronglyMeasurable (fun x : E4 => u (x - ε • z)) μ :=
      hu.aestronglyMeasurable.comp_quasiMeasurePreserving (translate z).quasiMeasurePreserving
    have hInner : AEStronglyMeasurable (fun x : E4 => inner ℂ (v x) (u (x - ε • z))) μ :=
      (Lp.aestronglyMeasurable v).inner hShift
    exact hkz.smul hInner
  let mass := (∫ x : E4, ‖v x‖ ^ 2 ∂μ) + (∫ x : E4, ‖u x‖ ^ 2 ∂μ)
  have hBoundIntegral (z : E4) : ∫ x : E4, bound z x ∂μ = ‖k z‖ * mass := by
    simp only [bound, mass, integral_const_mul, integral_add hvSq (hTranslatedSq z)]
    rw [integral_sub_right_eq_self (fun x : E4 => ‖u x‖ ^ 2) (ε • z)]
  apply (integrable_prod_iff hMeas).2
  refine ⟨Eventually.of_forall hSlice, ?_⟩
  apply (hkInt.norm.mul_const mass).mono' hMeas.norm.integral_prod_right'
  refine Eventually.of_forall fun z => ?_
  change ‖∫ x : E4, ‖F z x‖ ∂μ‖ ≤ ‖k z‖ * mass
  have hNonneg : 0 ≤ ∫ x : E4, ‖F z x‖ ∂μ := integral_nonneg fun x => norm_nonneg (F z x)
  rw [Real.norm_of_nonneg hNonneg, ← hBoundIntegral z]
  exact integral_mono (hSlice z).norm (hBound z) (hLe z)

run_cmd recordBoundary "PAIRING_JOINT_INTEGRABILITY_END"

private theorem average_eq_toLp (k : E4 → ℝ) (hk : Continuous k) (hkCompact : HasCompactSupport k)
    (T : E4 → L2Coords →ₗᵢ[ℝ] L2Coords)
    (hT : ∀ (z : E4) (v : L2Coords), (fun x : E4 => (T z v) x) =ᵐ[μ]
      fun x : E4 => v (x - z))
    (hTCont : ∀ v : L2Coords, Continuous (fun z : E4 => T z v))
    (u : E4 → Coords) (hu : MemLp u 2 μ) (ε : ℝ)
    (hPoint : ∀ x : E4, Integrable (fun z : E4 => k z • u (x - ε • z)) μ)
    (hm : MemLp (fun x : E4 => ∫ z : E4, k z • u (x - ε • z) ∂μ) 2 μ) :
    hm.toLp _ = ∫ z : E4, k z • T (ε • z) (hu.toLp u) ∂μ := by
  let m := fun x : E4 => ∫ z : E4, k z • u (x - ε • z) ∂μ
  let w (z : E4) := T (ε • z) (hu.toLp u)
  let avg (z : E4) := k z • w z
  have hDilation : Continuous (fun z : E4 => ε • z) := continuous_id.const_smul ε
  have hAvgCont : Continuous avg :=
    hk.smul ((hTCont (hu.toLp u)).comp hDilation)
  have hAvgSupp : HasCompactSupport avg :=
    hkCompact.mono (by
      intro z hz
      by_contra hkz
      exact hz (by simp only [avg, notMem_support.mp hkz, zero_smul]))
  have hAvgInt : Integrable avg μ := hAvgCont.integrable_of_hasCompactSupport hAvgSupp
  have hW (z : E4) : (fun x : E4 => (w z) x) =ᵐ[μ] fun x : E4 => u (x - ε • z) :=
    (hT (ε • z) (hu.toLp u)).trans
      ((measurePreserving_sub_right μ (ε • z)).quasiMeasurePreserving.ae hu.coeFn_toLp)
  apply ext_inner_left ℂ
  intro v
  let F (z x : E4) : ℂ := k z • inner ℂ (v x) (u (x - ε • z))
  have hF : Integrable (Function.uncurry F) (μ.prod μ) :=
    integrable_weighted_inner k hk (hk.integrable_of_hasCompactSupport hkCompact) u hu ε v
  change inner ℂ v (hm.toLp m) = inner ℂ v (∫ z : E4, avg z ∂μ)
  calc
    inner ℂ v (hm.toLp m) = ∫ x : E4, inner ℂ (v x) (m x) ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hm.coeFn_toLp] with x hx using congrArg (inner ℂ (v x)) hx
    _ = ∫ x : E4, ∫ z : E4, F z x ∂μ ∂μ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      simpa only [F, m, inner_smul_right_eq_smul] using
        (integral_inner (𝕜 := ℂ) (hPoint x) (v x)).symm
    _ = ∫ z : E4, ∫ x : E4, F z x ∂μ ∂μ := (integral_integral_swap hF).symm
    _ = ∫ z : E4, inner ℂ v (avg z) ∂μ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun z => ?_
      change (∫ x : E4, F z x ∂μ) = inner ℂ v (avg z)
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hW z, Lp.coeFn_smul (k z) (w z)] with x hx hsmul
      change F z x = inner ℂ (v x) ((k z • w z) x)
      rw [hsmul]
      change F z x = inner ℂ (v x) (k z • (w z) x)
      rw [hx, inner_smul_right_eq_smul]
    _ = inner ℂ v (∫ z : E4, avg z ∂μ) := integral_inner hAvgInt v

run_cmd recordBoundary "TRUE_LP_AVERAGE_REPRESENTATION_END"

theorem four_coordinate_mollification_has_smooth_compact_representative :
    let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
    let H := Lp C 2 (volume : Measure E4);
    ∀ (k : E4 → ℝ) (T : E4 → H →ₗᵢ[ℝ] H),
      ContDiff ℝ ∞ k →
      tsupport k ⊆ Metric.closedBall (0 : E4) 1 →
      (∀ (z : E4) (u : H), (fun x : E4 => (T z u) x) =ᵐ[(volume : Measure E4)]
        fun x : E4 => u (x - z)) →
      (∀ u : H, Continuous (fun z : E4 => T z u)) →
      ∀ (K : Set E4) (u : E4 → C) (hu : MemLp u 2 (volume : Measure E4)) (ε : ℝ),
        IsCompact K → Function.support u ⊆ K → 0 < ε →
        let m := fun x : E4 => ∫ z : E4, k z • u (x - ε • z) ∂(volume : Measure E4);
        ContDiff ℝ ∞ m ∧ HasCompactSupport m ∧
        tsupport m ⊆ K + Metric.closedBall (0 : E4) ε ∧
        ∃ hm : MemLp m 2 (volume : Measure E4),
          hm.toLp m = ∫ z : E4, k z • T (ε • z) (hu.toLp u) ∂(volume : Measure E4) := by
  intro C H k T hk hkBall hT hTCont K u hu ε hK huK hε m
  obtain ⟨hmSmooth, hmCompact, hmSupport, hPoint⟩ :=
    scaled_convolution k hk hkBall K u hu hK huK ε hε
  have hkCompact : HasCompactSupport k :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hkBall
  have hm : MemLp m 2 μ := hmSmooth.continuous.memLp_of_hasCompactSupport hmCompact
  exact ⟨hmSmooth, hmCompact, hmSupport, hm,
    average_eq_toLp k hk.continuous hkCompact T hT hTCont u hu ε hPoint hm⟩

run_cmd recordBoundary "EXACT_NATIVE_COORDINATE_REPRESENTATION_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4FourCoordinateL2MollifierRepresentation

