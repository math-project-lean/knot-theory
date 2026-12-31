import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Normed.Lp.PiLp

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationFiniteJetBound

universe u v w

/-- A finite pointwise bound by the same measured L2 jet reads gives a uniform
operator bound. The pointwise expression may have been obtained from the
original core span; no coefficient field is assumed measurable. -/
theorem same_finite_jet_reads_bound_an_actual_L2_row
    {P : Type u} [MeasurableSpace P] (μ : Measure P)
    {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ι : Type w} [Fintype ι]
    {U : ι → Type w} [∀ i, NormedAddCommGroup (U i)] [∀ i, NormedSpace ℝ (U i)]
    {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : ∀ i, X →L[ℝ] Lp (U i) 2 μ) (C : ι → ℝ) (hC : ∀ i, 0 ≤ C i) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ (x : X) (y : Lp V 2 μ),
      (∀ᵐ q ∂μ, ‖y q‖ ≤ ∑ i, C i * ‖J i x q‖) →
      ‖y‖ ≤ Cb * ‖x‖ := by
  classical
  refine ⟨∑ i, C i * ‖J i‖,
    Finset.sum_nonneg (fun i _ => mul_nonneg (hC i) (J i).opNorm_nonneg), ?_⟩
  intro x y hRows
  let n (i : ι) : Lp ℝ 2 μ := (Lp.memLp (J i x)).norm.toLp (fun q => ‖J i x q‖)
  let majorant : Lp ℝ 2 μ := ∑ i, C i • n i
  have hnNorm (i : ι) : ‖n i‖ = ‖J i x‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _), Lp.norm_def]
  have hn : ∀ᵐ q ∂μ, ∀ i, n i q = ‖J i x q‖ :=
    ae_all_iff.mpr (fun i => (Lp.memLp (J i x)).norm.coeFn_toLp)
  have hs : ∀ᵐ q ∂μ, ∀ i, (C i • n i) q = C i * n i q := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [Lp.coeFn_smul (C i) (n i)] with q hq
    exact hq
  have hm : ∀ᵐ q ∂μ, majorant q = ∑ i, C i * ‖J i x q‖ := by
    filter_upwards [hn, hs, Lp.coeFn_fun_finsetSum Finset.univ (fun i => C i • n i)]
      with q hnq hsq hsum
    change (∑ i, C i • n i) q = _
    rw [hsum]
    exact Finset.sum_congr rfl (fun i _ => by rw [hsq i, hnq i])
  have hBound : ‖y‖ ≤ ‖majorant‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hRows, hm] with q hq hmq
    rw [hmq, Real.norm_eq_abs, abs_of_nonneg
      (Finset.sum_nonneg (fun i _ => mul_nonneg (hC i) (norm_nonneg _)))]
    exact hq
  refine hBound.trans ?_
  calc
    ‖majorant‖ ≤ ∑ i, ‖C i • n i‖ := norm_sum_le _ _
    _ = ∑ i, C i * ‖J i x‖ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hC i), hnNorm]
    _ ≤ ∑ i, C i * (‖J i‖ * ‖x‖) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ((J i).le_opNorm x) (hC i))
    _ = (∑ i, C i * ‖J i‖) * ‖x‖ := by simp only [← mul_assoc, Finset.sum_mul]

/-- The unchanged finite native jet tuple is bounded by the sum of its actual
slot norms; this avoids changing its native Hilbert norm or carrier. -/
theorem same_finite_native_tuple_norm_le_sum
    {ι : Type u} [Fintype ι]
    {U : ι → Type v} [∀ i, NormedAddCommGroup (U i)]
    (x : PiLp 2 U) : ‖x‖ ≤ ∑ i, ‖x i‖ := by
  classical
  have h : x = ∑ i, PiLp.single 2 i (x i) := by
    apply PiLp.ext
    intro i
    simp
  calc
    ‖x‖ = ‖∑ i, PiLp.single 2 i (x i)‖ := congrArg norm h
    _ ≤ ∑ i, ‖PiLp.single 2 i (x i)‖ := norm_sum_le _ _
    _ = _ := Finset.sum_congr rfl (fun i _ => PiLp.norm_single 2 U i (x i))

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationFiniteJetBound
