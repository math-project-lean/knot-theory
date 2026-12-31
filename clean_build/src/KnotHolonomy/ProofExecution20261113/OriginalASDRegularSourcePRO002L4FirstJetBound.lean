import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Normed.Lp.ProdLp

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002L4FirstJetBound

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple 4 4 2 :=
  ⟨by
    have h := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
      (show (4 : ℝ≥0)⁻¹ + (4 : ℝ≥0)⁻¹ = (2 : ℝ≥0)⁻¹ by norm_num)
    simpa only [ENNReal.coe_add, ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
      ENNReal.coe_inv_two, ENNReal.coe_ofNat] using h⟩

/-- A quantitative bound for the actual two L2 rows once their pointwise
estimate has been proved. It applies equally to core pairs and to their span;
no separately measurable matrix-valued coefficient field is assumed. -/
theorem paired_rows_have_a_uniform_bound_from_the_same_L4_and_first_jet_reads
    {P X U0 U1 V0 V2 : Type*} [MeasurableSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup U0] [NormedSpace ℝ U0]
    [NormedAddCommGroup U1] [NormedSpace ℝ U1]
    [NormedAddCommGroup V0] [NormedSpace ℝ V0]
    [NormedAddCommGroup V2] [NormedSpace ℝ V2]
    (μ : Measure P) (J4 : X →L[ℝ] Lp U0 4 μ)
    (J0 : X →L[ℝ] Lp U0 2 μ) (J1 : X →L[ℝ] Lp U1 2 μ)
    (c : P → ℝ) (hc : MemLp c 4 μ) (C0 C1 : ℝ) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧
      ∀ (x : X) (y0 : Lp V0 2 μ) (y2 : Lp V2 2 μ),
        (∀ᵐ q ∂μ, ‖WithLp.toLp 2 (y0 q, y2 q)‖ ≤
          C0 * ‖J0 x q‖ + C1 * ‖J1 x q‖ + |c q| * ‖J4 x q‖) →
        ‖WithLp.toLp 2 (y0, y2)‖ ≤ Cb * ‖x‖ := by
  let SM : ℝ →L[ℝ] U0 →L[ℝ] U0 := ContinuousLinearMap.lsmul ℝ ℝ
  let out : X →L[ℝ] Lp U0 2 μ :=
    (SM.holderL μ 4 4 2 (hc.toLp c)).comp J4
  have hOut (x : X) : (fun q => out x q) =ᵐ[μ] fun q => c q • J4 x q := by
    filter_upwards [SM.coeFn_holder (r := 2) (hc.toLp c) (J4 x), hc.coeFn_toLp]
      with q hp hcq
    change (SM.holder 2 (hc.toLp c) (J4 x)) q = _
    rw [hp, hcq]
    rfl
  refine ⟨2 * (C0 * ‖J0‖ + C1 * ‖J1‖ + ‖out‖),
    mul_nonneg (by norm_num)
      (add_nonneg (add_nonneg (mul_nonneg hC0 J0.opNorm_nonneg)
        (mul_nonneg hC1 J1.opNorm_nonneg)) out.opNorm_nonneg), ?_⟩
  intro x y0 y2 hRows
  let nz : Lp ℝ 2 μ := (Lp.memLp (J0 x)).norm.toLp (fun q => ‖J0 x q‖)
  let n1 : Lp ℝ 2 μ := (Lp.memLp (J1 x)).norm.toLp (fun q => ‖J1 x q‖)
  let n0 : Lp ℝ 2 μ := (Lp.memLp (out x)).norm.toLp (fun q => ‖out x q‖)
  have hnz : ‖nz‖ = ‖J0 x‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _), Lp.norm_def]
  have hn1 : ‖n1‖ = ‖J1 x‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _), Lp.norm_def]
  have hn0 : ‖n0‖ = ‖out x‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _), Lp.norm_def]
  let majorant : Lp ℝ 2 μ := C0 • nz + C1 • n1 + n0
  have hMajorant : ∀ᵐ q ∂μ,
      ‖WithLp.toLp 2 (y0 q, y2 q)‖ ≤ ‖majorant q‖ := by
    filter_upwards [hRows, hOut x, (Lp.memLp (J0 x)).norm.coeFn_toLp,
      (Lp.memLp (J1 x)).norm.coeFn_toLp, (Lp.memLp (out x)).norm.coeFn_toLp,
      Lp.coeFn_add (C0 • nz + C1 • n1) n0,
      Lp.coeFn_add (C0 • nz) (C1 • n1),
      Lp.coeFn_smul C0 nz, Lp.coeFn_smul C1 n1]
      with q hq ho hz h1 h0 hadd hadd1 hsmul0 hsmul1
    change ‖WithLp.toLp 2 (y0 q, y2 q)‖ ≤ ‖(C0 • nz + C1 • n1 + n0) q‖
    simp only [Pi.add_apply, Pi.smul_apply] at hadd hadd1 hsmul0 hsmul1
    rw [hadd, hadd1, hsmul0, hsmul1]
    change ‖WithLp.toLp 2 (y0 q, y2 q)‖ ≤ ‖C0 * nz q + C1 * n1 q + n0 q‖
    rw [hz, h1, h0, Real.norm_eq_abs, abs_of_nonneg
      (add_nonneg (add_nonneg (mul_nonneg hC0 (norm_nonneg _))
        (mul_nonneg hC1 (norm_nonneg _))) (norm_nonneg _)),
      ho, norm_smul, Real.norm_eq_abs]
    exact hq
  have h0 : ‖y0‖ ≤ ‖majorant‖ :=
    Lp.norm_le_norm_of_ae_le (hMajorant.mono fun q hq =>
      (WithLp.norm_fst_le _ (WithLp.toLp 2 (y0 q, y2 q))).trans hq)
  have h2 : ‖y2‖ ≤ ‖majorant‖ :=
    Lp.norm_le_norm_of_ae_le (hMajorant.mono fun q hq =>
      (WithLp.norm_snd_le _ (WithLp.toLp 2 (y0 q, y2 q))).trans hq)
  have hp : ‖WithLp.toLp 2 (y0, y2)‖ ≤ 2 * ‖majorant‖ := by
    have hs := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (y0, y2))
    change ‖WithLp.toLp 2 (y0, y2)‖ ^ 2 = ‖y0‖ ^ 2 + ‖y2‖ ^ 2 at hs
    have hn0 := norm_nonneg y0
    have hn2 := norm_nonneg y2
    have hnm := norm_nonneg majorant
    have hnp := norm_nonneg (WithLp.toLp 2 (y0, y2))
    have h0sq := (sq_le_sq₀ hn0 hnm).mpr h0
    have h2sq := (sq_le_sq₀ hn2 hnm).mpr h2
    apply (sq_le_sq₀ hnp (mul_nonneg (by norm_num) hnm)).mp
    nlinarith [sq_nonneg ‖majorant‖]
  have hm : ‖majorant‖ ≤ (C0 * ‖J0‖ + C1 * ‖J1‖ + ‖out‖) * ‖x‖ := by
    calc
      ‖majorant‖ ≤ ‖C0 • nz + C1 • n1‖ + ‖n0‖ := norm_add_le _ _
      _ ≤ (‖C0 • nz‖ + ‖C1 • n1‖) + ‖n0‖ :=
        add_le_add (norm_add_le _ _) (le_refl ‖n0‖)
      _ = C0 * ‖J0 x‖ + C1 * ‖J1 x‖ + ‖out x‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg hC0, abs_of_nonneg hC1, hnz, hn1, hn0]
      _ ≤ C0 * (‖J0‖ * ‖x‖) + C1 * (‖J1‖ * ‖x‖) + ‖out‖ * ‖x‖ :=
        add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left (J0.le_opNorm x) hC0)
          (mul_le_mul_of_nonneg_left (J1.le_opNorm x) hC1)) (out.le_opNorm x)
      _ = (C0 * ‖J0‖ + C1 * ‖J1‖ + ‖out‖) * ‖x‖ := by ring
  calc
    ‖WithLp.toLp 2 (y0, y2)‖ ≤ 2 * ‖majorant‖ := hp
    _ ≤ 2 * ((C0 * ‖J0‖ + C1 * ‖J1‖ + ‖out‖) * ‖x‖) :=
      mul_le_mul_of_nonneg_left hm (by norm_num)
    _ = (2 * (C0 * ‖J0‖ + C1 * ‖J1‖ + ‖out‖)) * ‖x‖ := (mul_assoc _ _ _).symm

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002L4FirstJetBound
