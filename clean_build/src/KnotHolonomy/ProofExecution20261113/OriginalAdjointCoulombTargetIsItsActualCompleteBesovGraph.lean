import KnotHolonomy.ProofExecution20261113.OriginalUnitBallNeumannInverseHasActualGeneralW2pEstimate
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointConnectionPreservesItsActualInnerProduct

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

namespace KnotHolonomy.ProofExecution20261113.OriginalAdjointCoulombTargetIsItsActualCompleteBesovGraph

private def recordBoundary (stage : String) : IO Unit := do
  let err ← IO.getStderr
  err.putStrLn s!"B1095:{stage}:NOT_PASS"
  err.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

section Gap
variable {S F : Type*} [MeasurableSpace S] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {σ : Measure S} [IsFiniteMeasure σ]

private def scaledDifference (w : S × S → ℝ) (h : S → F) (q : S × S) : F :=
  w q • (h q.2 - h q.1)

private theorem scaledDifference_congr (w : S × S → ℝ)
    {f g : S → F} (h : f =ᵐ[σ] g) :
    scaledDifference w f =ᵐ[σ.prod σ] scaledDifference w g := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae h] with q h₁ h₂
  simp only [scaledDifference, h₁, h₂]

private theorem scaledDifference_aestronglyMeasurable (w : S × S → ℝ) (hw : Measurable w)
    {f : S → F} (hf : AEStronglyMeasurable f σ) :
    AEStronglyMeasurable (scaledDifference w f) (σ.prod σ) :=
  hw.aestronglyMeasurable.smul
    ((hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).sub
      (hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst))

private def differenceGraph (p : ℝ≥0∞) (w : S × S → ℝ) :
    Submodule ℝ (Lp F p σ × Lp F p (σ.prod σ)) where
  carrier := {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ]
    scaledDifference w (fun θ : S => a.1 θ)}
  zero_mem' := by
    change (fun q : S × S => (0 : Lp F p (σ.prod σ)) q) =ᵐ[σ.prod σ]
      scaledDifference w (fun θ : S => (0 : Lp F p σ) θ)
    have hg := scaledDifference_congr w (Lp.coeFn_zero F p σ)
    filter_upwards [Lp.coeFn_zero F p (σ.prod σ),hg] with q h0 hGap
    rw [h0,hGap]
    simp only [scaledDifference, Pi.zero_apply, sub_self, smul_zero]
  add_mem' := by
    intro a b ha hb
    change (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] scaledDifference w (fun θ => a.1 θ) at ha
    change (fun q : S × S => b.2 q) =ᵐ[σ.prod σ] scaledDifference w (fun θ => b.1 θ) at hb
    change (fun q : S × S => (a.2 + b.2) q) =ᵐ[σ.prod σ]
      scaledDifference w (fun θ => (a.1 + b.1) θ)
    have hGap := scaledDifference_congr w (Lp.coeFn_add a.1 b.1)
    filter_upwards [ha,hb,Lp.coeFn_add a.2 b.2,hGap] with q ha' hb' h₂ hg
    rw [hg,h₂]
    change a.2 q + b.2 q = _
    rw [ha',hb']
    simp only [scaledDifference, Pi.add_apply, ← smul_add]
    congr 1
    abel
  smul_mem' := by
    intro c a ha
    change (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] scaledDifference w (fun θ => a.1 θ) at ha
    change (fun q : S × S => (c • a.2) q) =ᵐ[σ.prod σ]
      scaledDifference w (fun θ => (c • a.1) θ)
    have hGap := scaledDifference_congr w (Lp.coeFn_smul c a.1)
    filter_upwards [ha,Lp.coeFn_smul c a.2,hGap] with q ha' h₂ hg
    rw [hg,h₂]
    change c • a.2 q = _
    rw [ha']
    simp only [scaledDifference, Pi.smul_apply, ← smul_sub, smul_smul, mul_comm c]

private theorem differenceGraph_closed (p : ℝ≥0∞) [Fact (1 ≤ p)] (w : S × S → ℝ) :
    IsClosed (differenceGraph (F := F) (σ := σ) p w : Set (Lp F p σ × Lp F p (σ.prod σ))) := by
  apply isSeqClosed_iff_isClosed.mp
  intro a b ha hab
  have h₁ : Tendsto (fun n => (a n).1) atTop (𝓝 b.1) :=
    (continuous_fst.tendsto b).comp hab
  have h₂ : Tendsto (fun n => (a n).2) atTop (𝓝 b.2) :=
    (continuous_snd.tendsto b).comp hab
  obtain ⟨ι,hι,hιAE⟩ := (tendstoInMeasure_of_tendsto_Lp h₁).exists_seq_tendsto_ae
  have h₂' : Tendsto (fun n => (a (ι n)).2) atTop (𝓝 b.2) := h₂.comp hι.tendsto_atTop
  obtain ⟨κ,hκ,hκAE⟩ := (tendstoInMeasure_of_tendsto_Lp h₂').exists_seq_tendsto_ae
  let t (n : ℕ) := a (ι (κ n))
  have hFirst : ∀ᵐ x ∂σ, Tendsto (fun n => (t n).1 x) atTop (𝓝 (b.1 x)) :=
    hιAE.mono fun _ h => h.comp hκ.tendsto_atTop
  have hLeft : ∀ᵐ q : S × S ∂(σ.prod σ),
      Tendsto (fun n => (t n).1 q.1) atTop (𝓝 (b.1 q.1)) :=
    Measure.quasiMeasurePreserving_fst.ae hFirst
  have hRight : ∀ᵐ q : S × S ∂(σ.prod σ),
      Tendsto (fun n => (t n).1 q.2) atTop (𝓝 (b.1 q.2)) :=
    Measure.quasiMeasurePreserving_snd.ae hFirst
  have hGraph : ∀ᵐ q : S × S ∂(σ.prod σ), ∀ n,
      (t n).2 q = scaledDifference w (fun θ => (t n).1 θ) q :=
    ae_all_iff.mpr fun n => ha (ι (κ n))
  change (fun q : S × S => b.2 q) =ᵐ[σ.prod σ] scaledDifference w (fun θ => b.1 θ)
  filter_upwards [hLeft,hRight,hκAE,hGraph] with q hl hr h₂lim hg
  have hDiff : Tendsto (fun n => scaledDifference w (fun θ => (t n).1 θ) q)
      atTop (𝓝 (scaledDifference w (fun θ => b.1 θ) q)) :=
    (hr.sub hl).const_smul (w q)
  exact tendsto_nhds_unique h₂lim (hDiff.congr fun n => (hg n).symm)

end Gap

section Moments
variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
  {μ : Measure X} {p : ℝ}

private def pMoment (μ : Measure X) (p : ℝ) (h : X → F) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖h x‖ ^ p) ∂μ

private theorem eLpNorm_eq_moment (hp : 0 < p) {h : X → F}
    (hh : AEStronglyMeasurable h μ) :
    eLpNorm h (ENNReal.ofReal p) μ = (pMoment μ p h) ^ (1 / p) := by
  unfold pMoment
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hp]) ENNReal.ofReal_ne_top hh,
    ENNReal.toReal_ofReal hp.le]
  congr 1
  apply lintegral_congr
  intro x
  rw [← ofReal_norm (h x), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

private theorem memLp_iff_moment_lt_top (hp : 0 < p) {h : X → F}
    (hh : AEStronglyMeasurable h μ) :
    MemLp h (ENNReal.ofReal p) μ ↔ pMoment μ p h < ⊤ := by
  rw [memLp_iff, eLpNorm_eq_moment hp hh, ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp)]

private theorem moment_eq_norm_pow [Fact (1 ≤ ENNReal.ofReal p)] (hp : 0 < p)
    (h : Lp F (ENNReal.ofReal p) μ) :
    (pMoment μ p (fun x => h x)).toReal = ‖h‖ ^ p := by
  rw [Lp.norm_def, eLpNorm_eq_moment hp (Lp.aestronglyMeasurable h), ← ENNReal.toReal_rpow,
    ← Real.rpow_mul ENNReal.toReal_nonneg]
  rw [show 1 / p * p = 1 by field_simp [hp.ne'],Real.rpow_one]

private theorem pMoment_congr {h k : X → F} (hEq : h =ᵐ[μ] k) :
    pMoment μ p h = pMoment μ p k := by
  apply lintegral_congr_ae
  filter_upwards [hEq] with x hx
  rw [hx]

end Moments

private theorem max_le_pRoot_and_pRoot_le_two_mul_max {p a b : ℝ}
    (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max a b ≤ (a ^ p + b ^ p) ^ (1/p) ∧ (a ^ p + b ^ p) ^ (1/p) ≤ 2 * max a b := by
  let m := max a b
  have hm : 0 ≤ m := ha.trans (le_max_left _ _)
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hSum : 0 ≤ a ^ p + b ^ p :=
    add_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)
  have hLow : m ^ p ≤ a ^ p + b ^ p := by
    rcases le_total a b with h | h
    · rw [show m = b from max_eq_right h]
      exact le_add_of_nonneg_left (Real.rpow_nonneg ha _)
    · rw [show m = a from max_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hb _)
  have hTwo : 2 ≤ (2 : ℝ)^p := calc
    2 = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp
  have hHigh : a ^ p + b ^ p ≤ (2 * m) ^ p := by
    calc
      _ ≤ m^p + m^p := add_le_add
        (Real.rpow_le_rpow ha (le_max_left _ _) hp0.le)
        (Real.rpow_le_rpow hb (le_max_right _ _) hp0.le)
      _ = 2 * m^p := by ring
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hm]
        exact mul_le_mul_of_nonneg_right hTwo (Real.rpow_nonneg hm _)
  have hExp : p * (1 / p) = 1 := by field_simp [hp0.ne']
  have hl := Real.rpow_le_rpow (Real.rpow_nonneg hm _) hLow (one_div_nonneg.mpr hp0.le)
  have hh := Real.rpow_le_rpow hSum hHigh (one_div_nonneg.mpr hp0.le)
  rw [← Real.rpow_mul hm,hExp,Real.rpow_one] at hl
  rw [← Real.rpow_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hm),hExp,Real.rpow_one] at hh
  exact ⟨hl,hh⟩

run_cmd recordBoundary "ACTUAL_CLOSED_GRAPH_AND_MOMENTS_DONE"

private def finiteLpIntegral {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (μ : Measure X) [IsFiniteMeasure μ] {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p) :
    Lp F (ENNReal.ofReal p) μ →L[ℝ] F := by
  let e := ENNReal.ofReal p
  have he : 1 ≤ e := by simpa only [e, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  let massFactor := μ univ ^ (1 - 1 / p)
  have hExp : 0 ≤ 1 - 1 / p :=
    sub_nonneg.mpr ((div_le_iff₀ (zero_lt_one.trans_le hp)).mpr (by simpa using hp))
  have hMass : massFactor ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg hExp (measure_ne_top μ univ)).ne
  have hInt (f : Lp F e μ) : Integrable (fun x => f x) μ :=
    memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent he)
  let L : Lp F e μ →ₗ[ℝ] F :=
    { toFun := fun f => ∫ x, f x ∂μ
      map_add' := fun f g => (integral_congr_ae (Lp.coeFn_add f g)).trans
        (integral_add (hInt f) (hInt g))
      map_smul' := fun c f => (integral_congr_ae (Lp.coeFn_smul c f)).trans
        (integral_smul c (fun x => f x)) }
  refine L.mkContinuous massFactor.toReal ?_
  intro f
  change ‖∫ x, f x ∂μ‖ ≤ massFactor.toReal * ‖f‖
  have hf := Lp.aestronglyMeasurable f
  have hBound : eLpNorm (fun x => f x) 1 μ ≤ eLpNorm (fun x => f x) e μ * massFactor := by
    simpa only [massFactor, e, ENNReal.toReal_one, one_div_one, ENNReal.toReal_ofReal
      (zero_le_one.trans hp)] using eLpNorm_le_eLpNorm_mul_rpow_measure_univ he hf
  calc
    _ ≤ ∫ x, ‖f x‖ ∂μ := norm_integral_le_integral_norm _
    _ = (eLpNorm (fun x => f x) 1 μ).toReal := by
      rw [integral_norm_eq_lintegral_enorm hf, eLpNorm_one_eq_lintegral_enorm hf]
    _ ≤ (eLpNorm (fun x => f x) e μ * massFactor).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) hMass) hBound
    _ = _ := by rw [ENNReal.toReal_mul, Lp.norm_def, mul_comm]

theorem same_original_unit_ball_coulomb_target_is_its_closed_angular_besov_graph :
let E4 := S4StereographicMetric.E4;
  let B := Metric.ball (0 : E4) 1;
  let S := ↥(Metric.sphere (0 : E4) 1);
  let μ := (volume : Measure E4).restrict B;
  let σ : Measure S := (volume : Measure E4).toSphere;
  let C₀ := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel;
  letI : MeasurableSpace C₀ := borel C₀;
  letI : BorelSpace C₀ := ⟨rfl⟩;
  ∀ (p : ℝ) (hp₂ : 2 < p),
    let ep := ENNReal.ofReal p;
    letI : Fact (1 ≤ ep) := ⟨by
      have hp : (1 : ℝ) ≤ p := by linarith
      simpa [ep] using ENNReal.ofReal_le_ofReal hp⟩;
    let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4));
    let gap := fun (h : S → C₀) (q : S × S) =>
      ((dS q.1 q.2) ^ ((p + 2) / p))⁻¹ • (h q.2 - h q.1);
    let VB := fun h : S → C₀ =>
      (∫⁻ x : S, ENNReal.ofReal (‖h x‖ ^ p) ∂σ) +
      ∫⁻ q : S × S, ENNReal.ofReal (‖h q.2 - h q.1‖ ^ p /
        (dS q.1 q.2) ^ (p + 2)) ∂(σ.prod σ);
    let B₀ := Lp C₀ ep σ;
    let B₁ := Lp C₀ ep (σ.prod σ);
    ∃ Trace : Submodule ℝ (B₀ × B₁),
      (Trace : Set (B₀ × B₁)) = {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] gap (fun θ : S => a.1 θ)} ∧
      IsClosed (Trace : Set (B₀ × B₁)) ∧ CompleteSpace Trace ∧
      (∀ h : S → C₀, AEStronglyMeasurable h σ →
        (VB h < ⊤ ↔ ∃! a : Trace, (fun θ : S => a.val.1 θ) =ᵐ[σ] h ∧
          (fun q : S × S => a.val.2 q) =ᵐ[σ.prod σ] gap h)) ∧
      (∀ (a : Trace) (h : S → C₀), (fun θ : S => a.val.1 θ) =ᵐ[σ] h →
        VB h < ⊤ ∧ ‖a‖ ≤ (VB h).toReal ^ (1 / p) ∧ (VB h).toReal ^ (1 / p) ≤ 2 * ‖a‖) ∧
      let Data := Lp C₀ ep μ × Trace;
      ∃ defect : Data →L[ℝ] C₀,
        (∀ y : Data, defect y =
          (∫ x : E4, y.1 x ∂μ) + (∫ θ : S, y.2.val.1 θ ∂σ)) ∧
        let Compatible := LinearMap.ker defect.toLinearMap;
        IsClosed (Compatible : Set Data) ∧ CompleteSpace Compatible ∧
        (∀ y : Data, y ∈ Compatible ↔
          (∫ x : E4, y.1 x ∂μ) + (∫ θ : S, y.2.val.1 θ ∂σ) = 0) := by
  intro E4 B S μ σ C₀
  let : MeasurableSpace C₀ := borel C₀
  let : BorelSpace C₀ := ⟨rfl⟩
  intro p hp₂ ep
  have hp : 0 < p := by linarith
  have hp₁ : 1 ≤ p := by linarith
  let : Fact (1 ≤ ep) := ⟨by
    simpa only [ep, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp₁⟩
  intro dS gap VB B₀ B₁
  let : IsFiniteMeasure μ := ⟨by
    change (volume.restrict B : Measure E4) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  let : IsFiniteMeasure σ := ⟨by
    change (volume : Measure E4).toSphere univ < ⊤
    rw [Measure.toSphere_apply_univ]
    exact ENNReal.mul_lt_top (by simp) measure_ball_lt_top⟩
  let w (q : S × S) : ℝ := (dS q.1 q.2 ^ ((p + 2) / p))⁻¹
  have hGap : gap = scaledDifference (F := C₀) w := rfl
  have hAngle : Continuous (fun q : S × S => dS q.1 q.2) :=
    Real.continuous_arccos.comp
      ((continuous_subtype_val.comp continuous_fst).inner (continuous_subtype_val.comp continuous_snd))
  have hw : Measurable w :=
    ((Real.continuous_rpow_const (q := (p + 2) / p)
      (div_nonneg (by linarith) hp.le)).comp hAngle).measurable.inv
  let Trace := differenceGraph (F := C₀) (σ := σ) ep w
  have hClosed : IsClosed (Trace : Set (B₀ × B₁)) :=
    differenceGraph_closed (F := C₀) (σ := σ) ep w
  let hComplete : CompleteSpace Trace := IsClosed.completeSpace_coe (hs := hClosed)
  have hPowGap (h : S → C₀) (q : S × S) :
      ‖gap h q‖ ^ p = ‖h q.2 - h q.1‖ ^ p / (dS q.1 q.2) ^ (p + 2) := by
    have hd : 0 ≤ dS q.1 q.2 := Real.arccos_nonneg _
    have hdPow : 0 ≤ dS q.1 q.2 ^ ((p + 2) / p) := Real.rpow_nonneg hd _
    have hExp : (p + 2) / p * p = p + 2 := by field_simp [hp.ne']
    rw [hGap, scaledDifference, norm_smul]
    change (‖(dS q.1 q.2 ^ ((p + 2) / p))⁻¹‖ * ‖h q.2 - h q.1‖) ^ p = _
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hdPow),
      Real.mul_rpow (inv_nonneg.mpr hdPow) (norm_nonneg _),
      Real.inv_rpow hdPow, ← Real.rpow_mul hd, hExp, div_eq_mul_inv, mul_comm]
  have hVB (h : S → C₀) : VB h = pMoment σ p h + pMoment (σ.prod σ) p (gap h) := by
    change _ + _ = _ + _
    congr 1
    unfold pMoment
    apply lintegral_congr
    intro q
    rw [hPowGap]
  have hGraph (a : Trace) :
      (fun q : S × S => a.val.2 q) =ᵐ[σ.prod σ] gap (fun θ : S => a.val.1 θ) := by
    rw [hGap]
    exact a.property
  have hPair (a : Trace) (h : S → C₀) (h₁ : (fun θ : S => a.val.1 θ) =ᵐ[σ] h) :
      (fun q : S × S => a.val.2 q) =ᵐ[σ.prod σ] gap h := by
    refine (hGraph a).trans ?_
    rw [hGap]
    exact scaledDifference_congr w h₁
  have hFinite (a : Trace) (h : S → C₀) (h₁ : (fun θ : S => a.val.1 θ) =ᵐ[σ] h) :
      VB h < ⊤ ∧ (VB h).toReal = ‖a.val.1‖^p + ‖a.val.2‖^p := by
    have h₀ := (memLp_iff_moment_lt_top hp (Lp.aestronglyMeasurable a.val.1)).mp (Lp.memLp a.val.1)
    have h₂ := (memLp_iff_moment_lt_top hp (Lp.aestronglyMeasurable a.val.2)).mp (Lp.memLp a.val.2)
    have he : VB h = pMoment σ p (fun θ : S => a.val.1 θ) +
        pMoment (σ.prod σ) p (fun q : S × S => a.val.2 q) := by
      rw [hVB, pMoment_congr h₁, pMoment_congr (hPair a h h₁)]
    rw [he]
    exact ⟨ENNReal.add_lt_top.mpr ⟨h₀,h₂⟩, by
      rw [ENNReal.toReal_add h₀.ne h₂.ne, moment_eq_norm_pow hp, moment_eq_norm_pow hp]⟩
  refine ⟨Trace,by rw [hGap]; rfl,hClosed,hComplete,?_,?_,?_⟩
  · intro h hh
    constructor
    · intro hlt
      have hhGap : AEStronglyMeasurable (gap h) (σ.prod σ) := by
        rw [hGap]
        exact scaledDifference_aestronglyMeasurable w hw hh
      have hm : pMoment σ p h < ⊤ ∧ pMoment (σ.prod σ) p (gap h) < ⊤ :=
        ENNReal.add_lt_top.mp (by rw [← hVB]; exact hlt)
      have hl₀ := (memLp_iff_moment_lt_top hp hh).mpr hm.1
      have hl₁ := (memLp_iff_moment_lt_top hp hhGap).mpr hm.2
      let f₀ : B₀ := hl₀.toLp h
      let f₁ : B₁ := hl₁.toLp (gap h)
      have hf₀ : (fun θ : S => f₀ θ) =ᵐ[σ] h := hl₀.coeFn_toLp
      have hf₁ : (fun q : S × S => f₁ q) =ᵐ[σ.prod σ] gap h := hl₁.coeFn_toLp
      have hMem : (f₀,f₁) ∈ Trace := by
        change (fun q : S × S => f₁ q) =ᵐ[σ.prod σ] scaledDifference w (fun θ : S => f₀ θ)
        rw [hGap] at hf₁
        exact hf₁.trans (scaledDifference_congr w hf₀).symm
      refine ⟨⟨(f₀,f₁),hMem⟩,⟨hf₀,hf₁⟩,?_⟩
      intro y hy
      apply Subtype.ext
      exact Prod.ext (Lp.ext (hy.1.trans hf₀.symm)) (Lp.ext (hy.2.trans hf₁.symm))
    · rintro ⟨a,ha,_⟩
      exact (hFinite a h ha.1).1
  · intro a h ha
    obtain ⟨hlt,hNorm⟩ := hFinite a h ha
    refine ⟨hlt,?_⟩
    rw [hNorm]
    exact max_le_pRoot_and_pRoot_le_two_mul_max hp₁ (norm_nonneg a.val.1) (norm_nonneg a.val.2)
  · intro Data
    let i₀ := finiteLpIntegral (F := C₀) μ hp₁
    let i₁ := finiteLpIntegral (F := C₀) σ hp₁
    let tr : Trace →L[ℝ] B₀ :=
      (ContinuousLinearMap.fst ℝ B₀ B₁).comp (Submodule.subtypeL Trace)
    let defect : Data →L[ℝ] C₀ :=
      (i₀.comp (ContinuousLinearMap.fst ℝ (Lp C₀ ep μ) Trace)) +
        (i₁.comp (tr.comp (ContinuousLinearMap.snd ℝ (Lp C₀ ep μ) Trace)))
    have hRead (y : Data) : defect y = (∫ x : E4, y.1 x ∂μ) + ∫ θ : S, y.2.val.1 θ ∂σ := by
      rfl
    have hKer : IsClosed (LinearMap.ker defect.toLinearMap : Set Data) := defect.isClosed_ker
    refine ⟨defect,hRead,hKer,IsClosed.completeSpace_coe (hs := hKer),?_⟩
    intro y
    change defect y = 0 ↔ _
    rw [hRead]

run_cmd recordBoundary "EXACT_SIGNED_COMPLETE_TARGET_DONE"

end KnotHolonomy.ProofExecution20261113.OriginalAdjointCoulombTargetIsItsActualCompleteBesovGraph
