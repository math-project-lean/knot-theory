import KnotHolonomy.ProofExecution20261113.OriginalUnitBallHasItsActualSmoothRadialGreenFormula

noncomputable section
open Set Filter Function MeasureTheory
open scoped _root_.Topology ContDiff ENNReal NNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3HasItsActualWeightedMeanZeroDomain

private abbrev E4 := S4StereographicMetric.E4
private abbrev V := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
private abbrev B := Metric.ball (0 : E4) 1
private abbrev S := ↥(Metric.sphere (0 : E4) 1)
private abbrev μ : Measure E4 := (volume : Measure E4).restrict B
private abbrev σ : Measure S := (volume : Measure E4).toSphere
private abbrev U := Lp V 3 μ
private abbrev Mixed := (Fin 4 → U) × (Fin 4 → Fin 4 → U)
private abbrev Jets := U × Mixed
private abbrev d (ψ : E4 → ℝ) (i : Fin 4) (x : E4) :=
  fderiv ℝ ψ x (S4StereographicMetric.basis i)
private abbrev weakRow (f g : U) (i : Fin 4) : Prop :=
  ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
    (∫ x : E4, ψ x • g x ∂μ) = -(∫ x : E4, d ψ i x • f x ∂μ)

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
private instance : IsFiniteMeasure μ :=
  isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne

private theorem radial_test_derivative_integral_zero (ψ : E4 → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hSupp : tsupport ψ ⊆ B) (i : Fin 4) : (∫ x : E4, d ψ i x ∂μ) = 0 := by
  have hGreen :=
    (KnotHolonomy.ProofExecution20261113.OriginalUnitBallHasItsActualSmoothRadialGreenFormula.the_same_original_unit_ball_has_its_actual_smooth_radial_green_formula.{0} ℝ).2
      ψ (hψ.of_le (by norm_num)) i
  calc
    (∫ x : E4, d ψ i x ∂μ) = ∫ θ : S, (θ : E4) i • ψ (θ : E4) ∂σ := hGreen.2
    _ = 0 := by
      have hOn (θ : S) : ψ (θ : E4) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro ht
        have he : dist (θ : E4) 0 = 1 := θ.property
        exact (not_lt_of_ge he.ge) (Metric.mem_ball.mp (hSupp ht))
      simp only [hOn, smul_zero, integral_zero]

private theorem zero_lp_integral (ψ : E4 → ℝ) :
    (∫ x : E4, ψ x • (0 : U) x ∂μ) = 0 := by
  calc
    _ = ∫ x : E4, (0 : V) ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_zero V 3 μ] with x hx
      change (0 : U) x = (0 : V) at hx
      simp only [hx, smul_zero]
    _ = _ := integral_zero _ _

private def constantJets : V →L[ℝ] Jets :=
  (Lp.constL 3 μ ℝ).prod (0 : V →L[ℝ] Mixed)

private theorem constantJets_member (W : Submodule ℝ Jets)
    (hW : (W : Set Jets) = {a | (∀ i : Fin 4, weakRow a.1 (a.2.1 i) i) ∧
      ∀ i j : Fin 4, weakRow (a.2.1 i) (a.2.2 i j) j}) (c : V) : constantJets c ∈ W := by
  show constantJets c ∈ (W : Set Jets)
  rw [hW]
  refine ⟨?_, ?_⟩
  · intro i ψ hψ _ hSupp
    change (∫ x : E4, ψ x • (0 : U) x ∂μ) = -(∫ x : E4, d ψ i x • (Lp.const 3 μ c) x ∂μ)
    rw [zero_lp_integral]
    have hDeriv : (∫ x : E4, d ψ i x • (Lp.const 3 μ c) x ∂μ) = 0 := by
      calc
        _ = ∫ x : E4, d ψ i x • c ∂μ := by
          apply integral_congr_ae
          filter_upwards [Lp.coeFn_const (p := 3) (μ := μ) c] with x hx
          exact congrArg (fun z : V => d ψ i x • z) hx
        _ = (∫ x : E4, d ψ i x ∂μ) • c := integral_smul_const _ _
        _ = _ := by rw [radial_test_derivative_integral_zero ψ hψ hSupp i, zero_smul]
    rw [hDeriv, neg_zero]
  · intro i j ψ _ _ _
    change (∫ x : E4, ψ x • (0 : U) x ∂μ) = -(∫ x : E4, d ψ j x • (0 : U) x ∂μ)
    rw [zero_lp_integral, zero_lp_integral, neg_zero]

private def lpOneLinear (η : Measure E4) [IsFiniteMeasure η] : Lp V 3 η →ₗ[ℝ] Lp V 1 η where
  toFun f := ⟨f.val, Lp.antitone (by norm_num : (1 : ℝ≥0∞) ≤ 3) f.property⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

private def lpOne (η : Measure E4) [IsFiniteMeasure η] : Lp V 3 η →L[ℝ] Lp V 1 η :=
  (lpOneLinear η).mkContinuous ((η Set.univ).toReal ^ (2 / 3 : ℝ)) (by
    intro f
    change (eLpNorm f 1 η).toReal ≤ (η Set.univ).toReal ^ (2 / 3 : ℝ) * ‖f‖
    have he : 1 / (1 : ℝ≥0∞).toReal - 1 / (3 : ℝ≥0∞).toReal = (2 / 3 : ℝ) := by norm_num
    have h : eLpNorm f 1 η ≤ eLpNorm f 3 η * ((η Set.univ) ^ (2 / 3 : ℝ)) := by
      rw [← he]
      exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) (Lp.aestronglyMeasurable f)
    have hLimit : (η Set.univ) ^ (2 / 3 : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top η Set.univ)
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) hLimit) h
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_rpow, mul_comm, Lp.norm_def] using h')

private theorem weighted_average (ρ : E4 → ℝ) (m M : ℝ) (hm : 0 < m)
    (hBounds : ∀ᵐ x ∂μ, m ≤ ρ x ∧ ρ x ≤ M) :
    let η := μ.withDensity (fun x => ENNReal.ofReal (ρ x))
    0 < (μ Set.univ).toReal ∧ 0 < (η Set.univ).toReal ∧
      ∃ avg : U →L[ℝ] V, ∀ f : U, avg f = ((η Set.univ).toReal)⁻¹ • (∫ x : E4, f x ∂η) := by
  let η := μ.withDensity (fun x => ENNReal.ofReal (ρ x))
  have hLow : ENNReal.ofReal m • μ ≤ η := by
    rw [← withDensity_const]
    exact withDensity_mono (hBounds.mono (fun x hx => ENNReal.ofReal_le_ofReal hx.1))
  have hHigh : η ≤ ENNReal.ofReal M • μ := by
    rw [← withDensity_const]
    exact withDensity_mono (hBounds.mono (fun x hx => ENNReal.ofReal_le_ofReal hx.2))
  have hPos : 0 < μ Set.univ := by
    change 0 < ((volume : Measure E4).restrict B) Set.univ
    rw [Measure.restrict_apply_univ]
    exact Metric.measure_ball_pos (volume : Measure E4) 0 (by norm_num)
  have hetaPos : 0 < η Set.univ :=
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hm).ne' hPos.ne').trans_le (hLow Set.univ)
  have hetaFinite : η Set.univ < ⊤ :=
    (hHigh Set.univ).trans_lt (lt_top_iff_ne_top.2
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ Set.univ)))
  let : IsFiniteMeasure η := ⟨hetaFinite⟩
  let toWeighted : U →L[ℝ] Lp V 3 η := Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hHigh
  let integrate : U →L[ℝ] V := L1.integralCLM.comp ((lpOne η).comp toWeighted)
  let avg : U →L[ℝ] V := (η Set.univ).toReal⁻¹ • integrate
  refine ⟨ENNReal.toReal_pos hPos.ne' (measure_ne_top μ Set.univ),
    ENNReal.toReal_pos hetaPos.ne' hetaFinite.ne, avg, ?_⟩
  intro f
  change (η Set.univ).toReal⁻¹ • L1.integralCLM (lpOne η (toWeighted f)) = _
  rw [← L1.integral_eq, L1.integral_eq_integral]
  congr 1
  apply integral_congr_ae
  exact Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hHigh f

private theorem mean_zero_shift {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E →L[ℝ] X) (a b : X →L[ℝ] E)
    (ha : ∀ v, a (c v) = v) (hb : ∀ v, b (c v) = v) :
    let A := LinearMap.ker a.toLinearMap
    let B := LinearMap.ker b.toLinearMap
    ∃ S : A ≃L[ℝ] B,
      (∀ x : A, (S x).val = x.val - c (b x.val)) ∧
      ∀ y : B, (S.symm y).val = y.val - c (a y.val) := by
  let A := LinearMap.ker a.toLinearMap
  let B := LinearMap.ker b.toLinearMap
  let f : A →L[ℝ] B := ((ContinuousLinearMap.id ℝ X - c.comp b).comp A.subtypeL).codRestrict B
    (fun x => by change b (x.val - c (b x.val)) = 0; rw [map_sub, hb, sub_self])
  let g : B →L[ℝ] A := ((ContinuousLinearMap.id ℝ X - c.comp a).comp B.subtypeL).codRestrict A
    (fun y => by change a (y.val - c (a y.val)) = 0; rw [map_sub, ha, sub_self])
  have hRound (r s : X →L[ℝ] E) (hr : ∀ v, r (c v) = v) (x : X) (hx : r x = 0) :
      (x - c (s x)) - c (r (x - c (s x))) = x := by
    rw [map_sub, hx, hr, zero_sub, map_neg, sub_neg_eq_add, sub_add_cancel]
  have hf : Function.LeftInverse g f := fun x => Subtype.ext (hRound a b ha x.val x.property)
  have hg : Function.RightInverse g f := fun y => Subtype.ext (hRound b a hb y.val y.property)
  exact ⟨ContinuousLinearEquiv.equivOfInverse f g hf hg, fun x => rfl, fun y => rfl⟩

theorem the_same_unit_ball_p3_has_its_actual_weighted_mean_zero_domain :
  let E4 := S4StereographicMetric.E4
  let V := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
  let B := Metric.ball (0 : E4) 1
  let μ := (volume : Measure E4).restrict B
  let b := S4StereographicMetric.basis
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let U := Lp V 3 μ
  let Jets := U × ((Fin 4 → U) × (Fin 4 → Fin 4 → U))
  let weak := fun (f g : U) (i : Fin 4) =>
    ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
      (∫ x : E4, ψ x • g x ∂μ) = -(∫ x : E4, (fderiv ℝ ψ x (b i)) • f x ∂μ)
  ∀ (W : Submodule ℝ Jets) (avg : W →L[ℝ] V),
    (W : Set Jets) = {a | (∀ i : Fin 4, weak a.1 (a.2.1 i) i) ∧
      (∀ i j : Fin 4, weak (a.2.1 i) (a.2.2 i j) j)} →
    (∀ a : W, avg a = ((μ Set.univ).toReal)⁻¹ • (∫ x : E4, a.val.1 x ∂μ)) →
    ∀ (ρ : E4 → ℝ) (m M : ℝ), Measurable ρ → 0 < m → 0 ≤ M →
      (∀ᵐ x ∂μ, m ≤ ρ x ∧ ρ x ≤ M) →
      let μg := μ.withDensity (fun x => ENNReal.ofReal (ρ x))
      0 < (μ Set.univ).toReal ∧ 0 < (μg Set.univ).toReal ∧
      ∃ (constant : V →L[ℝ] W) (avgG : W →L[ℝ] V),
        (∀ c : V, ((fun x : E4 => (constant c).val.1 x) =ᵐ[μ] fun _ => c) ∧
          (∀ i : Fin 4, (constant c).val.2.1 i = 0) ∧
          (∀ i j : Fin 4, (constant c).val.2.2 i j = 0)) ∧
        (∀ a : W, avgG a = ((μg Set.univ).toReal)⁻¹ • (∫ x : E4, a.val.1 x ∂μg)) ∧
        (∀ c : V, avg (constant c) = c ∧ avgG (constant c) = c) ∧
        let Wa := LinearMap.ker avg.toLinearMap
        let Wg := LinearMap.ker avgG.toLinearMap
        IsClosed (Wg : Set W) ∧
        ∃ Sg : Wa ≃L[ℝ] Wg,
          (∀ a : Wa, (Sg a).val = a.val - constant (avgG a.val)) ∧
          (∀ a : Wg, (Sg.symm a).val = a.val - constant (avg a.val)) ∧
          (∀ a : Wa, (Sg a).val.val.2 = a.val.val.2) ∧
          (∀ a : Wg, (Sg.symm a).val.val.2 = a.val.val.2) := by
  dsimp only
  intro W avg hW hAvg ρ m M hρ hm hM hBounds
  let η := μ.withDensity (fun x => ENNReal.ofReal (ρ x))
  let constant : V →L[ℝ] W := constantJets.codRestrict W (constantJets_member W hW)
  have hMass := weighted_average ρ m M hm hBounds
  have hVol := hMass.1
  have hVolG := hMass.2.1
  let average : U →L[ℝ] V := Classical.choose hMass.2.2
  have hAverage := Classical.choose_spec hMass.2.2
  let projection : W →L[ℝ] U := (ContinuousLinearMap.fst ℝ U Mixed).comp W.subtypeL
  let avgG : W →L[ℝ] V := average.comp projection
  have hAvgG (a : W) : avgG a = ((η Set.univ).toReal)⁻¹ • (∫ x : E4, a.val.1 x ∂η) :=
    hAverage a.val.1
  have hRead (c : V) : (fun x : E4 => (constant c).val.1 x) =ᵐ[μ] (fun _ => c) :=
    Lp.coeFn_const (p := 3) (μ := μ) c
  have hMixed (c : V) : (constant c).val.2 = 0 := rfl
  have hIntegral (ν : Measure E4) (hν : ν ≪ μ) (c : V) :
      (∫ x : E4, (constant c).val.1 x ∂ν) = (ν Set.univ).toReal • c := by
    exact (integral_congr_ae (hν.ae_eq (hRead c))).trans (integral_const c)
  have hη : η ≪ μ := withDensity_absolutelyContinuous μ (fun x => ENNReal.ofReal (ρ x))
  have hConstAvg (c : V) : avg (constant c) = c := by
    rw [hAvg, hIntegral μ Measure.AbsolutelyContinuous.rfl c,
      smul_smul, inv_mul_cancel₀ hVol.ne', one_smul]
  have hConstAvgG (c : V) : avgG (constant c) = c := by
    rw [hAvgG, hIntegral η hη c, smul_smul, inv_mul_cancel₀ hVolG.ne', one_smul]
  let : NormedSpace ℝ Jets := Prod.normedSpace
  let : NormedSpace ℝ ↥W := Submodule.normedSpace W
  have hShift := mean_zero_shift (X := W) (E := V) constant avg avgG hConstAvg hConstAvgG
  let Sg := Classical.choose hShift
  have hForward := (Classical.choose_spec hShift).1
  have hInverse := (Classical.choose_spec hShift).2
  refine ⟨hVol, hVolG, constant, avgG, ?_, hAvgG, fun c => ⟨hConstAvg c, hConstAvgG c⟩,
    avgG.isClosed_ker, Sg, hForward, hInverse, ?_, ?_⟩
  · intro c
    exact ⟨hRead c, fun i => rfl, fun i j => rfl⟩
  · intro a
    rw [hForward]
    change a.val.val.2 - (constant (avgG a.val)).val.2 = _
    rw [hMixed, sub_zero]
  · intro a
    rw [hInverse]
    change a.val.val.2 - (constant (avg a.val)).val.2 = _
    rw [hMixed, sub_zero]

#print axioms the_same_unit_ball_p3_has_its_actual_weighted_mean_zero_domain

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3HasItsActualWeightedMeanZeroDomain
