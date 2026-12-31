import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
noncomputable section
open Set Filter Function MeasureTheory
open scoped _root_.Topology ContDiff ENNReal NNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000
namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricPreservesItsActualWeightedLpSlots
universe u

private abbrev E4 := S4StereographicMetric.E4
private abbrev Sphere := ↥(Metric.sphere (0 : E4) 1)
private abbrev μ : Measure E4 := (volume : Measure E4).restrict (Metric.ball 0 1)
private abbrev σ : Measure Sphere := (volume : Measure E4).toSphere

private theorem density_comparison {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (r : α → ℝ) {m M : ℝ} (hm : 0 < m)
    (h : ∀ᵐ x ∂ν, m ≤ r x ∧ r x ≤ M) :
    ν ≤ ENNReal.ofReal m⁻¹ • ν.withDensity (fun x => ENNReal.ofReal (r x)) ∧
      ν.withDensity (fun x => ENNReal.ofReal (r x)) ≤ ENNReal.ofReal M • ν := by
  have hLower : ENNReal.ofReal m • ν ≤ ν.withDensity (fun x => ENNReal.ofReal (r x)) := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [h] with x hx
    exact ENNReal.ofReal_le_ofReal hx.1
  have hi : ENNReal.ofReal m⁻¹ * ENNReal.ofReal m = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hm.le), inv_mul_cancel₀ hm.ne', ENNReal.ofReal_one]
  constructor
  · calc
      ν = ENNReal.ofReal m⁻¹ • (ENNReal.ofReal m • ν) := by rw [smul_smul, hi, one_smul]
      _ ≤ _ := by
        refine Measure.le_iff.2 fun s hs => ?_
        simp only [Measure.smul_apply, smul_eq_mul]
        gcongr
        exact Measure.le_iff.mp hLower s hs
  · rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [h] with x hx
    exact ENNReal.ofReal_le_ofReal hx.2

private theorem compare_lp {α : Type*} [MeasurableSpace α]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {ν νg : Measure α} {m M : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M)
    (hLower : ν ≤ ENNReal.ofReal m⁻¹ • νg) (hUpper : νg ≤ ENNReal.ofReal M • ν) :
    ∃ e : Lp V p νg ≃L[ℝ] Lp V p ν,
      (∀ f : Lp V p νg, (fun x : α => e f x) =ᵐ[ν] fun x => f x) ∧
      (∀ f : Lp V p ν, (fun x : α => e.symm f x) =ᵐ[νg] fun x => f x) ∧
      ‖e.toContinuousLinearMap‖ ≤ m⁻¹ ^ (1 / p.toReal : ℝ) ∧
      ‖e.symm.toContinuousLinearMap‖ ≤ M ^ (1 / p.toReal : ℝ) := by
  let F : Lp V p νg →L[ℝ] Lp V p ν := Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hLower
  let G : Lp V p ν →L[ℝ] Lp V p νg := Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hUpper
  have hF (f : Lp V p νg) : (fun x : α => F f x) =ᵐ[ν] f :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hLower f
  have hG (f : Lp V p ν) : (fun x : α => G f x) =ᵐ[νg] f :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hUpper f
  have hLowerAC : ν ≪ νg := Measure.absolutelyContinuous_of_le_smul hLower
  have hUpperAC : νg ≪ ν := Measure.absolutelyContinuous_of_le_smul hUpper
  have hLeft : Function.LeftInverse G F := by
    intro f
    exact Lp.ext ((hG (F f)).trans (hUpperAC.ae_eq (hF f)))
  have hRight : Function.RightInverse G F := by
    intro f
    exact Lp.ext ((hF (G f)).trans (hLowerAC.ae_eq (hG f)))
  let e := ContinuousLinearEquiv.equivOfInverse F G hLeft hRight
  have hForward : e.toContinuousLinearMap = F := ContinuousLinearMap.ext fun _ => rfl
  have hBackward : e.symm.toContinuousLinearMap = G := ContinuousLinearMap.ext fun _ => rfl
  refine ⟨e, hF, hG, ?_, ?_⟩
  · rw [hForward]
    simpa only [ENNReal.toReal_ofReal (inv_nonneg.mpr hm.le), ENNReal.toReal_div, ENNReal.toReal_one] using
      (Lp.norm_LpToLpOfMeasureLeSMul_le (E := V) (p := p) ENNReal.ofReal_ne_top hLower)
  · rw [hBackward]
    simpa only [ENNReal.toReal_ofReal hM, ENNReal.toReal_div, ENNReal.toReal_one] using
      (Lp.norm_LpToLpOfMeasureLeSMul_le (E := V) (p := p) ENNReal.ofReal_ne_top hUpper)

private theorem pair_density {α : Type*} [MeasurableSpace α] (ν : Measure α) [SFinite ν]
    (r : α → ℝ) (hr : Measurable r) (hnon : ∀ x, 0 ≤ r x) :
    (ν.withDensity (fun x => ENNReal.ofReal (r x))).prod
        (ν.withDensity (fun x => ENNReal.ofReal (r x))) =
      (ν.prod ν).withDensity (fun q : α × α => ENNReal.ofReal (r q.1 * r q.2)) := by
  rw [prod_withDensity hr.ennreal_ofReal hr.ennreal_ofReal]
  apply withDensity_congr_ae
  exact Eventually.of_forall fun q => (ENNReal.ofReal_mul (hnon q.1)).symm

private theorem finite_of_upper {α : Type*} [MeasurableSpace α] {ν νg : Measure α}
    [IsFiniteMeasure ν] {M : ℝ} (hUpper : νg ≤ ENNReal.ofReal M • ν) : IsFiniteMeasure νg := by
  constructor
  have h := Measure.le_iff.mp hUpper univ MeasurableSet.univ
  rw [Measure.smul_apply, smul_eq_mul] at h
  exact h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))

private abbrev pairGap {α : Type*} {V : Type*} [Sub V] [SMul ℝ V]
    (d : α × α → ℝ) (h : α → V) (q : α × α) := d q • (h q.2 - h q.1)

private theorem pair_gap_ae_eq {α : Type*} [MeasurableSpace α] {ν : Measure α} [SFinite ν]
    {V : Type*} [Sub V] [SMul ℝ V] (d : α × α → ℝ) {f g : α → V} (h : f =ᵐ[ν] g) :
    pairGap d f =ᵐ[ν.prod ν] pairGap d g := by
  have hfst := (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν)).ae h
  have hsnd := (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν)).ae h
  filter_upwards [hfst, hsnd] with q h₁ h₂
  change f q.1 = g q.1 at h₁
  change f q.2 = g q.2 at h₂
  change d q • (f q.2 - f q.1) = d q • (g q.2 - g q.1)
  rw [h₁, h₂]

private theorem trace_membership_transport {α : Type*} [MeasurableSpace α]
    {ν νg : Measure α} [SFinite ν]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fact (1 ≤ (3 : ℝ≥0∞))]
    (d : α × α → ℝ) (hAC : ν.prod ν ≪ νg.prod νg)
    (e₀ : Lp V 3 νg ≃L[ℝ] Lp V 3 ν) (e₁ : Lp V 3 (νg.prod νg) ≃L[ℝ] Lp V 3 (ν.prod ν))
    (h₀ : ∀ f : Lp V 3 νg, (fun x : α => e₀ f x) =ᵐ[ν] fun x => f x)
    (h₁ : ∀ f : Lp V 3 (νg.prod νg), (fun q : α × α => e₁ f q) =ᵐ[ν.prod ν] fun q => f q)
    (f : Lp V 3 νg × Lp V 3 (νg.prod νg))
    (hf : (fun q : α × α => f.2 q) =ᵐ[νg.prod νg] pairGap d (fun x : α => f.1 x)) :
    (fun q : α × α => e₁ f.2 q) =ᵐ[ν.prod ν] pairGap d (fun x : α => e₀ f.1 x) :=
  (h₁ f.2).trans ((hAC.ae_eq hf).trans (pair_gap_ae_eq d (h₀ f.1).symm))

private theorem trace_equiv {α : Type*} [MeasurableSpace α]
    {ν νg : Measure α} [SFinite ν] [SFinite νg]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fact (1 ≤ (3 : ℝ≥0∞))]
    (d : α × α → ℝ) (hAC : ν.prod ν ≪ νg.prod νg) (hACg : νg.prod νg ≪ ν.prod ν)
    (e₀ : Lp V 3 νg ≃L[ℝ] Lp V 3 ν) (e₁ : Lp V 3 (νg.prod νg) ≃L[ℝ] Lp V 3 (ν.prod ν))
    (h₀ : ∀ f : Lp V 3 νg, (fun x : α => e₀ f x) =ᵐ[ν] fun x => f x)
    (h₀g : ∀ f : Lp V 3 ν, (fun x : α => e₀.symm f x) =ᵐ[νg] fun x => f x)
    (h₁ : ∀ f : Lp V 3 (νg.prod νg), (fun q : α × α => e₁ f q) =ᵐ[ν.prod ν] fun q => f q)
    (h₁g : ∀ f : Lp V 3 (ν.prod ν), (fun q : α × α => e₁.symm f q) =ᵐ[νg.prod νg] fun q => f q)
    (T : Submodule ℝ (Lp V 3 ν × Lp V 3 (ν.prod ν)))
    (Tg : Submodule ℝ (Lp V 3 νg × Lp V 3 (νg.prod νg)))
    (hT : (T : Set (Lp V 3 ν × Lp V 3 (ν.prod ν))) = {a | (fun q : α × α => a.2 q) =ᵐ[ν.prod ν] pairGap d (fun x : α => a.1 x)})
    (hTg : (Tg : Set (Lp V 3 νg × Lp V 3 (νg.prod νg))) =
      {a | (fun q : α × α => a.2 q) =ᵐ[νg.prod νg] pairGap d (fun x : α => a.1 x)}) :
    ∃ sameTrace : Tg ≃L[ℝ] T,
      (∀ f : Tg, (sameTrace f).val = (e₀ f.val.1, e₁ f.val.2)) ∧
      (∀ f : T, (sameTrace.symm f).val = (e₀.symm f.val.1, e₁.symm f.val.2)) := by
  let E := e₀.prodCongr e₁
  have hTo (f : Lp V 3 νg × Lp V 3 (νg.prod νg)) (hf : f ∈ Tg) : E f ∈ T := by
    change f ∈ (Tg : Set _) at hf
    rw [hTg] at hf
    change E f ∈ (T : Set _)
    rw [hT]
    exact trace_membership_transport d hAC e₀ e₁ h₀ h₁ f hf
  have hFrom (f : Lp V 3 ν × Lp V 3 (ν.prod ν)) (hf : f ∈ T) : E.symm f ∈ Tg := by
    change f ∈ (T : Set _) at hf
    rw [hT] at hf
    change E.symm f ∈ (Tg : Set _)
    rw [hTg]
    exact trace_membership_transport d hACg e₀.symm e₁.symm h₀g h₁g f hf
  have hImage : Tg.map E.toLinearEquiv.toLinearMap = T := by
    apply le_antisymm
    · intro f hf
      obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hf
      exact hTo g hg
    · intro f hf
      exact Submodule.mem_map.mpr ⟨E.symm f, hFrom f hf, E.apply_symm_apply f⟩
  exact ⟨E.ofSubmodules Tg T hImage, fun _ => rfl, fun _ => rfl⟩

theorem the_same_unit_ball_metric_preserves_its_actual_weighted_lp_slots :
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V],
    let E4 := S4StereographicMetric.E4
    let B := Metric.ball (0 : E4) 1
    let S := ↥(Metric.sphere (0 : E4) 1)
    let μ := (volume : Measure E4).restrict B
    let σ : Measure S := (volume : Measure E4).toSphere
    letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    ∀ (ρ : E4 → ℝ) (β : S → ℝ) (mρ Mρ mβ Mβ : ℝ),
      Measurable ρ → Measurable β →
      0 < mρ → 0 < mβ → 0 ≤ Mρ → 0 ≤ Mβ →
      (∀ᵐ x ∂μ, mρ ≤ ρ x ∧ ρ x ≤ Mρ) →
      (∀ θ : S, mβ ≤ β θ ∧ β θ ≤ Mβ) →
      let μg := μ.withDensity (fun x => ENNReal.ofReal (ρ x))
      let σg := σ.withDensity (fun x => ENNReal.ofReal (β x))
      let U := Lp V 3 μ
      let Ug := Lp V 3 μg
      letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
      let U4 := Lp V 4 μ
      let Ug4 := Lp V 4 μg
      let B₀ := Lp V 3 σ
      let B₀g := Lp V 3 σg
      let B₁ := Lp V 3 (σ.prod σ)
      let B₁g := Lp V 3 (σg.prod σg)
      let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4))
      let gap := fun (h : S → V) (q : S × S) =>
        ((dS q.1 q.2) ^ (5 / 3 : ℝ))⁻¹ • (h q.2 - h q.1)
      σg.prod σg =
        (σ.prod σ).withDensity (fun q : S × S => ENNReal.ofReal (β q.1 * β q.2)) ∧
      ∃ (bulk : Ug ≃L[ℝ] U) (surf₀ : B₀g ≃L[ℝ] B₀) (surf₁ : B₁g ≃L[ℝ] B₁),
        (∀ f : Ug, (fun x : E4 => bulk f x) =ᵐ[μ] fun x => f x) ∧
        (∀ f : U, (fun x : E4 => bulk.symm f x) =ᵐ[μg] fun x => f x) ∧
        (∀ f : B₀g, (fun θ : S => surf₀ f θ) =ᵐ[σ] fun θ => f θ) ∧
        (∀ f : B₀, (fun θ : S => surf₀.symm f θ) =ᵐ[σg] fun θ => f θ) ∧
        (∀ f : B₁g, (fun q : S × S => surf₁ f q) =ᵐ[σ.prod σ] fun q => f q) ∧
        (∀ f : B₁, (fun q : S × S => surf₁.symm f q) =ᵐ[σg.prod σg] fun q => f q) ∧
        ‖bulk.toContinuousLinearMap‖ ≤ mρ⁻¹ ^ (1 / 3 : ℝ) ∧
        ‖bulk.symm.toContinuousLinearMap‖ ≤ Mρ ^ (1 / 3 : ℝ) ∧
        ‖surf₀.toContinuousLinearMap‖ ≤ mβ⁻¹ ^ (1 / 3 : ℝ) ∧
        ‖surf₀.symm.toContinuousLinearMap‖ ≤ Mβ ^ (1 / 3 : ℝ) ∧
        ‖surf₁.toContinuousLinearMap‖ ≤ (mβ ^ 2)⁻¹ ^ (1 / 3 : ℝ) ∧
        ‖surf₁.symm.toContinuousLinearMap‖ ≤ (Mβ ^ 2) ^ (1 / 3 : ℝ) ∧
        (∃ bulk₄ : Ug4 ≃L[ℝ] U4,
          (∀ f : Ug4, (fun x : E4 => bulk₄ f x) =ᵐ[μ] fun x => f x) ∧
          (∀ f : U4, (fun x : E4 => bulk₄.symm f x) =ᵐ[μg] fun x => f x) ∧
          ‖bulk₄.toContinuousLinearMap‖ ≤ mρ⁻¹ ^ (1 / 4 : ℝ) ∧
          ‖bulk₄.symm.toContinuousLinearMap‖ ≤ Mρ ^ (1 / 4 : ℝ)) ∧
        ∀ (Trace : Submodule ℝ (B₀ × B₁)) (Traceg : Submodule ℝ (B₀g × B₁g)),
          (Trace : Set (B₀ × B₁)) =
            {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] gap (fun θ : S => a.1 θ)} →
          (Traceg : Set (B₀g × B₁g)) =
            {a | (fun q : S × S => a.2 q) =ᵐ[σg.prod σg] gap (fun θ : S => a.1 θ)} →
          ∃ sameTrace : Traceg ≃L[ℝ] Trace,
            (∀ f : Traceg, (sameTrace f).val = (surf₀ f.val.1, surf₁ f.val.2)) ∧
            (∀ f : Trace, (sameTrace.symm f).val = (surf₀.symm f.val.1, surf₁.symm f.val.2)) := by
  dsimp only
  intro V _ _ _ ρ β mρ Mρ mβ Mβ hρ hβ hmρ hmβ hMρ hMβ hρRange hβRange
  let : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  let μg := μ.withDensity (fun x => ENNReal.ofReal (ρ x))
  let σg := σ.withDensity (fun θ => ENNReal.ofReal (β θ))
  let d := fun q : Sphere × Sphere =>
    (Real.arccos (inner ℝ (q.1 : E4) (q.2 : E4)) ^ (5 / 3 : ℝ))⁻¹
  have hβNon (θ : Sphere) : 0 ≤ β θ := hmβ.le.trans (hβRange θ).1
  have hProd : σg.prod σg =
      (σ.prod σ).withDensity (fun q : Sphere × Sphere => ENNReal.ofReal (β q.1 * β q.2)) :=
    pair_density σ β hβ hβNon
  have hpairRange : ∀ᵐ q ∂σ.prod σ, mβ ^ 2 ≤ β q.1 * β q.2 ∧ β q.1 * β q.2 ≤ Mβ ^ 2 := by
    apply Eventually.of_forall
    intro q
    rw [pow_two, pow_two]
    exact ⟨mul_le_mul (hβRange q.1).1 (hβRange q.2).1 hmβ.le (hβNon q.1),
      mul_le_mul (hβRange q.1).2 (hβRange q.2).2 (hβNon q.2) hMβ⟩
  have hmPair : 0 < mβ ^ 2 := pow_pos hmβ _
  have hMPair : 0 ≤ Mβ ^ 2 := sq_nonneg _
  obtain ⟨hμLower, hμUpper⟩ := density_comparison μ ρ hmρ hρRange
  obtain ⟨hσLower, hσUpper⟩ := density_comparison σ β hmβ (Eventually.of_forall hβRange)
  have hPair := density_comparison (σ.prod σ) (fun q => β q.1 * β q.2) hmPair hpairRange
  rw [← hProd] at hPair
  obtain ⟨hPairLower, hPairUpper⟩ := hPair
  let : IsFiniteMeasure σg := finite_of_upper (νg := σg) hσUpper
  obtain ⟨bulk, hBulk, hBulkg, hBulkN, hBulkgN⟩ :=
    compare_lp (V := V) 3 hmρ hMρ hμLower hμUpper
  obtain ⟨surf₀, hSurf₀, hSurf₀g, hSurf₀N, hSurf₀gN⟩ :=
    compare_lp (V := V) 3 hmβ hMβ hσLower hσUpper
  obtain ⟨surf₁, hSurf₁, hSurf₁g, hSurf₁N, hSurf₁gN⟩ :=
    compare_lp (V := V) 3 hmPair hMPair hPairLower hPairUpper
  obtain ⟨bulk₄, hBulk₄, hBulk₄g, hBulk₄N, hBulk₄gN⟩ :=
    compare_lp (V := V) 4 hmρ hMρ hμLower hμUpper
  have hThree : (3 : ℝ≥0∞).toReal = 3 := by norm_num
  have hFour : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  simp only [hThree] at hBulkN hBulkgN hSurf₀N hSurf₀gN hSurf₁N hSurf₁gN
  simp only [hFour] at hBulk₄N hBulk₄gN
  refine ⟨hProd, bulk, surf₀, surf₁, hBulk, hBulkg, hSurf₀, hSurf₀g, hSurf₁, hSurf₁g,
    hBulkN, hBulkgN, hSurf₀N, hSurf₀gN, hSurf₁N, hSurf₁gN,
    ⟨bulk₄, hBulk₄, hBulk₄g, hBulk₄N, hBulk₄gN⟩, ?_⟩
  intro T Tg hT hTg
  exact trace_equiv d (Measure.absolutelyContinuous_of_le_smul hPairLower)
    (Measure.absolutelyContinuous_of_le_smul hPairUpper) surf₀ surf₁ hSurf₀ hSurf₀g hSurf₁ hSurf₁g T Tg hT hTg

#print axioms the_same_unit_ball_metric_preserves_its_actual_weighted_lp_slots

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricPreservesItsActualWeightedLpSlots
