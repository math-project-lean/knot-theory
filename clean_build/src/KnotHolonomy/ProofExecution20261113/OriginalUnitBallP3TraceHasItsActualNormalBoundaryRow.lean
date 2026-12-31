import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3TraceHasItsActualBoundaryMultiplier

noncomputable section
open Filter Set MeasureTheory Function
open scoped Topology ENNReal NNReal InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 4000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3TraceHasItsActualNormalBoundaryRow

universe u

private def signed_row {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (mul : Fin 4 → T →L[ℝ] T) : (Fin 4 → T) →L[ℝ] T :=
  -∑ i : Fin 4, (mul i).comp (ContinuousLinearMap.proj i)

private theorem signed_row_apply {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (mul : Fin 4 → T →L[ℝ] T) (τ : Fin 4 → T) :
    signed_row mul τ = -(∑ i : Fin 4, mul i (τ i)) := by
  simp [signed_row]

private theorem signed_row_bound {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (mul : Fin 4 → T →L[ℝ] T) (K : ℝ) (hK : 0 ≤ K) (hm : ∀ i, ‖mul i‖ ≤ K) :
    ‖signed_row mul‖ ≤ 4 * K := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro τ
  rw [signed_row_apply, norm_neg]
  calc
    _ ≤ ∑ i : Fin 4, ‖mul i (τ i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 4, K * ‖τ‖ := Finset.sum_le_sum fun i _ => calc
      _ ≤ ‖mul i‖ * ‖τ i‖ := (mul i).le_opNorm _
      _ ≤ K * ‖τ‖ :=
        mul_le_mul (hm i) (norm_le_pi_norm τ i) (norm_nonneg _) hK
    _ = (4 * K) * ‖τ‖ := by simp [mul_assoc]

private theorem lp_negative_sum_ae {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    {μ : Measure X} (a : Fin 4 → Lp V 3 μ) (f : Fin 4 → X → V)
    (h : ∀ i, ⇑(a i) =ᵐ[μ] f i) :
    (fun x : X => (-∑ i : Fin 4, a i) x) =ᵐ[μ] fun x => -(∑ i : Fin 4, f i x) := by
  have hsum := Lp.coeFn_fun_finsetSum Finset.univ a
  have hterm := eventually_all.2 h
  refine (Lp.coeFn_neg _).trans ?_
  filter_upwards [hsum, hterm] with x h₁ h₂
  change -(∑ i : Fin 4, a i) x = -(∑ i : Fin 4, f i x)
  rw [h₁]
  simp only [h₂]

theorem the_same_unit_ball_p3_trace_has_its_actual_normal_boundary_row :
∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V],
    let E4 := S4StereographicMetric.E4
    let S := ↥(Metric.sphere (0 : E4) 1)
    let σ : Measure S := (volume : Measure E4).toSphere
    letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    let B₀ := Lp V 3 σ
    let B₁ := Lp V 3 (σ.prod σ)
    let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4))
    let gap := fun (h : S → V) (q : S × S) =>
      ((dS q.1 q.2) ^ (5 / 3 : ℝ))⁻¹ • (h q.2 - h q.1)
    ∀ (Trace : Submodule ℝ (B₀ × B₁)),
      (Trace : Set (B₀ × B₁)) =
        {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] gap (fun x : S => a.1 x)} →
      ∀ C : ℝ, 0 < C →
      (∀ x y : S, dist (x : E4) (y : E4) ≤ dS x y) →
      (∀ x : S, Integrable (fun y : S => ((dS x y) ^ 2)⁻¹) σ ∧
        (∫ y : S, ((dS x y) ^ 2)⁻¹ ∂σ) ≤ C) →
      let bounds := fun (w : Fin 4 → S → ℝ) (M L : ℝ) =>
        0 ≤ M ∧ 0 ≤ L ∧ (∀ i x, |w i x| ≤ M) ∧
          ∀ i x y, |w i y - w i x| ≤ L * dS x y
      let Coeff := {w : Fin 4 → S → ℝ //
        (∀ i, Measurable (w i)) ∧ ∃ M L : ℝ, bounds w M L}
      let coeffEuclid := fun (i : Fin 4) (x : S) => (x : E4) i
      ∃ (euclid : Coeff) (normal : Coeff → (Fin 4 → Trace) →L[ℝ] Trace),
        euclid.val = coeffEuclid ∧
        ‖normal euclid‖ ≤ 4 * (2 + C ^ (1 / 3 : ℝ)) ∧
        (∀ (w : Coeff) (M L : ℝ), bounds w.val M L →
          ‖normal w‖ ≤ 4 * (2 * M + L * C ^ (1 / 3 : ℝ))) ∧
        (∀ (w : Coeff) (τ : Fin 4 → Trace),
          (fun x : S => (normal w τ).val.1 x) =ᵐ[σ]
            fun x => -(∑ i : Fin 4, w.val i x • (τ i).val.1 x)) ∧
        (∀ (w : Coeff) (τ : Fin 4 → Trace),
          (fun q : S × S => (normal w τ).val.2 q) =ᵐ[σ.prod σ]
            fun q => -(∑ i : Fin 4, (w.val i q.2 • (τ i).val.2 q +
              ((w.val i q.2 - w.val i q.1) *
                ((dS q.1 q.2) ^ (5 / 3 : ℝ))⁻¹) • (τ i).val.1 q.1))) ∧
        ∀ (w w' : Coeff) (M L : ℝ),
          bounds (fun i x => w.val i x - w'.val i x) M L →
          ‖normal w - normal w'‖ ≤ 4 * (2 * M + L * C ^ (1 / 3 : ℝ)) := by
  intro V _ _ _ E4 S σ B₀ B₁ dS gap Trace hTrace C hC hChord hKernel bounds Coeff coeffEuclid
  let : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let first : Trace →ₗ[ℝ] B₀ := (LinearMap.fst ℝ B₀ B₁).comp Trace.subtype
  let second : Trace →ₗ[ℝ] B₁ := (LinearMap.snd ℝ B₀ B₁).comp Trace.subtype
  have trace_ext {a b : Trace} (h : (fun x : S => a.val.1 x) =ᵐ[σ] fun x => b.val.1 x) :
      a = b := by
    have hFirst : a.val.1 = b.val.1 := Lp.ext h
    have ha : a.val ∈ (Trace : Set (B₀ × B₁)) := a.property
    have hb : b.val ∈ (Trace : Set (B₀ × B₁)) := b.property
    rw [hTrace] at ha hb
    change (fun q : S × S => a.val.2 q) =ᵐ[σ.prod σ] gap (fun x => a.val.1 x) at ha
    change (fun q : S × S => b.val.2 q) =ᵐ[σ.prod σ] gap (fun x => b.val.1 x) at hb
    rw [hFirst] at ha
    exact Subtype.ext (Prod.ext hFirst (Lp.ext (ha.trans hb.symm)))
  have hasMul (w : Fin 4 → S → ℝ) (hm : ∀ i, Measurable (w i))
      (M L : ℝ) (h : bounds w M L) (i : Fin 4) :=
    KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3TraceHasItsActualBoundaryMultiplier.the_same_unit_ball_p3_trace_has_its_actual_boundary_multiplier V Trace hTrace (w i) M L C
      h.1 h.2.1 hC (hm i) (h.2.2.1 i) (h.2.2.2 i) hKernel
  let mul (w : Fin 4 → S → ℝ) (hm : ∀ i, Measurable (w i))
      (M L : ℝ) (h : bounds w M L) (i : Fin 4) : Trace →L[ℝ] Trace :=
    (hasMul w hm M L h i).choose
  let row (w : Fin 4 → S → ℝ) (hm : ∀ i, Measurable (w i))
      (M L : ℝ) (h : bounds w M L) : (Fin 4 → Trace) →L[ℝ] Trace :=
    signed_row (mul w hm M L h)
  have row_bound (w : Fin 4 → S → ℝ) (hm : ∀ i, Measurable (w i))
      (M L : ℝ) (h : bounds w M L) : ‖row w hm M L h‖ ≤ 4 * (2 * M + L * C ^ (1 / 3 : ℝ)) := by
    apply signed_row_bound
    · exact add_nonneg (mul_nonneg (by norm_num) h.1) (mul_nonneg h.2.1 (Real.rpow_nonneg hC.le _))
    · exact fun i => (hasMul w hm M L h i).choose_spec.1
  have row_first (w : Fin 4 → S → ℝ) (hm : ∀ i, Measurable (w i))
      (M L : ℝ) (h : bounds w M L) (τ : Fin 4 → Trace) :
      (fun x : S => (row w hm M L h τ).val.1 x) =ᵐ[σ]
        fun x => -(∑ i : Fin 4, w i x • (τ i).val.1 x) := by
    change ⇑(first (signed_row (mul w hm M L h) τ)) =ᵐ[σ] _
    rw [signed_row_apply, map_neg, map_sum]
    exact lp_negative_sum_ae _ _ fun i => ((hasMul w hm M L h i).choose_spec.2 (τ i)).1
  have row_second (w : Fin 4 → S → ℝ) (hm : ∀ i, Measurable (w i))
      (M L : ℝ) (h : bounds w M L) (τ : Fin 4 → Trace) :
      (fun q : S × S => (row w hm M L h τ).val.2 q) =ᵐ[σ.prod σ]
        fun q => -(∑ i : Fin 4, (w i q.2 • (τ i).val.2 q +
          ((w i q.2 - w i q.1) * ((dS q.1 q.2) ^ (5 / 3 : ℝ))⁻¹) • (τ i).val.1 q.1)) := by
    change ⇑(second (signed_row (mul w hm M L h) τ)) =ᵐ[σ.prod σ] _
    rw [signed_row_apply, map_neg, map_sum]
    exact lp_negative_sum_ae _ _ fun i => ((hasMul w hm M L h i).choose_spec.2 (τ i)).2
  let normal (w : Coeff) : (Fin 4 → Trace) →L[ℝ] Trace :=
    row w.val w.property.1 w.property.2.choose w.property.2.choose_spec.choose
      w.property.2.choose_spec.choose_spec
  have normal_first (w : Coeff) (τ : Fin 4 → Trace) :
      (fun x : S => (normal w τ).val.1 x) =ᵐ[σ]
        fun x => -(∑ i : Fin 4, w.val i x • (τ i).val.1 x) :=
    row_first w.val w.property.1 w.property.2.choose w.property.2.choose_spec.choose
      w.property.2.choose_spec.choose_spec τ
  have normal_second (w : Coeff) (τ : Fin 4 → Trace) :
      (fun q : S × S => (normal w τ).val.2 q) =ᵐ[σ.prod σ]
        fun q => -(∑ i : Fin 4, (w.val i q.2 • (τ i).val.2 q +
          ((w.val i q.2 - w.val i q.1) * ((dS q.1 q.2) ^ (5 / 3 : ℝ))⁻¹) • (τ i).val.1 q.1)) :=
    row_second w.val w.property.1 w.property.2.choose w.property.2.choose_spec.choose
      w.property.2.choose_spec.choose_spec τ
  have normal_bound (w : Coeff) (M L : ℝ) (h : bounds w.val M L) :
      ‖normal w‖ ≤ 4 * (2 * M + L * C ^ (1 / 3 : ℝ)) := by
    have heq : normal w = row w.val w.property.1 M L h := by
      apply ContinuousLinearMap.ext
      intro τ
      exact trace_ext ((normal_first w τ).trans (row_first w.val w.property.1 M L h τ).symm)
    rw [heq]
    exact row_bound w.val w.property.1 M L h
  have euclid_measurable (i : Fin 4) : Measurable (coeffEuclid i) :=
    ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) i).continuous.comp continuous_subtype_val).measurable
  have euclid_bounds : bounds coeffEuclid 1 1 := by
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · intro i x
      have hn : ‖(x : E4)‖ = 1 := by
        simpa only [Metric.mem_sphere, dist_zero_right] using x.property
      have hi := PiLp.norm_apply_le (x : E4) i
      rw [hn] at hi
      exact hi
    · intro i x y
      simpa only [one_mul] using calc
        |coeffEuclid i y - coeffEuclid i x| ≤ ‖(y : E4) - (x : E4)‖ :=
          PiLp.norm_apply_le ((y : E4) - (x : E4)) i
        _ = dist (y : E4) (x : E4) := (dist_eq_norm _ _).symm
        _ = dist (x : E4) (y : E4) := dist_comm _ _
        _ ≤ dS x y := hChord x y
  let euclid : Coeff := ⟨coeffEuclid, euclid_measurable, ⟨1, 1, euclid_bounds⟩⟩
  refine ⟨euclid, normal, rfl, ?_, normal_bound, normal_first, normal_second, ?_⟩
  · simpa only [mul_one, one_mul] using normal_bound euclid 1 1 euclid_bounds
  intro w w' M L h
  let Δ : Fin 4 → S → ℝ := fun i x => w.val i x - w'.val i x
  have hMeas (i : Fin 4) : Measurable (Δ i) := (w.property.1 i).sub (w'.property.1 i)
  have heq : normal w - normal w' = row Δ hMeas M L h := by
    apply ContinuousLinearMap.ext
    intro τ
    apply trace_ext
    have hSub : ⇑(first ((normal w - normal w') τ)) =ᵐ[σ]
        fun x => first (normal w τ) x - first (normal w' τ) x := by
      rw [sub_apply, map_sub]
      exact Lp.coeFn_sub _ _
    filter_upwards [hSub, normal_first w τ, normal_first w' τ, row_first Δ hMeas M L h τ]
      with x hSubx hw hw' hΔ
    change first (normal w τ) x = _ at hw
    change first (normal w' τ) x = _ at hw'
    change first ((normal w - normal w') τ) x = (row Δ hMeas M L h τ).val.1 x
    rw [hSubx, hw, hw', hΔ]
    simp only [Δ, sub_smul, Finset.sum_sub_distrib]
    abel
  rw [heq]
  exact row_bound Δ hMeas M L h

#print axioms the_same_unit_ball_p3_trace_has_its_actual_normal_boundary_row

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3TraceHasItsActualNormalBoundaryRow
