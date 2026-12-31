import KnotHolonomy.ProofExecution20261113.OriginalOneActualUnperturbedCutGivesDiscreteEnergyDecay

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 197000
set_option synthInstance.maxHeartbeats 8200000
set_option synthInstance.maxSize 8800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1660000000

open Set Filter MeasureTheory
open scoped Topology ENNReal
open KnotHolonomy.ProofExecution20261113.OriginalOneActualUnperturbedCutGivesDiscreteEnergyDecay

namespace KnotHolonomy.ProofExecution20261113.OriginalFixedEndpointLimitsGiveTheSameGeometricPhysicalTail

universe u

/-- The approximating cores can be chosen separately at each fixed pair
of endpoints. The conclusion uses a single ratio for the entire family. -/
theorem fixed_endpoint_limits_give_the_same_geometric_physical_tail :
  ∀ (ν : ℕ), 0 < ν → ∀ (phase : ℝ) (C ε : Bool → ℝ),
    (∀ e, 0 ≤ C e) → (∀ e, 0 < ε e) →
    let K := 1 + 8 / 3 * (C true + C false)
    let q := K / (1 + K)
    0 < q ∧ q < 1 ∧ ∃ θ : ℝ, 0 < θ ∧
    ∀ {Y : Bool → Type u} [∀ e, MeasurableSpace (Y e)]
      (μ : ∀ e, Measure (Y e)) [∀ e, SFinite (μ e)]
      {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (T : ℕ → ℝ → ℝ) (R₀ : ℝ), 2 ≤ R₀ →
      (∀ j, ∀ r ≥ R₀, ∃ Tₙ Qₙ : ℕ → ℝ → ℝ, ∃ P : ℕ → ℝ,
        Tendsto P atTop (𝓝 0) ∧
        Tendsto (fun n => Tₙ n r) atTop (𝓝 (T j r)) ∧
        Tendsto (fun n => Tₙ n (r + 1)) atTop (𝓝 (T j (r + 1))) ∧
        ∀ᶠ n in atTop, ∃ (f : ∀ e, ℝ × Y e → ℝ) (R : ∀ e, ℝ → Lp E 2 (μ e) → Prop),
          (∀ e, Integrable (f e) (((volume : Measure ℝ).restrict (Ioi 1)).prod (μ e))) ∧
          (∀ e, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi 1)), 1 < t →
            ∃ U : Lp E 2 (μ e), R e t U ∧ ∀ᵐ y ∂μ e, ‖U y‖ ^ 2 ≤ f e (t,y)) ∧
          let D := fun e (s : ℝ) => ∫ y, f e (s,y) ∂μ e
          AntitoneOn (Tₙ n) (Ici r) ∧
          (∀ s ≥ r, 0 ≤ Tₙ n s ∧ Qₙ n s ≤ Tₙ n s ∧ Tₙ n s ≤ Qₙ n s + P n) ∧
          0 ≤ P n ∧ P n < θ ∧ Tₙ n r < θ ∧
          (∫ s in Ioc r (r + 1), D false s + D true s) = Tₙ n r - Tₙ n (r + 1) ∧
          (∀ t ∈ Ioc r (r + 1), ∀ U : ∀ e, Lp E 2 (μ e),
            (∀ e, R e t (U e)) → (∀ e, ‖U e‖ < ε e) →
            ∃ J : Bool → ℝ, (∀ e, |J e| ≤ 8 / 3 * C e * ‖U e‖ ^ 2) ∧
              ∃ σ z : ℤ, |σ| ≤ 1 ∧ Qₙ n t - J true + J false =
                2 * Real.pi ^ 2 * ((σ : ℝ) * phase + 2 * (z : ℝ) / (ν : ℝ)))) →
      ∀ j, (∀ r ≥ R₀, T j (r + 1) ≤ q * T j r) ∧
        ∀ m : ℕ, T j (R₀ + (m : ℝ)) ≤ q ^ m * T j R₀ := by
  intro ν hν phase C ε hC hε K q
  obtain ⟨hq, hq', θ, hθ, hstep⟩ :=
    one_actual_unperturbed_cut_gives_discrete_energy_decay.{u} ν hν phase C ε hC hε
  refine ⟨hq, hq', θ, hθ, ?_⟩
  intro Y _ μ _ E _ _ _ T R₀ hR₀ hcores j
  have hreal (r : ℝ) (hr : R₀ ≤ r) : T j (r + 1) ≤ q * T j r := by
    obtain ⟨Tₙ, Qₙ, P, hP, hleft, hright, hdata⟩ := hcores j r hr
    have hevent : ∀ᶠ n in atTop, Tₙ n (r + 1) ≤ q * Tₙ n r + P n / (1 + K) := by
      filter_upwards [hdata] with n hn
      obtain ⟨f, R, hf, hp, hmono, hb, hP0, hPθ, hTθ, hdrop, hcut⟩ := hn
      exact (hstep μ f R r (hR₀.trans hr) hf hp (Tₙ n) (Qₙ n) (P n)
        hmono hb hP0 hPθ hTθ hdrop hcut).2
    have hlimit : Tendsto (fun n => q * Tₙ n r + P n / (1 + K)) atTop
        (𝓝 (q * T j r)) := by
      simpa only [zero_div, add_zero] using
        (hleft.const_mul q).add (hP.div_const (1 + K))
    exact le_of_tendsto_of_tendsto hright hlimit hevent
  refine ⟨hreal, ?_⟩
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hr : R₀ ≤ R₀ + (m : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg m)
    rw [Nat.cast_succ, ← add_assoc]
    calc
      _ ≤ q * T j (R₀ + (m : ℝ)) := hreal _ hr
      _ ≤ q * (q ^ m * T j R₀) := mul_le_mul_of_nonneg_left ih hq.le
      _ = q ^ (m + 1) * T j R₀ := by rw [pow_succ', mul_assoc]

private theorem checkedExpected :
  ∀ (ν : ℕ), 0 < ν → ∀ (phase : ℝ) (C ε : Bool → ℝ),
    (∀ e, 0 ≤ C e) → (∀ e, 0 < ε e) →
    let K := 1 + 8 / 3 * (C true + C false)
    let q := K / (1 + K)
    0 < q ∧ q < 1 ∧ ∃ θ : ℝ, 0 < θ ∧
    ∀ {Y : Bool → Type u} [∀ e, MeasurableSpace (Y e)]
      (μ : ∀ e, Measure (Y e)) [∀ e, SFinite (μ e)]
      {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (T : ℕ → ℝ → ℝ) (R₀ : ℝ), 2 ≤ R₀ →
      (∀ j, ∀ r ≥ R₀, ∃ Tₙ Qₙ : ℕ → ℝ → ℝ, ∃ P : ℕ → ℝ,
        Tendsto P atTop (𝓝 0) ∧
        Tendsto (fun n => Tₙ n r) atTop (𝓝 (T j r)) ∧
        Tendsto (fun n => Tₙ n (r + 1)) atTop (𝓝 (T j (r + 1))) ∧
        ∀ᶠ n in atTop, ∃ (f : ∀ e, ℝ × Y e → ℝ) (R : ∀ e, ℝ → Lp E 2 (μ e) → Prop),
          (∀ e, Integrable (f e) (((volume : Measure ℝ).restrict (Ioi 1)).prod (μ e))) ∧
          (∀ e, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi 1)), 1 < t →
            ∃ U : Lp E 2 (μ e), R e t U ∧ ∀ᵐ y ∂μ e, ‖U y‖ ^ 2 ≤ f e (t,y)) ∧
          let D := fun e (s : ℝ) => ∫ y, f e (s,y) ∂μ e
          AntitoneOn (Tₙ n) (Ici r) ∧
          (∀ s ≥ r, 0 ≤ Tₙ n s ∧ Qₙ n s ≤ Tₙ n s ∧ Tₙ n s ≤ Qₙ n s + P n) ∧
          0 ≤ P n ∧ P n < θ ∧ Tₙ n r < θ ∧
          (∫ s in Ioc r (r + 1), D false s + D true s) = Tₙ n r - Tₙ n (r + 1) ∧
          (∀ t ∈ Ioc r (r + 1), ∀ U : ∀ e, Lp E 2 (μ e),
            (∀ e, R e t (U e)) → (∀ e, ‖U e‖ < ε e) →
            ∃ J : Bool → ℝ, (∀ e, |J e| ≤ 8 / 3 * C e * ‖U e‖ ^ 2) ∧
              ∃ σ z : ℤ, |σ| ≤ 1 ∧ Qₙ n t - J true + J false =
                2 * Real.pi ^ 2 * ((σ : ℝ) * phase + 2 * (z : ℝ) / (ν : ℝ)))) →
      ∀ j, (∀ r ≥ R₀, T j (r + 1) ≤ q * T j r) ∧
        ∀ m : ℕ, T j (R₀ + (m : ℝ)) ≤ q ^ m * T j R₀ := fixed_endpoint_limits_give_the_same_geometric_physical_tail.{u}

end KnotHolonomy.ProofExecution20261113.OriginalFixedEndpointLimitsGiveTheSameGeometricPhysicalTail
