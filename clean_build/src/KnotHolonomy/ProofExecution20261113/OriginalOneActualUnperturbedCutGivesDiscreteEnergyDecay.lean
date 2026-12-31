import KnotHolonomy.ProofExecution20261113.OriginalClassifiedChargedEscapeHasSmallCommonTimesInEveryFarBand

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
open KnotHolonomy.ProofExecution20261113.OriginalClassifiedChargedEscapeHasSmallCommonTimesInEveryFarBand
open private common_band_time_with_baseline from KnotHolonomy.ProofExecution20261113.OriginalClassifiedChargedEscapeHasSmallCommonTimesInEveryFarBand

namespace KnotHolonomy.ProofExecution20261113.OriginalOneActualUnperturbedCutGivesDiscreteEnergyDecay

universe u

/-- Isolate the value zero even when several different indices realize it. -/
private theorem finite_charge_gap (S : Finset (ℤ × ℤ)) (g : ℤ × ℤ → ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ p ∈ S, |g p| < d → g p = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨1, one_pos, by simp⟩
  | @insert p S _ ih =>
    obtain ⟨d, hd, hgap⟩ := ih
    by_cases hp : g p = 0
    · refine ⟨d, hd, ?_⟩
      intro q hq hsmall
      rcases Finset.mem_insert.mp hq with rfl | hmem
      · exact hp
      · exact hgap q hmem hsmall
    · refine ⟨min d |g p|, lt_min hd (abs_pos.mpr hp), ?_⟩
      intro q hq hsmall
      rcases Finset.mem_insert.mp hq with rfl | hmem
      · exact False.elim ((lt_irrefl _) (lt_min_iff.mp hsmall).2)
      · exact hgap q hmem (lt_min_iff.mp hsmall).1

/-- In the unit window only a finite interval of charge indices can occur.
The phase need not be rational, and no lower bound on its size is used. -/
private theorem bounded_second_charge (ν : ℕ) (hν : 0 < ν) (phase : ℝ)
    (σ z : ℤ) (hσ : |σ| ≤ 1)
    (hu : |2 * Real.pi ^ 2 * ((σ : ℝ) * phase + 2 * (z : ℝ) / (ν : ℝ))| ≤ 1) :
    |(z : ℝ)| ≤ (1 / (2 * Real.pi ^ 2) + |phase|) * (ν : ℝ) / 2 := by
  have hν' : 0 < (ν : ℝ) := by exact_mod_cast hν
  have hpi : 0 < 2 * Real.pi ^ 2 := by positivity
  have hσ' : |(σ : ℝ)| ≤ 1 := by exact_mod_cast hσ
  have hphase : |(σ : ℝ) * phase| ≤ |phase| := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hσ' (abs_nonneg phase)
  have hsum :
      |(σ : ℝ) * phase + 2 * (z : ℝ) / (ν : ℝ)| ≤ 1 / (2 * Real.pi ^ 2) := by
    rw [abs_mul, abs_of_pos hpi] at hu
    rw [le_div_iff₀ hpi, mul_comm _ (2 * Real.pi ^ 2)]
    exact hu
  have hz : |2 * (z : ℝ) / (ν : ℝ)| ≤ 1 / (2 * Real.pi ^ 2) + |phase| := by
    calc
      _ = |((σ : ℝ) * phase + 2 * (z : ℝ) / (ν : ℝ)) - (σ : ℝ) * phase| := by
        rw [add_sub_cancel_left]
      _ ≤ _ := (abs_sub _ _).trans (add_le_add hsum hphase)
  rw [abs_div, abs_of_pos hν', abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hz
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
  exact (div_le_iff₀ hν').mp hz

private theorem full_charge_gap (ν : ℕ) (hν : 0 < ν) (phase : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (σ z : ℤ), |σ| ≤ 1 →
        |2 * Real.pi ^ 2 * ((σ : ℝ) * phase + 2 * (z : ℝ) / (ν : ℝ))| < δ →
        2 * Real.pi ^ 2 * ((σ : ℝ) * phase + 2 * (z : ℝ) / (ν : ℝ)) = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 / (2 * Real.pi ^ 2) + |phase|) * (ν : ℝ) / 2)
  let S : Finset (ℤ × ℤ) :=
    (Finset.Icc (-1 : ℤ) 1).product (Finset.Icc (-(N : ℤ)) (N : ℤ))
  let g : ℤ × ℤ → ℝ := fun p =>
    2 * Real.pi ^ 2 * ((p.1 : ℝ) * phase + 2 * (p.2 : ℝ) / (ν : ℝ))
  obtain ⟨d, hd, hgap⟩ := finite_charge_gap S g
  refine ⟨min 1 d, lt_min one_pos hd, ?_⟩
  intro σ z hσ hu
  obtain ⟨hunit, hsmall⟩ := lt_min_iff.mp hu
  have hz := (bounded_second_charge ν hν phase σ z hσ hunit.le).trans hN.le
  have hz' : |z| ≤ (N : ℤ) := by exact_mod_cast hz
  have hmem : (σ,z) ∈ S :=
    Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr (abs_le.mp hσ), Finset.mem_Icc.mpr (abs_le.mp hz')⟩
  exact hgap (σ,z) hmem hsmall

/-- Choose before the measures, slices and radius. The same positive threshold
works for the two different small-slice radii and the signed cut error. -/
private theorem choose_cut_threshold (ε : Bool → ℝ) (hε : ∀ e, 0 < ε e)
    (K δ : ℝ) (hK : 0 < K) (hδ : 0 < δ) :
    ∃ θ : ℝ, 0 < θ ∧ (∀ e, θ ≤ ε e ^ 2) ∧ K * θ < δ := by
  have hden : 0 < K + 1 := by linarith
  let θ := min (min (ε true ^ 2) (ε false ^ 2)) (δ / (K + 1))
  have hθ : 0 < θ :=
    lt_min (lt_min (pow_pos (hε true) 2) (pow_pos (hε false) 2)) (div_pos hδ hden)
  have hsmall : θ ≤ min (ε true ^ 2) (ε false ^ 2) := min_le_left _ _
  refine ⟨θ, hθ, ?_, ?_⟩
  · intro e
    cases e
    · exact hsmall.trans (min_le_right _ _)
    · exact hsmall.trans (min_le_left _ _)
  · have hmul := (le_div_iff₀ hden).mp (show θ ≤ δ / (K + 1) from min_le_right _ _)
    calc
      K * θ < (K + 1) * θ := mul_lt_mul_of_pos_right (lt_add_one K) hθ
      _ = θ * (K + 1) := mul_comm _ _
      _ ≤ δ := hmul

/-- Control both signed boundary terms by one and the same energy drop. -/
private theorem joint_boundary_bound (C : Bool → ℝ) (hC : ∀ e, 0 ≤ C e)
    (D : ℝ) (J W : Bool → ℝ)
    (hJ : ∀ e, |J e| ≤ 8 / 3 * C e * W e ^ 2) (hW : ∀ e, W e ^ 2 ≤ D) :
    |J true - J false| ≤ (1 + 8 / 3 * (C true + C false) - 1) * D := by
  have hend (e : Bool) : |J e| ≤ 8 / 3 * C e * D :=
    (hJ e).trans (mul_le_mul_of_nonneg_left (hW e)
      (mul_nonneg (by norm_num) (hC e)))
  calc
    _ ≤ |J true| + |J false| := abs_sub _ _
    _ ≤ 8 / 3 * C true * D + 8 / 3 * C false * D := add_le_add (hend true) (hend false)
    _ = _ := by ring

private theorem signed_cut_bound (ν : ℕ) (phase K δ θ D Q : ℝ)
    (hgap : ∀ (σ z : ℤ), |σ| ≤ 1 →
      |2 * Real.pi ^ 2 * ((σ : ℝ) * phase + 2 * (z : ℝ) / (ν : ℝ))| < δ →
      2 * Real.pi ^ 2 * ((σ : ℝ) * phase + 2 * (z : ℝ) / (ν : ℝ)) = 0)
    (hK : 1 ≤ K) (hθ : K * θ < δ) (hD : D < θ) (hQ : |Q| < θ)
    (J : Bool → ℝ) (hJ : |J true - J false| ≤ (K - 1) * D)
    (hcharge : ∃ σ z : ℤ, |σ| ≤ 1 ∧
      Q - J true + J false = 2 * Real.pi ^ 2 * ((σ : ℝ) * phase + 2 * (z : ℝ) / (ν : ℝ))) :
    |Q| ≤ (K - 1) * D := by
  obtain ⟨σ, z, hσ, heq⟩ := hcharge
  have hscaled := mul_le_mul_of_nonneg_left hD.le (sub_nonneg.mpr hK)
  have hsmall : |Q - J true + J false| < δ := by
    calc
      _ = |Q - (J true - J false)| := by
        rw [show Q - J true + J false = Q - (J true - J false) by ring]
      _ ≤ |Q| + |J true - J false| := abs_sub _ _
      _ < θ + (K - 1) * θ := add_lt_add_of_lt_of_le hQ (hJ.trans hscaled)
      _ = K * θ := by ring
      _ < δ := hθ
  rw [heq] at hsmall
  have hzero := heq.trans (hgap σ z hσ hsmall)
  have hread : Q = J true - J false := by linarith only [hzero]
  rw [hread]
  exact hJ

/-- Use the monotone unsigned tail to control both the signed readout at
the cut and the actual difference of the endpoint energies. -/
private theorem cut_and_endpoints (T Q : ℝ → ℝ) (r t P θ : ℝ)
    (ht : t ∈ Ioc r (r + 1)) (hmono : AntitoneOn T (Ici r))
    (hb : ∀ s ≥ r, 0 ≤ T s ∧ Q s ≤ T s ∧ T s ≤ Q s + P)
    (hP : P < θ) (hT : T r < θ) :
    T r - T (r + 1) < θ ∧ |Q t| < θ ∧ T (r + 1) ≤ Q t + P := by
  have hrt : r ≤ t := ht.1.le
  have hr1 : r ≤ r + 1 := hrt.trans ht.2
  have htr : T t ≤ T r :=
    hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hrt) hrt
  have hnext : T (r + 1) ≤ T t :=
    hmono (mem_Ici.mpr hrt) (mem_Ici.mpr hr1) ht.2
  obtain ⟨ht0, hqt, htq⟩ := hb t hrt
  have hupper : Q t < θ := (hqt.trans htr).trans_lt hT
  have hlower : -θ < Q t := by
    calc
      -θ < -P := neg_lt_neg hP
      _ ≤ T t - P := by simpa only [zero_sub] using sub_le_sub ht0 (le_refl P)
      _ ≤ Q t := sub_le_iff_le_add.mpr htq
  have hdrop : T r - T (r + 1) < θ := by
    calc
      _ ≤ T r := sub_le_self _ (hb _ hr1).1
      _ < θ := hT
  exact ⟨hdrop, abs_lt.mpr ⟨hlower, hupper⟩, hnext.trans htq⟩

/-- We may enlarge the drop coefficient from K - 1 to K because the
selected squared norms certify a nonnegative energy drop. -/
private theorem contract_with_core_error (K a b P x : ℝ)
    (hK : 1 ≤ K) (hd : 0 ≤ a - b) (hb : b ≤ x + P) (hx : |x| ≤ (K - 1) * (a - b)) :
    b ≤ K / (1 + K) * a + P / (1 + K) := by
  have hden : 0 < 1 + K := by linarith
  have hbound := (le_abs_self x).trans hx
  rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hden]
  calc
    b * (1 + K) = b + K * b := by ring
    _ ≤ x + P + K * b := add_le_add_left hb _
    _ ≤ (K - 1) * (a - b) + P + K * b := add_le_add_left (add_le_add_left hbound _) _
    _ = K * a + P - (a - b) := by ring
    _ ≤ K * a + P := sub_le_self _ hd

/-- Keep the two L² witnesses dependent on the same cut throughout the
application of the small-slice comparison. Only the scalar signed bound
is needed in the subsequent endpoint inequality. -/
private theorem read_common_cut
    {Y : Bool → Type u} [∀ e, MeasurableSpace (Y e)]
    (μ : ∀ e, Measure (Y e))
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (ν : ℕ) (phase : ℝ)
    (C ε : Bool → ℝ) (hC : ∀ e, 0 ≤ C e) (hε : ∀ e, 0 < ε e)
    (δ θ : ℝ)
    (hgap : ∀ (σ z : ℤ), |σ| ≤ 1 →
      |2 * Real.pi ^ 2 * ((σ : ℝ) * phase + 2 * (z : ℝ) / (ν : ℝ))| < δ →
      2 * Real.pi ^ 2 * ((σ : ℝ) * phase + 2 * (z : ℝ) / (ν : ℝ)) = 0)
    (hεθ : ∀ e, θ ≤ ε e ^ 2)
    (hδθ : (1 + 8 / 3 * (C true + C false)) * θ < δ)
    (R : ∀ e, ℝ → Lp E 2 (μ e) → Prop)
    (t x d : ℝ) (U : ∀ e, Lp E 2 (μ e))
    (hs : ∀ e, R e t (U e) ∧ ‖U e‖ ^ 2 ≤ d)
    (hd : d < θ) (hx : |x| < θ)
    (hcut : (∀ e, R e t (U e)) → (∀ e, ‖U e‖ < ε e) →
      ∃ J : Bool → ℝ, (∀ e, |J e| ≤ 8 / 3 * C e * ‖U e‖ ^ 2) ∧
        ∃ σ z : ℤ, |σ| ≤ 1 ∧ x - J true + J false =
          2 * Real.pi ^ 2 * ((σ : ℝ) * phase + 2 * (z : ℝ) / (ν : ℝ))) :
    |x| ≤ (1 + 8 / 3 * (C true + C false) - 1) * d := by
  let K := 1 + 8 / 3 * (C true + C false)
  have hK : 1 ≤ K :=
    le_add_of_nonneg_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 3) (add_nonneg (hC true) (hC false)))
  have hsmall (e : Bool) : ‖U e‖ < ε e := by
    apply (sq_lt_sq₀ (norm_nonneg _) (hε e).le).mp
    exact ((hs e).2.trans_lt hd).trans_le (hεθ e)
  obtain ⟨J, hJ, hcharge⟩ := hcut (fun e => (hs e).1) hsmall
  have hboth : |J true - J false| ≤ (K - 1) * d :=
    joint_boundary_bound C hC d J (fun e => ‖U e‖) hJ (fun e => (hs e).2)
  exact signed_cut_bound ν phase K δ θ d x hgap hK hδθ hd hx J hboth hcharge

/-- With zero baseline the parent integral has exactly the original density.
In particular it controls each of the two slices at the chosen common time. -/
private theorem actual_band_time
    {Y : Bool → Type u} [∀ e, MeasurableSpace (Y e)]
    (μ : ∀ e, Measure (Y e)) [∀ e, SFinite (μ e)]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : ∀ e, ℝ × Y e → ℝ) (R : ∀ e, ℝ → Lp E 2 (μ e) → Prop)
    (r : ℝ) (hr : 2 ≤ r)
    (hf : ∀ e, Integrable (f e) (((volume : Measure ℝ).restrict (Ioi 1)).prod (μ e)))
    (hp : ∀ e, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi 1)), 1 < t →
      ∃ U : Lp E 2 (μ e), R e t U ∧ ∀ᵐ y ∂μ e, ‖U y‖ ^ 2 ≤ f e (t,y)) :
    let D := fun e (s : ℝ) => ∫ y, f e (s,y) ∂μ e
    ∃ t ∈ Ioc r (r + 1), ∃ U : ∀ e, Lp E 2 (μ e),
      ∀ e, R e t (U e) ∧ ‖U e‖ ^ 2 ≤ ∫ s in Ioc r (r + 1), D false s + D true s := by
  intro D
  have hr' : 1 ≤ r := by linarith
  let β : ∀ e, ℝ × Y e → E := fun _ _ => 0
  have hβ (e : Bool) :
      MemLp (β e) 2 (((volume : Measure ℝ).restrict (Ioi 1)).prod (μ e)) :=
    MemLp.zero'
  let A := fun e (s : ℝ) =>
    ∫ y, f e (s,y) + (0 : ℝ) * ‖β e (s,y)‖ ^ 2 ∂μ e
  have hA (e : Bool) (s : ℝ) : A e s = D e s := by
    simp only [A, D, zero_mul, add_zero]
  have htotal :
      (∫ s in Ioc r (r + 1), A false s + A true s) =
        ∫ s in Ioc r (r + 1), D false s + D true s := by
    apply integral_congr_ae
    exact Eventually.of_forall fun s => congrArg₂ (· + ·) (hA false s) (hA true s)
  obtain ⟨t, ht, hs⟩ := common_band_time_with_baseline μ f β R 0 le_rfl r hr' hf hβ hp
  choose U hU using hs
  refine ⟨t, ht, U, ?_⟩
  intro e
  refine ⟨(hU e).1, ?_⟩
  calc
    ‖U e‖ ^ 2 = ‖U e‖ ^ 2 + (0 : ℝ) * (∫ y, ‖β e (t,y)‖ ^ 2 ∂μ e) := by
      rw [zero_mul, add_zero]
    _ ≤ ∫ s in Ioc r (r + 1), A false s + A true s := (hU e).2
    _ = _ := htotal

/-- A single physical cut controls both slices and gives a discrete step
with the original positive-part error. The charge hypothesis is applied
at that cut with those very slices. No vanishing of the integer labels
or convergence of the selected times is required. -/
theorem one_actual_unperturbed_cut_gives_discrete_energy_decay :
  ∀ (ν : ℕ), 0 < ν → ∀ (phase : ℝ) (C ε : Bool → ℝ),
    (∀ e, 0 ≤ C e) → (∀ e, 0 < ε e) →
    let K := 1 + 8 / 3 * (C true + C false)
    let q := K / (1 + K)
    0 < q ∧ q < 1 ∧ ∃ θ : ℝ, 0 < θ ∧
    ∀ {Y : Bool → Type u} [∀ e, MeasurableSpace (Y e)]
      (μ : ∀ e, Measure (Y e)) [∀ e, SFinite (μ e)]
      {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (f : ∀ e, ℝ × Y e → ℝ) (R : ∀ e, ℝ → Lp E 2 (μ e) → Prop) (r : ℝ), 2 ≤ r →
      (∀ e, Integrable (f e) (((volume : Measure ℝ).restrict (Ioi 1)).prod (μ e))) →
      (∀ e, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi 1)), 1 < t →
        ∃ U : Lp E 2 (μ e), R e t U ∧ ∀ᵐ y ∂μ e, ‖U y‖ ^ 2 ≤ f e (t,y)) →
      let D := fun e (s : ℝ) => ∫ y, f e (s,y) ∂μ e
      ∀ (T Q : ℝ → ℝ) (P : ℝ),
      AntitoneOn T (Ici r) →
      (∀ s ≥ r, 0 ≤ T s ∧ Q s ≤ T s ∧ T s ≤ Q s + P) →
      0 ≤ P → P < θ → T r < θ →
      (∫ s in Ioc r (r + 1), D false s + D true s) = T r - T (r + 1) →
      (∀ t ∈ Ioc r (r + 1), ∀ U : ∀ e, Lp E 2 (μ e),
        (∀ e, R e t (U e)) → (∀ e, ‖U e‖ < ε e) →
        ∃ J : Bool → ℝ, (∀ e, |J e| ≤ 8 / 3 * C e * ‖U e‖ ^ 2) ∧
          ∃ σ z : ℤ, |σ| ≤ 1 ∧ Q t - J true + J false =
            2 * Real.pi ^ 2 * ((σ : ℝ) * phase + 2 * (z : ℝ) / (ν : ℝ))) →
      (∃ t ∈ Ioc r (r + 1), ∃ U : ∀ e, Lp E 2 (μ e),
        (∀ e, R e t (U e) ∧ ‖U e‖ ^ 2 ≤ T r - T (r + 1)) ∧
        |Q t| ≤ (K - 1) * (T r - T (r + 1))) ∧
      T (r + 1) ≤ q * T r + P / (1 + K) := by
  intro ν hν phase C ε hC hε K q
  have hCsum : 0 ≤ C true + C false := add_nonneg (hC true) (hC false)
  have hK : 1 ≤ K :=
    le_add_of_nonneg_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 3) hCsum)
  have hKpos : 0 < K := one_pos.trans_le hK
  have hden : 0 < 1 + K := add_pos one_pos hKpos
  have hq : 0 < q := div_pos hKpos hden
  have hq' : q < 1 := (div_lt_one hden).mpr (by linarith)
  obtain ⟨δ, hδ, hgap⟩ := full_charge_gap ν hν phase
  obtain ⟨θ, hθ, hεθ, hδθ⟩ := choose_cut_threshold ε hε K δ hKpos hδ
  refine ⟨hq, hq', θ, hθ, ?_⟩
  intro Y _ μ _ E _ _ _ f R r hr hf hp D T Q P hmono hb _hP0 hP hT hdrop hcut
  obtain ⟨t, ht, U, hU⟩ := actual_band_time μ f R r hr hf hp
  have hs (e : Bool) : R e t (U e) ∧ ‖U e‖ ^ 2 ≤ T r - T (r + 1) :=
    ⟨(hU e).1, (hU e).2.trans_eq hdrop⟩
  obtain ⟨hd, hQt, hnext⟩ := cut_and_endpoints T Q r t P θ ht hmono hb hP hT
  have hbound : |Q t| ≤ (K - 1) * (T r - T (r + 1)) :=
    read_common_cut μ ν phase C ε hC hε δ θ hgap hεθ hδθ R
      t (Q t) (T r - T (r + 1)) U hs hd hQt (hcut t ht U)
  have hnonneg : 0 ≤ T r - T (r + 1) := (sq_nonneg _).trans (hs true).2
  exact ⟨⟨t, ht, U, hs, hbound⟩,
    contract_with_core_error K (T r) (T (r + 1)) P (Q t) hK hnonneg hnext hbound⟩

private theorem checkedExpected :
  ∀ (ν : ℕ), 0 < ν → ∀ (phase : ℝ) (C ε : Bool → ℝ),
    (∀ e, 0 ≤ C e) → (∀ e, 0 < ε e) →
    let K := 1 + 8 / 3 * (C true + C false)
    let q := K / (1 + K)
    0 < q ∧ q < 1 ∧ ∃ θ : ℝ, 0 < θ ∧
    ∀ {Y : Bool → Type u} [∀ e, MeasurableSpace (Y e)]
      (μ : ∀ e, Measure (Y e)) [∀ e, SFinite (μ e)]
      {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (f : ∀ e, ℝ × Y e → ℝ) (R : ∀ e, ℝ → Lp E 2 (μ e) → Prop) (r : ℝ), 2 ≤ r →
      (∀ e, Integrable (f e) (((volume : Measure ℝ).restrict (Ioi 1)).prod (μ e))) →
      (∀ e, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi 1)), 1 < t →
        ∃ U : Lp E 2 (μ e), R e t U ∧ ∀ᵐ y ∂μ e, ‖U y‖ ^ 2 ≤ f e (t,y)) →
      let D := fun e (s : ℝ) => ∫ y, f e (s,y) ∂μ e
      ∀ (T Q : ℝ → ℝ) (P : ℝ),
      AntitoneOn T (Ici r) →
      (∀ s ≥ r, 0 ≤ T s ∧ Q s ≤ T s ∧ T s ≤ Q s + P) →
      0 ≤ P → P < θ → T r < θ →
      (∫ s in Ioc r (r + 1), D false s + D true s) = T r - T (r + 1) →
      (∀ t ∈ Ioc r (r + 1), ∀ U : ∀ e, Lp E 2 (μ e),
        (∀ e, R e t (U e)) → (∀ e, ‖U e‖ < ε e) →
        ∃ J : Bool → ℝ, (∀ e, |J e| ≤ 8 / 3 * C e * ‖U e‖ ^ 2) ∧
          ∃ σ z : ℤ, |σ| ≤ 1 ∧ Q t - J true + J false =
            2 * Real.pi ^ 2 * ((σ : ℝ) * phase + 2 * (z : ℝ) / (ν : ℝ))) →
      (∃ t ∈ Ioc r (r + 1), ∃ U : ∀ e, Lp E 2 (μ e),
        (∀ e, R e t (U e) ∧ ‖U e‖ ^ 2 ≤ T r - T (r + 1)) ∧
        |Q t| ≤ (K - 1) * (T r - T (r + 1))) ∧
      T (r + 1) ≤ q * T r + P / (1 + K) := one_actual_unperturbed_cut_gives_discrete_energy_decay.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneActualUnperturbedCutGivesDiscreteEnergyDecay
