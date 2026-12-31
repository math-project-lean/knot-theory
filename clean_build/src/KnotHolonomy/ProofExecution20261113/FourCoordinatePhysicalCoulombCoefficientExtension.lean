import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients
import KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalCoulombNormalization
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open scoped _root_.Topology BigOperators Matrix.Norms.Elementwise

local instance KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalCoulombCoefficientExtension.b411GramMeasurableSpace :
    MeasurableSpace (Matrix (Fin 4) (Fin 4) ℝ) := borel _

local instance KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalCoulombCoefficientExtension.b411GramBorelSpace :
    BorelSpace (Matrix (Fin 4) (Fin 4) ℝ) := ⟨rfl⟩

namespace KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalCoulombCoefficientExtension

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ProofExecution20261113
open MeasureTheory Set Filter
open scoped _root_.Topology BigOperators ENNReal Matrix Matrix.Norms.Elementwise

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B411:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_8cbdcd1a0bee_B411_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B411" then
    IO.FS.withFile "B411_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private abbrev E4 := S4StereographicMetric.E4
private abbrev Gram := Matrix (Fin 4) (Fin 4) ℝ
private abbrev Lebesgue : Measure E4 := volume
private abbrev LInf := Lp ℝ ⊤ Lebesgue
private abbrev ConnectionCoefficients := Fin 4 → Fin 4 → Fin 4 → ℝ

private abbrev positivePair (r : Fin 3) : Fin 6 := Fin.castLE (by decide : 3 ≤ 6) r

private abbrev hodgeRow (g : Gram) (r : Fin 3) (k : Fin 6) : ℝ :=
  (if k = positivePair r then 1 else 0) +
    FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient g (positivePair r) k

private abbrev pairSign (k : Fin 6) (j i : Fin 4) : ℝ :=
  (if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then 1 else 0) -
  (if j = ASDGeometry.pairSecond k ∧ i = ASDGeometry.pairFirst k then 1 else 0)

private abbrev principal (g : Gram) (a j i : Fin 4) : ℝ :=
  Fin.cases (-(g⁻¹ j i)) (fun r : Fin 3 => ∑ k : Fin 6, hodgeRow g r k * pairSign k j i) a

private abbrev quadratic {m : ℕ} (κ : Fin m → Fin m → Fin m → ℝ)
    (g : Gram) (c : Fin m) (a : Fin 4) (d : Fin m) (j : Fin 4) (e : Fin m) (i : Fin 4) : ℝ :=
  Fin.cases (0 : ℝ) (fun r : Fin 3 => ∑ k : Fin 6, hodgeRow g r k *
    (if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then κ c d e else 0)) a

private abbrev lower {m : ℕ} (g : Gram) (Γ : ConnectionCoefficients)
    (c : Fin m) (a : Fin 4) (d : Fin m) (i : Fin 4) : ℝ :=
  Fin.cases (if c = d then -(∑ k : Fin 4, ∑ j : Fin 4, g⁻¹ k j * Γ k j i) else 0)
    (fun _ : Fin 3 => 0) a

private theorem measurable_finite_sum {n : ℕ} (f : Fin n → E4 → ℝ)
    (hf : ∀ j, Measurable (f j)) : Measurable (fun x : E4 => ∑ j, f j x) := by
  classical
  have h (s : Finset (Fin n)) : Measurable (fun x : E4 => ∑ j ∈ s, f j x) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using
        (measurable_const : Measurable (fun _ : E4 => (0 : ℝ)))
    | insert j s hj ih =>
        have hadd : Measurable (fun x : E4 => f j x + ∑ k ∈ s, f k x) := (hf j).add ih
        simpa only [Finset.sum_insert hj] using hadd
  exact h Finset.univ

private theorem measurable_inverse_entry {g : E4 → Gram} (hg : Measurable g) (i j : Fin 4) :
    Measurable (fun x : E4 => (g x)⁻¹ i j) := by
  have hDet : Continuous (fun M : Gram => M.det) := continuous_id.matrix_det
  have hAdj : Continuous (fun M : Gram => M.adjugate i j) :=
    (continuous_id.matrix_adjugate).matrix_elem i j
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact (hDet.measurable.comp hg).inv.mul (hAdj.measurable.comp hg)

private theorem measurable_hodge_row {g : E4 → Gram} (hg : Measurable g) (a : Fin 3) (k : Fin 6) :
    Measurable (fun x : E4 => hodgeRow (g x) a k) := by
  have hDet : Continuous (fun M : Gram => M.det) := continuous_id.matrix_det
  have hRoot : Measurable (fun x : E4 => Real.sqrt (g x).det) :=
    Real.continuous_sqrt.measurable.comp (hDet.measurable.comp hg)
  simp only [hodgeRow, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient_exact.1]
  refine measurable_const.add (hRoot.mul ?_)
  apply measurable_finite_sum
  intro i
  apply measurable_finite_sum
  intro j
  exact ((measurable_inverse_entry hg _ i).mul (measurable_inverse_entry hg _ j)).mul measurable_const

private theorem measurable_principal {g : E4 → Gram} (hg : Measurable g) (a j i : Fin 4) :
    Measurable (fun x : E4 => principal (g x) a j i) := by
  refine Fin.cases ?_ (fun r => ?_) a
  · exact (measurable_inverse_entry hg j i).neg
  · change Measurable (fun x : E4 => ∑ k : Fin 6, hodgeRow (g x) r k * pairSign k j i)
    exact measurable_finite_sum _ fun k => (measurable_hodge_row hg r k).mul measurable_const

private theorem measurable_quadratic {m : ℕ} (κ : Fin m → Fin m → Fin m → ℝ)
    {g : E4 → Gram} (hg : Measurable g)
    (c : Fin m) (a : Fin 4) (d : Fin m) (j : Fin 4) (e : Fin m) (i : Fin 4) :
    Measurable (fun x : E4 => quadratic κ (g x) c a d j e i) := by
  refine Fin.cases ?_ (fun r => ?_) a
  · exact measurable_const
  · change Measurable (fun x : E4 => ∑ k : Fin 6, hodgeRow (g x) r k *
      (if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then κ c d e else 0))
    exact measurable_finite_sum _ fun k => (measurable_hodge_row hg r k).mul measurable_const

private theorem measurable_connection_entry {Γ : E4 → ConnectionCoefficients}
    (hΓ : Measurable Γ) (k j i : Fin 4) : Measurable (fun x : E4 => Γ x k j i) := by
  have h₁ : Measurable (fun x : E4 => Γ x k) := (measurable_pi_apply k).comp hΓ
  have h₂ : Measurable (fun x : E4 => Γ x k j) := (measurable_pi_apply j).comp h₁
  exact (measurable_pi_apply i).comp h₂

private theorem measurable_lower {m : ℕ} {g : E4 → Gram} {Γ : E4 → ConnectionCoefficients}
    (hg : Measurable g) (hΓ : Measurable Γ) (c : Fin m) (a : Fin 4) (d : Fin m) (i : Fin 4) :
    Measurable (fun x : E4 => lower (g x) (Γ x) c a d i) := by
  refine Fin.cases ?_ (fun _ => ?_) a
  · by_cases h : c = d
    · simp only [lower, Fin.cases_zero, if_pos h]
      apply Measurable.neg
      apply measurable_finite_sum
      intro k
      exact measurable_finite_sum _ fun j =>
        (measurable_inverse_entry hg k j).mul (measurable_connection_entry hΓ k j i)
    · simpa only [lower, Fin.cases_zero, if_neg h] using
        (measurable_const : Measurable (fun _ : E4 => (0 : ℝ)))
  · exact measurable_const

run_cmd recordBoundary "ACTUAL_GRAM_HODGE_AND_COEFFICIENT_MEASURABILITY_READY"

private theorem inverse_entry_at_one (i j : Fin 4) :
    ContinuousAt (fun g : Gram => g⁻¹ i j) (1 : Gram) := by
  have hInvReal : ContinuousAt (Ring.inverse : ℝ → ℝ) (1 : ℝ) := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ one_ne_zero
  have hInv : ContinuousAt (Inv.inv : Gram → Gram) (1 : Gram) :=
    continuousAt_matrix_inv (1 : Gram) (by simpa only [Matrix.det_one] using hInvReal)
  have hEval : Continuous (fun g : Gram => g i j) := continuous_id.matrix_elem i j
  exact hEval.continuousAt.comp hInv

private theorem inverse_entries_near_one :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : Gram, ‖g - 1‖ < δ → ∀ i j, |g⁻¹ i j| ≤ 2 := by
  have h : ∀ᶠ g : Gram in 𝓝 (1 : Gram), ∀ i j, |g⁻¹ i j| ≤ 2 := by
    simp only [Filter.eventually_all]
    intro i j
    have hi := (Metric.tendsto_nhds.1 (inverse_entry_at_one i j)) 1 (by norm_num)
    filter_upwards [hi] with g hg
    have hDist : |g⁻¹ i j - (1 : Gram) i j| < 1 := by
      simpa only [Real.dist_eq, inv_one] using hg
    have hOne : |(1 : Gram) i j| ≤ 1 := by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    calc
      |g⁻¹ i j| ≤ |g⁻¹ i j - (1 : Gram) i j| + |(1 : Gram) i j| := by
        simpa only [sub_add_cancel] using abs_add_le (g⁻¹ i j - (1 : Gram) i j) ((1 : Gram) i j)
      _ ≤ 2 := by linarith
  obtain ⟨δ, hδ, hBall⟩ := Metric.eventually_nhds_iff_ball.mp h
  exact ⟨δ, hδ, fun g hg => hBall g (by simpa only [Metric.mem_ball, dist_eq_norm] using hg)⟩

private theorem lower_bound {m : ℕ} (g : Gram) (Γ : ConnectionCoefficients) (M : ℝ)
    (hM : 0 ≤ M) (hInv : ∀ k j, |g⁻¹ k j| ≤ 2) (hΓ : ∀ k j i, |Γ k j i| ≤ M)
    (c : Fin m) (a : Fin 4) (d : Fin m) (i : Fin 4) : ‖lower g Γ c a d i‖ ≤ 32 * M := by
  refine Fin.cases ?_ (fun _ => ?_) a
  · by_cases h : c = d
    · simp only [lower, Fin.cases_zero, if_pos h, norm_neg]
      calc
        _ ≤ ∑ k : Fin 4, ‖∑ j : Fin 4, g⁻¹ k j * Γ k j i‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin 4, ∑ _j : Fin 4, 2 * M := by
          apply Finset.sum_le_sum
          intro k _
          refine (norm_sum_le _ _).trans ?_
          apply Finset.sum_le_sum
          intro j _
          simp only [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul (hInv k j) (hΓ k j i) (abs_nonneg _) (by norm_num)
        _ = 32 * M := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
    · simpa only [lower, Fin.cases_zero, if_neg h, norm_zero] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) hM
  · simpa only [lower, Fin.cases_succ, norm_zero] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) hM

private theorem indicator_lp_with_bound {L : Set E4} (hL : MeasurableSet L)
    (f : E4 → ℝ) (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ x ∈ L, ‖f x‖ ≤ C) :
    ∃ F : LInf, ‖F‖ ≤ C ∧ (fun x : E4 => F x) =ᵐ[Lebesgue] L.indicator f := by
  have hMeas : AEStronglyMeasurable (L.indicator f) Lebesgue :=
    (hf.indicator hL).aestronglyMeasurable
  have hAll : ∀ᵐ x ∂Lebesgue, ‖L.indicator f x‖ ≤ C := Eventually.of_forall fun x => by
    by_cases hx : x ∈ L
    · rw [Set.indicator_of_mem hx]
      exact hBound x hx
    · rw [Set.indicator_of_notMem hx, norm_zero]
      exact hC
  have hLp : MemLp (L.indicator f) ⊤ Lebesgue := memLp_top_of_bound hMeas C hAll
  have hNorm : eLpNorm (L.indicator f) ⊤ Lebesgue ≤ ENNReal.ofReal C := by
    rw [eLpNorm_exponent_top hMeas]
    exact eLpNormEssSup_le_of_ae_bound hAll
  refine ⟨hLp.toLp _, ?_, hLp.coeFn_toLp⟩
  rw [Lp.norm_toLp, ← ENNReal.toReal_ofReal hC]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hNorm

private theorem indicator_value_on_subset {O L : Set E4} (hO : MeasurableSet O) (hOL : O ⊆ L)
    (f : E4 → ℝ) (F : LInf) (hF : (fun x : E4 => F x) =ᵐ[Lebesgue] L.indicator f) :
    (fun x : E4 => F x) =ᵐ[Lebesgue.restrict O] f := by
  filter_upwards [ae_restrict_of_ae (s := O) hF, ae_restrict_mem hO] with x hx hmem
  exact hx.trans (Set.indicator_of_mem (hOL hmem) f)

private theorem indicator_zero_off {L : Set E4} (hL : MeasurableSet L)
    (f : E4 → ℝ) (F : LInf) (hF : (fun x : E4 => F x) =ᵐ[Lebesgue] L.indicator f) :
    (fun x : E4 => F x) =ᵐ[Lebesgue.restrict Lᶜ] (0 : E4 → ℝ) := by
  filter_upwards [ae_restrict_of_ae (s := Lᶜ) hF, ae_restrict_mem hL.compl] with x hx hmem
  exact hx.trans (Set.indicator_of_notMem hmem f)

run_cmd recordBoundary "UNIFORM_INVERSE_AND_EXACT_COMPACT_LINFTY_EXTENSIONS_READY"

theorem original_physical_coefficient_supported_lp_and_weak_equation :
  let G4 := Matrix (Fin 4) (Fin 4) ℝ;
    let S := fun (ξ : Fin 4 → ℝ) =>
      (!![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
         -ξ 1,  ξ 0, -ξ 3,  ξ 2;
         -ξ 2,  ξ 3,  ξ 0, -ξ 1;
         -ξ 3, -ξ 2,  ξ 1,  ξ 0] : G4);
    let A := fun k : Fin 4 => S (Pi.single k (1 : ℝ));
    let b := fun i : Fin 3 => (Fin.castLE (by decide : 3 ≤ 6) i : Fin 6);
    let h := fun (g : G4) (a : Fin 3) (k : Fin 6) =>
      (if k = b a then 1 else 0) +
        FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient g (b a) k;
    let P := fun (g : G4) (a j i : Fin 4) =>
      Fin.cases (-(g⁻¹ j i)) (fun r : Fin 3 =>
        ∑ k : Fin 6, h g r k *
          ((if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then 1 else 0) -
           (if j = ASDGeometry.pairSecond k ∧ i = ASDGeometry.pairFirst k then 1 else 0))) a;
    let E := fun (g : G4) (a j i : Fin 4) => A j a i - P g a j i;
    ∀ (m : ℕ) (κ : Fin m → Fin m → Fin m → ℝ),
    let q := fun (g : G4) (c : Fin m) (a : Fin 4) (d : Fin m) (j : Fin 4)
        (e : Fin m) (i : Fin 4) =>
      Fin.cases (0 : ℝ) (fun r : Fin 3 =>
        ∑ k : Fin 6, h g r k *
          (if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then κ c d e else 0)) a;

    let μ : MeasureTheory.Measure E4 := MeasureTheory.volume;
    ∀ ε : ℝ, 0 < ε → ∃ δ M_q : ℝ, 0 < δ ∧ 0 ≤ M_q ∧
    ∀ (O L : Set E4), IsOpen O → IsCompact L → O ⊆ L →
    ∀ (g : E4 → G4) (Γ : E4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (M_Γ : ℝ),
      Measurable g → Measurable Γ → 0 ≤ M_Γ →
      (∀ x ∈ L, ‖g x - 1‖ < δ) →
      (∀ x ∈ L, ∀ j i k, |Γ x j i k| ≤ M_Γ) →
      let Z := fun (x : E4) (c : Fin m) (a : Fin 4) (d : Fin m) (i : Fin 4) =>
        Fin.cases (if c = d then -(∑ k : Fin 4, ∑ j : Fin 4, (g x)⁻¹ k j * Γ x k j i) else 0)
          (fun _ : Fin 3 => 0) a;
      ∃ (E_L : Fin m → Fin 4 → Fin m → Fin 4 → Fin 4 → MeasureTheory.Lp ℝ ⊤ μ)
        (Z_L : Fin m → Fin 4 → Fin m → Fin 4 → MeasureTheory.Lp ℝ ⊤ μ)
        (q_L : Fin m → Fin 4 → Fin m → Fin 4 → Fin m → Fin 4 → MeasureTheory.Lp ℝ ⊤ μ),
        (∀ c a d j i, ‖E_L c a d j i‖ ≤ ε ∧
          (fun x : E4 => E_L c a d j i x) =ᵐ[μ]
            L.indicator (fun x : E4 => if d = c then E (g x) a j i else 0)) ∧
        (∀ c a d i, ‖Z_L c a d i‖ ≤ 32 * M_Γ ∧
          (fun x : E4 => Z_L c a d i x) =ᵐ[μ] L.indicator (fun x : E4 => Z x c a d i)) ∧
        (∀ c a d j e i, ‖q_L c a d j e i‖ ≤ M_q ∧
          (fun x : E4 => q_L c a d j e i x) =ᵐ[μ]
            L.indicator (fun x : E4 => q (g x) c a d j e i)) ∧
        (∀ c a d j i, (fun x : E4 => E_L c a d j i x) =ᵐ[μ.restrict Lᶜ] (0 : E4 → ℝ)) ∧
        ∀ (u : Fin m → Fin 4 → E4 → ℝ) (J : Fin m → Fin 4 → Fin 4 → E4 → ℝ)
          (ζ : Fin m → Fin 6 → E4 → ℝ),
          let ζ₄ := fun (c : Fin m) (a : Fin 4) (x : E4) =>
            Fin.cases (0 : ℝ) (fun r : Fin 3 => 2 * ζ c (b r) x) a;
          let F := fun (c : Fin m) (k : Fin 6) (x : E4) =>
            J c (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) x -
            J c (ASDGeometry.pairSecond k) (ASDGeometry.pairFirst k) x +
            ∑ d : Fin m, ∑ e : Fin m,
              κ c d e * u d (ASDGeometry.pairFirst k) x * u e (ASDGeometry.pairSecond k) x;
          (∀ c k, MeasureTheory.MemLp (ζ c k) ⊤ (μ.restrict O)) →
          (∀ᵐ x ∂(μ.restrict O), ∀ c : Fin m,
            -(∑ j : Fin 4, ∑ i : Fin 4, (g x)⁻¹ j i *
              (J c j i x - ∑ k : Fin 4, Γ x j i k * u c k x)) = 0) →
          (∀ᵐ x ∂(μ.restrict O), ∀ (c : Fin m) (a : Fin 3),
            (1 / 2 : ℝ) * (F c (b a) x +
            ∑ k : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient
              (g x) (b a) k * F c k x) = ζ c (b a) x) →
          (∀ c a, MeasureTheory.MemLp (ζ₄ c a) ⊤ (μ.restrict O)) ∧
          (∀ c a, (fun x : E4 => ∑ j : Fin 4, ∑ i : Fin 4, A j a i * J c j i x) =ᵐ[μ.restrict O]
            fun x : E4 => ζ₄ c a x +
              (∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4, E_L c a d j i x * J d j i x) +
              (∑ d : Fin m, ∑ i : Fin 4, Z_L c a d i x * u d i x) -
              (∑ d : Fin m, ∑ j : Fin 4, ∑ e : Fin m, ∑ i : Fin 4,
                q_L c a d j e i x * u d j x * u e i x)) := by
  intro G4 S A b h P E m κ q μ ε hε
  classical
  have hPhysical := FourCoordinatePhysicalCoulombNormalization.original_metric_coulomb_principal_and_normalized_weak_rows
    m κ
  obtain ⟨δ₀, M_q, hδ₀, hMq, hEqBounds⟩ := hPhysical.2.2.2.1 ε hε
  obtain ⟨δᵢ, hδᵢ, hInvBounds⟩ := inverse_entries_near_one
  refine ⟨min δ₀ δᵢ, M_q, lt_min hδ₀ hδᵢ, hMq, ?_⟩
  intro O L hO hL hOL g Γ M_Γ hg hΓ hMΓ hNear hGBound Z
  have hLm : MeasurableSet L := hL.isClosed.measurableSet
  have hPhysicalBounds (x : E4) (hx : x ∈ L) :=
    hEqBounds (g x) ((hNear x hx).trans_le (min_le_left _ _))
  have hInvBound (x : E4) (hx : x ∈ L) :=
    hInvBounds (g x) ((hNear x hx).trans_le (min_le_right _ _))
  have hEData (c : Fin m) (a : Fin 4) (d : Fin m) (j i : Fin 4) :
      ∃ F : LInf, ‖F‖ ≤ ε ∧ (fun x : E4 => F x) =ᵐ[Lebesgue]
        L.indicator (fun x : E4 => if d = c then E (g x) a j i else 0) := by
    refine indicator_lp_with_bound hLm _ ?_ ε hε.le ?_
    · by_cases hdc : d = c
      · simp only [hdc, if_true]
        exact measurable_const.sub (measurable_principal hg a j i)
      · simpa only [if_neg hdc] using
          (measurable_const : Measurable (fun _ : E4 => (0 : ℝ)))
    · intro x hx
      by_cases hdc : d = c
      · simpa only [hdc, if_true, Real.norm_eq_abs] using (hPhysicalBounds x hx).1 a j i
      · simpa only [if_neg hdc, norm_zero] using hε.le
  have hZData (c : Fin m) (a : Fin 4) (d : Fin m) (i : Fin 4) :
      ∃ F : LInf, ‖F‖ ≤ 32 * M_Γ ∧ (fun x : E4 => F x) =ᵐ[Lebesgue]
        L.indicator (fun x : E4 => Z x c a d i) := by
    refine indicator_lp_with_bound hLm _
      (measurable_lower hg hΓ c a d i) _ (mul_nonneg (by norm_num) hMΓ) ?_
    exact fun x hx => lower_bound (g x) (Γ x) M_Γ hMΓ (hInvBound x hx) (hGBound x hx) c a d i
  have hQData (c : Fin m) (a : Fin 4) (d : Fin m) (j : Fin 4) (e : Fin m) (i : Fin 4) :
      ∃ F : LInf, ‖F‖ ≤ M_q ∧ (fun x : E4 => F x) =ᵐ[Lebesgue]
        L.indicator (fun x : E4 => q (g x) c a d j e i) := by
    refine indicator_lp_with_bound hLm _ (measurable_quadratic κ hg c a d j e i) M_q hMq ?_
    intro x hx
    simpa only [Real.norm_eq_abs] using (hPhysicalBounds x hx).2 c a d j e i
  choose E_L hE using hEData
  choose Z_L hZ using hZData
  choose q_L hq using hQData
  refine ⟨E_L, Z_L, q_L, hE, hZ, hq, ?_, ?_⟩
  · intro c a d j i
    exact indicator_zero_off hLm _ _ (hE c a d j i).2
  · run_tac do
      let _ ← recordBoundary "ACTUAL_THREE_LINFTY_FAMILIES_AND_SUPPORT_READY"
      pure ()
    intro u J ζ ζ₄ F hζ hDiv hCurv
    refine ⟨?_, ?_⟩
    · intro c a
      refine Fin.cases ?_ (fun r => ?_) a
      · exact MemLp.zero
      · exact (hζ c (b r)).const_mul (2 : ℝ)
    · intro c a
      have hEa : ∀ᵐ x ∂(μ.restrict O), ∀ d j i,
          E_L c a d j i x = if d = c then E (g x) a j i else 0 := by
        simp only [Filter.eventually_all]
        intro d j i
        exact indicator_value_on_subset hO.measurableSet hOL _ _ (hE c a d j i).2
      have hZa : ∀ᵐ x ∂(μ.restrict O), ∀ d i,
          Z_L c a d i x = Z x c a d i := by
        simp only [Filter.eventually_all]
        intro d i
        exact indicator_value_on_subset hO.measurableSet hOL _ _ (hZ c a d i).2
      have hqa : ∀ᵐ x ∂(μ.restrict O), ∀ d j e i,
          q_L c a d j e i x = q (g x) c a d j e i := by
        simp only [Filter.eventually_all]
        intro d j e i
        exact indicator_value_on_subset hO.measurableSet hOL _ _ (hq c a d j e i).2
      filter_upwards [hDiv, hCurv, hEa, hZa, hqa] with x hxDiv hxCurv hxE hxZ hxq
      simp only [hxE, hxZ, hxq]
      exact hPhysical.2.2.2.2 (g x) (Γ x) (fun c i => u c i x) (fun c j i => J c j i x)
        (fun c k => ζ c k x) hxDiv hxCurv c a

run_cmd recordBoundary "ORIGINAL_PHYSICAL_WEAK_EQUATION_AND_ALL_COEFFICIENT_VALUES_READY"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalCoulombCoefficientExtension
