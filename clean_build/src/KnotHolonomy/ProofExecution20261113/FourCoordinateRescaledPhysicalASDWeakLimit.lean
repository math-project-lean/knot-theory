import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section

open scoped Matrix.Norms.Elementwise

local instance KnotHolonomy.ProofExecution20261113.FourCoordinateRescaledPhysicalASDWeakLimit.b443GramMeasurableSpace :
    MeasurableSpace (Matrix (Fin 4) (Fin 4) ℝ) := borel _

local instance KnotHolonomy.ProofExecution20261113.FourCoordinateRescaledPhysicalASDWeakLimit.b443GramBorelSpace :
    BorelSpace (Matrix (Fin 4) (Fin 4) ℝ) := ⟨rfl⟩

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateRescaledPhysicalASDWeakLimit

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.FullContracts20261013
open MeasureTheory
open Set
open Filter
open scoped _root_.Topology
open scoped ENNReal
open scoped BigOperators
open scoped Matrix
open scoped Matrix.Norms.Elementwise

open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 1100000

private abbrev Gram := Matrix (Fin 4) (Fin 4) ℝ
private abbrev row (a : Fin 3) : Fin 6 := Fin.castLE (by decide : 3 ≤ 6) a
private abbrev coeff := FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient
private abbrev q : ℝ≥0∞ := (6 : ℝ≥0∞) / 5

private theorem conjugate_six : ENNReal.HolderConjugate (6 : ℝ≥0∞) q := by
  apply ENNReal.holderConjugate_iff.2
  have h : (6 : ℝ≥0)⁻¹ + (6 / 5 : ℝ≥0)⁻¹ = 1 := by
    apply Subtype.ext
    change (6 : ℝ)⁻¹ + (6 / 5 : ℝ)⁻¹ = 1
    norm_num
  simpa only [q, ENNReal.coe_add, ENNReal.coe_inv (show (6 : ℝ≥0) ≠ 0 by norm_num),
    ENNReal.coe_inv (show (6 / 5 : ℝ≥0) ≠ 0 by positivity), ENNReal.coe_div (show (5 : ℝ≥0) ≠ 0 by norm_num),
    ENNReal.coe_ofNat, ENNReal.coe_one] using congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) h

private theorem one_le_q : 1 ≤ q := by
  have h : (1 : ℝ≥0) ≤ 6 / 5 := by
    change (1 : ℝ) ≤ 6 / 5
    norm_num
  simpa only [q, ENNReal.coe_div (show (5 : ℝ≥0) ≠ 0 by norm_num), ENNReal.coe_ofNat, ENNReal.coe_one] using
    (ENNReal.coe_le_coe.mpr h)

private theorem q_le_six : q ≤ 6 := by
  have h : (6 / 5 : ℝ≥0) ≤ 6 := by
    change (6 / 5 : ℝ) ≤ 6
    norm_num
  simpa only [q, ENNReal.coe_div (show (5 : ℝ≥0) ≠ 0 by norm_num), ENNReal.coe_ofNat] using
    (ENNReal.coe_le_coe.mpr h)

private theorem integrable_pairing (ν : Measure E4) (f ψ : E4 → ℝ) (hf : MemLp f 6 ν)
    (hψ : MemLp ψ q ν) :
    Integrable (fun x => f x * ψ x) ν ∧
    (∫ x, ‖f x * ψ x‖ ∂ν) ≤ (eLpNorm f 6 ν).toReal * (eLpNorm ψ q ν).toReal := by
  have hConj : ENNReal.HolderConjugate (6 : ℝ≥0∞) q := conjugate_six
  have hPair : MemLp (fun x => f x * ψ x) 1 ν := hf.mul hψ
  have hBound : eLpNorm (fun x => f x * ψ x) 1 ν ≤ eLpNorm f 6 ν * eLpNorm ψ q ν := by
    have hContinuous : Continuous (Function.uncurry (fun a b : ℝ => a * b)) :=
      continuous_fst.mul continuous_snd
    have hPoint : ∀ᵐ x ∂ν, ‖f x * ψ x‖ ≤ (1 : ℝ) * ‖f x‖ * ‖ψ x‖ :=
      Eventually.of_forall (fun x => by rw [norm_mul, one_mul])
    simpa only [ENNReal.coe_one, one_mul] using
      eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 6) (q := q) (r := 1)
        (fun a b : ℝ => a * b) 1 hContinuous hf.aestronglyMeasurable hψ.aestronglyMeasurable hPoint
  refine ⟨memLp_one_iff_integrable.1 hPair, ?_⟩
  have hReal := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hψ.eLpNorm_ne_top) hBound
  rw [ENNReal.toReal_mul, eLpNorm_one_eq_lintegral_enorm hPair.aestronglyMeasurable] at hReal
  rw [integral_norm_eq_lintegral_enorm hPair.aestronglyMeasurable]
  exact hReal

private theorem bounded_pairing (ν : Measure E4) (b f : E4 → ℝ) (B : ℝ)
    (hb : AEStronglyMeasurable b ν) (hf : Integrable f ν)
    (hBound : ∀ᵐ x ∂ν, ‖b x‖ ≤ B) :
    Integrable (fun x => b x * f x) ν ∧
    ‖∫ x, b x * f x ∂ν‖ ≤ B * ∫ x, ‖f x‖ ∂ν := by
  have hDom : Integrable (fun x => B * ‖f x‖) ν := hf.norm.const_mul B
  have hPoint : ∀ᵐ x ∂ν, ‖b x * f x‖ ≤ B * ‖f x‖ := by
    filter_upwards [hBound] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hInt : Integrable (fun x => b x * f x) ν :=
    hDom.mono' (hb.mul hf.aestronglyMeasurable) hPoint
  refine ⟨hInt, ?_⟩
  calc
    _ ≤ ∫ x, ‖b x * f x‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ x, B * ‖f x‖ ∂ν := integral_mono_ae hInt.norm hDom hPoint
    _ = _ := integral_const_mul _ _

run_cmd Lean.logInfo "B443_LITERAL_HOLDER_AND_BOUNDED_PAIRING"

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

private theorem measurable_coefficient {g : E4 → Gram} (hg : Measurable g) (i j : Fin 6) :
    Measurable (fun x : E4 => coeff (g x) i j) := by
  have hDet : Continuous (fun M : Gram => M.det) := continuous_id.matrix_det
  have hRoot : Measurable (fun x : E4 => Real.sqrt (g x).det) :=
    Real.continuous_sqrt.measurable.comp (hDet.measurable.comp hg)
  simp only [FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient_exact.1]
  apply hRoot.mul
  apply measurable_finite_sum
  intro r
  apply measurable_finite_sum
  intro s
  exact ((measurable_inverse_entry hg _ r).mul (measurable_inverse_entry hg _ s)).mul measurable_const

private theorem uniform_coefficient (K : Set E4) (g : ℕ → E4 → Gram)
    (hg : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, ‖g n x - 1‖ ≤ ε)
    (i j : Fin 6) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ K, ‖coeff (g n x) i j - coeff 1 i j‖ ≤ ε := by
  have hEval : Continuous (fun a : Matrix (Fin 6) (Fin 6) ℝ => a i j) :=
    continuous_id.matrix_elem i j
  have hC : ContinuousAt (fun z : Gram => coeff z i j) (1 : Gram) :=
    hEval.continuousAt.comp FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient_exact.2.2
  obtain ⟨δ, hδ, hClose⟩ := Metric.continuousAt_iff.1 hC ε hε
  filter_upwards [hg (δ / 2) (half_pos hδ)] with n hn x hx
  have hd : dist (g n x) 1 < δ := by
    rw [dist_eq_norm]
    exact (hn x hx).trans_lt (half_lt_self hδ)
  have h := hClose hd
  rw [dist_eq_norm] at h
  exact h.le

private theorem all_pairs_from_three (w : Fin 6 → ℝ)
    (h : ∀ a : Fin 3, w (row a) + w (ASDGeometry.complementaryPair (row a)) = 0) :
    ∀ k : Fin 6, w k + w (ASDGeometry.complementaryPair k) = 0 := by
  have h₀ : w 0 + w 3 = 0 := h 0
  have h₁ : w 1 + w 4 = 0 := h 1
  have h₂ : w 2 + w 5 = 0 := h 2
  intro k
  fin_cases k
  · exact h₀
  · exact h₁
  · exact h₂
  · exact (add_comm _ _).trans h₀
  · exact (add_comm _ _).trans h₁
  · exact (add_comm _ _).trans h₂

run_cmd Lean.logInfo "B443_ACTUAL_HODGE_ENTRIES_AND_COMPLEMENT"

theorem original_rescaled_physical_weak_curvature_has_flat_metric_asd_rows :
    let μ : Measure E4 := volume;
      let G4 := Matrix (Fin 4) (Fin 4) ℝ;
      let b := fun a : Fin 3 => (Fin.castLE (by decide : 3 ≤ 6) a : Fin 6);
      let h := FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient;
      ∀ (K : Set E4), IsCompact K →
      let μK := μ.restrict K;
      ∀ (m : ℕ) (M_F M_ζ : ℝ), 0 ≤ M_F → 0 ≤ M_ζ →
      ∀ (g : ℕ → E4 → G4) (ρ : ℕ → ℝ)
        (F ζ : ℕ → Fin m → Fin 6 → E4 → ℝ) («F∞» : Fin m → Fin 6 → E4 → ℝ),
        (∀ n, Measurable (g n)) →
        (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, ‖g n x - 1‖ ≤ ε) →
        Tendsto ρ atTop (𝓝 0) →
        (∀ n c k, MemLp (F n c k) 6 μK ∧ (eLpNorm (F n c k) 6 μK).toReal ≤ M_F) →
        (∀ c k, MemLp («F∞» c k) 6 μK) →
        (∀ (c : Fin m) (k : Fin 6) (ψ : E4 → ℝ), MemLp ψ ((6 : ℝ≥0∞) / 5) μK →
          Tendsto (fun n => ∫ x : E4, F n c k x * ψ x ∂μK) atTop
            (𝓝 (∫ x : E4, «F∞» c k x * ψ x ∂μK))) →
        (∀ n c k, MemLp (ζ n c k) ⊤ μK) →
        (∀ n c k, ∀ᵐ x ∂μK, ‖ζ n c k x‖ ≤ ρ n ^ 2 * M_ζ) →
        (∀ n, ∀ᵐ x ∂μK, ∀ (c : Fin m) (a : Fin 3),
          (1 / 2 : ℝ) * (F n c (b a) x +
            ∑ k : Fin 6, h (g n x) (b a) k * F n c k x) = ζ n c (b a) x) →
        ∀ᵐ x ∂μK, ∀ (c : Fin m) (k : Fin 6),
          «F∞» c k x + «F∞» c (ASDGeometry.complementaryPair k) x = 0 := by
  dsimp only
  intro K hK m MF Mζ hMF hMζ g ρ F ζ «F∞» hgm hg hρ hF hFLim hWeak hζ hζBound hEq
  let volume4 : Measure E4 := volume
  let ν := volume4.restrict K
  have hFinite : IsFiniteMeasure ν := ⟨by
    change volume4.restrict K univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  have hOn : ∀ᵐ x ∂ν, x ∈ K := ae_restrict_mem hK.isClosed.measurableSet
  have tested (c : Fin m) (a : Fin 3) (ψ : E4 → ℝ) (hψ : MemLp ψ q ν) :
      (∫ x : E4, «F∞» c (row a) x * ψ x ∂ν) +
        (∫ x : E4, «F∞» c (ASDGeometry.complementaryPair (row a)) x * ψ x ∂ν) = 0 := by
    let i := row a
    let hI := fun k : Fin 6 => coeff 1 i k
    let d := fun (n : ℕ) (k : Fin 6) (x : E4) => coeff (g n x) i k - hI k
    let T := fun (n : ℕ) (k : Fin 6) (x : E4) => F n c k x * ψ x
    let A := fun (n : ℕ) (k : Fin 6) => ∫ x, T n k x ∂ν
    let E := fun (n : ℕ) (k : Fin 6) => ∫ x, d n k x * T n k x ∂ν
    let ALim := fun k : Fin 6 => ∫ x, «F∞» c k x * ψ x ∂ν
    let Z := fun n : ℕ => ∫ x, ζ n c i x * ψ x ∂ν
    let Cψ := (eLpNorm ψ q ν).toReal
    let C := MF * Cψ
    have hC : 0 ≤ C := mul_nonneg hMF ENNReal.toReal_nonneg
    have hT (n : ℕ) (k : Fin 6) : Integrable (T n k) ν ∧ (∫ x, ‖T n k x‖ ∂ν) ≤ C := by
      obtain ⟨hMem, hBound⟩ := integrable_pairing ν (F n c k) ψ (hF n c k).1 hψ
      exact ⟨hMem, hBound.trans (mul_le_mul_of_nonneg_right (hF n c k).2 ENNReal.toReal_nonneg)⟩
    have hdMeas (n : ℕ) (k : Fin 6) : AEStronglyMeasurable (d n k) ν :=
      ((measurable_coefficient (hgm n) i k).sub measurable_const).aestronglyMeasurable
    have hUniform (k : Fin 6) (δ : ℝ) (hδ : 0 < δ) :
        ∀ᶠ n in atTop, ∀ᵐ x ∂ν, ‖d n k x‖ ≤ δ := by
      filter_upwards [uniform_coefficient K g hg i k δ hδ] with n hn
      exact hOn.mono fun x hx => hn x hx
    have hE (k : Fin 6) : Tendsto (fun n => E n k) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.2
      intro ε hε
      let δ := ε / (C + 1)
      have hC1 : 0 < C + 1 := by linarith
      have hδ : 0 < δ := div_pos hε hC1
      filter_upwards [hUniform k δ hδ] with n hd
      have hB := (bounded_pairing ν (d n k) (T n k) δ (hdMeas n k) (hT n k).1 hd).2
      rw [dist_zero_right]
      have hSub : δ * C < ε := by
        calc
          _ < δ * (C + 1) := mul_lt_mul_of_pos_left (by linarith) hδ
          _ = _ := div_mul_cancel₀ _ hC1.ne'
      exact (hB.trans (mul_le_mul_of_nonneg_left (hT n k).2 hδ.le)).trans_lt hSub
    have hψ1 : Integrable ψ ν := memLp_one_iff_integrable.1 (hψ.mono_exponent one_le_q)
    have hZ : Tendsto Z atTop (𝓝 0) := by
      have hCtrl : Tendsto (fun n => ρ n ^ 2 * Mζ * (∫ x, ‖ψ x‖ ∂ν)) atTop (𝓝 0) := by
        simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] using
          ((hρ.pow 2).mul_const Mζ).mul_const (∫ x, ‖ψ x‖ ∂ν)
      apply Metric.tendsto_nhds.2
      intro ε hε
      filter_upwards [hCtrl.eventually (gt_mem_nhds hε)] with n hn
      rw [dist_zero_right]
      exact ((bounded_pairing ν (ζ n c i) ψ (ρ n ^ 2 * Mζ) (hζ n c i).aestronglyMeasurable
        hψ1 (hζBound n c i)).2).trans_lt hn
    let S := fun n => (1 / 2 : ℝ) * (A n i + ∑ k : Fin 6, (hI k * A n k + E n k))
    have hTestEq : ∀ᶠ n in atTop, S n = Z n := by
      have hB : ∀ᶠ n in atTop, ∀ k : Fin 6, ∀ᵐ x ∂ν, ‖d n k x‖ ≤ 1 :=
        eventually_all.2 fun k => hUniform k 1 zero_lt_one
      filter_upwards [hB] with n hn
      let J := fun (k : Fin 6) (x : E4) => hI k * T n k x + d n k x * T n k x
      have hI₁ (k : Fin 6) : Integrable (fun x => hI k * T n k x) ν := (hT n k).1.const_mul _
      have hI₂ (k : Fin 6) : Integrable (fun x => d n k x * T n k x) ν :=
        (bounded_pairing ν (d n k) (T n k) 1 (hdMeas n k) (hT n k).1 (hn k)).1
      have hI₃ (k : Fin 6) : Integrable (J k) ν := (hI₁ k).add (hI₂ k)
      have hSum : Integrable (fun x => ∑ k : Fin 6, J k x) ν :=
        integrable_finsetSum Finset.univ (fun k _ => hI₃ k)
      have hEntry (k : Fin 6) : (∫ x, J k x ∂ν) = hI k * A n k + E n k := by
        change (∫ x, hI k * T n k x + d n k x * T n k x ∂ν) = _
        rw [integral_add (hI₁ k) (hI₂ k), integral_const_mul]
      calc
        S n = ∫ x, (1 / 2 : ℝ) * (T n i x + ∑ k : Fin 6, J k x) ∂ν := by
          rw [integral_const_mul, integral_add (hT n i).1 hSum, integral_finsetSum Finset.univ (fun k _ => hI₃ k)]
          simp only [hEntry, S, A]
        _ = Z n := by
          apply integral_congr_ae
          filter_upwards [hEq n] with x hx
          have hRow : (1 / 2 : ℝ) * (F n c i x + ∑ k : Fin 6, coeff (g n x) i k * F n c k x) =
              ζ n c i x := hx c a
          change (1 / 2 : ℝ) * (F n c i x * ψ x + ∑ k : Fin 6, J k x) = ζ n c i x * ψ x
          calc
            _ = ((1 / 2 : ℝ) * (F n c i x + ∑ k : Fin 6, coeff (g n x) i k * F n c k x)) * ψ x := by
              rw [mul_assoc, add_mul, Finset.sum_mul]
              congr 2
              apply Finset.sum_congr rfl
              intro k _
              change hI k * (F n c k x * ψ x) + (coeff (g n x) i k - hI k) * (F n c k x * ψ x) = _
              ring
            _ = _ := by rw [hRow]
    have hA (k : Fin 6) : Tendsto (fun n => A n k) atTop (𝓝 (ALim k)) := hWeak c k ψ hψ
    have hEntries : Tendsto (fun n => ∑ k : Fin 6, (hI k * A n k + E n k)) atTop
        (𝓝 (∑ k : Fin 6, hI k * ALim k)) := by
      apply tendsto_finsetSum Finset.univ
      intro k _
      simpa only [add_zero] using ((hA k).const_mul (hI k)).add (hE k)
    have hS : Tendsto S atTop (𝓝 ((1 / 2 : ℝ) * (ALim i + ∑ k : Fin 6, hI k * ALim k))) :=
      ((hA i).add hEntries).const_mul (1 / 2 : ℝ)
    have hZS : Z =ᶠ[atTop] S := hTestEq.mono fun _ hn => hn.symm
    have hZero := tendsto_nhds_unique hS (hZ.congr' hZS)
    have hId : ∑ k : Fin 6, hI k * ALim k = ALim (ASDGeometry.complementaryPair i) := by
      simp [hI, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient_exact.2.1, ite_mul]
    rw [hId] at hZero
    have hRowZero : ALim i + ALim (ASDGeometry.complementaryPair i) = 0 := by linarith
    exact hRowZero
  have hThree (c : Fin m) (a : Fin 3) : ∀ᵐ x ∂ν,
      «F∞» c (row a) x + «F∞» c (ASDGeometry.complementaryPair (row a)) x = 0 := by
    let i := row a
    let j := ASDGeometry.complementaryPair i
    let w := fun x => «F∞» c i x + «F∞» c j x
    have hW : MemLp w 6 ν := (hFLim c i).add (hFLim c j)
    have hWq : MemLp w q ν := hW.mono_exponent q_le_six
    have hWi := tested c a w hWq
    have hI := (integrable_pairing ν w w hW hWq).1
    have hSq : (∫ x, w x * w x ∂ν) = 0 := by
      change (∫ x, («F∞» c i x + «F∞» c j x) * w x ∂ν) = 0
      simp_rw [add_mul]
      rwa [integral_add (integrable_pairing ν («F∞» c i) w (hFLim c i) hWq).1
        (integrable_pairing ν («F∞» c j) w (hFLim c j) hWq).1]
    have hAE := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall (fun x => mul_self_nonneg (w x))) hI).1 hSq
    filter_upwards [hAE] with x hx
    exact (mul_eq_zero.mp hx).elim id id
  have hAll : ∀ᵐ x ∂ν, ∀ c : Fin m, ∀ a : Fin 3,
      «F∞» c (row a) x + «F∞» c (ASDGeometry.complementaryPair (row a)) x = 0 :=
    eventually_all.2 fun c => eventually_all.2 (hThree c)
  exact hAll.mono fun x hx c => all_pairs_from_three (fun k => «F∞» c k x) (hx c)

end KnotHolonomy.ProofExecution20261113.FourCoordinateRescaledPhysicalASDWeakLimit

run_cmd Lean.logInfo "B443_SOURCE_EOF"
