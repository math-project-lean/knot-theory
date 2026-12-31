import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import KnotHolonomy.ProofExecution20261113.OriginalGoodBallCoulombHasItsSameHolderFields
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoulombHasItsSameLocalW16

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function
open scoped Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 12500000
open MeasureTheory KnotHolonomy.ProofExecution20261113
open scoped ENNReal ContDiff BigOperators
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalPhysicalCoulombHasItsSameLocalW16 (lebesgueWeakJet coordinateDerivative)
open OriginalGoodBallCoulombHasItsSameHolderFields
set_option maxHeartbeats 54000000
set_option maxRecDepth 28000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameTranslatedWeakPrincipalRowsHaveAUniformSixthPowerMajorantOnThePhysicalWindow

private theorem cutoff_bounds
    {χ : E4 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ tsupport χ,
      |χ x| ≤ M ∧ ∀ j, |coordinateDerivative χ j x| ≤ M := by
  let D := fun x => |χ x| + ∑ j, |coordinateDerivative χ j x|
  have hd (j : Fin 4) : Continuous (coordinateDerivative χ j) := by
    unfold coordinateDerivative
    exact (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hD : Continuous D :=
    hχ.continuous.abs.add (continuous_finsetSum _ fun j _ => (hd j).abs)
  have hk : IsCompact (tsupport χ) := hc
  obtain ⟨R, hR⟩ := hk.exists_bound_of_continuousOn hD.continuousOn
  refine ⟨|R|, abs_nonneg _, ?_⟩
  intro x hx
  have he : D x ≤ |R| := by
    have hb := hR x hx
    rw [Real.norm_eq_abs] at hb
    exact (le_abs_self _).trans (hb.trans (le_abs_self _))
  constructor
  · exact (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans he
  intro j
  have hj : |coordinateDerivative χ j x| ≤ ∑ i, |coordinateDerivative χ i x| :=
    Finset.single_le_sum (f := fun i => |coordinateDerivative χ i x|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  exact hj.trans ((le_add_of_nonneg_left (abs_nonneg _)).trans he)

private theorem four_sum
    {g : Fin 4 → E4 → ℝ} {R : ℝ}
    (hg : ∀ j, MemLp (g j) 6 volume ∧ (eLpNorm (g j) 6 volume).toReal ≤ R) :
    MemLp (∑ j, g j) 6 volume ∧
      (eLpNorm (∑ j, g j) 6 volume).toReal ≤ 4 * R := by
  refine ⟨memLp_finsetSum' _ (fun j _ => (hg j).1), ?_⟩
  have hfin : (∑ j, eLpNorm (g j) 6 volume) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun j _ => (hg j).1.eLpNorm_ne_top
  refine (ENNReal.toReal_mono hfin (eLpNorm_sum_le (by norm_num))).trans ?_
  rw [ENNReal.toReal_sum (fun j _ => (hg j).1.eLpNorm_ne_top)]
  calc
    _ ≤ ∑ _j : Fin 4, R := Finset.sum_le_sum fun j _ => (hg j).2
    _ = 4 * R := by simp

/-- The support restriction is taken before forming the sixteen norms.
In particular this estimate uses no shifted copy of the jet. -/
private theorem local_mass
    {S Ω : Set E4} (hk : IsCompact S) (hs : S ⊆ Ω)
    {J : Fin 4 → Fin 4 → E4 → ℝ} {L : ℝ}
    (hJ : ∀ j i, MemLp (J j i) 6 (volume.restrict Ω) ∧
      (eLpNorm (J j i) 6 (volume.restrict Ω)).toReal ≤ L) :
    ∃ G : E4 → ℝ, MemLp G 6 volume ∧
      (eLpNorm G 6 volume).toReal ≤
        (eLpNorm (S.indicator (fun _ => (1 : ℝ))) 6 volume).toReal + 4 * (4 * L) ∧
      (∀ x ∈ S, G x = 1 + ∑ j, ∑ i, |J j i x|) ∧
      (∀ x ∉ S, G x = 0) := by
  let I := S.indicator (fun _ => (1 : ℝ))
  let H := fun j i => S.indicator (J j i)
  let P := fun j i (x : E4) => ‖H j i x‖
  have hI : MemLp I 6 volume :=
    memLp_indicator_const 6 hk.measurableSet 1 (Or.inr hk.measure_lt_top.ne)
  have hP (j i : Fin 4) :
      MemLp (P j i) 6 volume ∧ (eLpNorm (P j i) 6 volume).toReal ≤ L := by
    have hm : volume.restrict S ≤ volume.restrict Ω :=
      Measure.restrict_mono_set volume hs
    have hH : MemLp (H j i) 6 volume :=
      (memLp_indicator_iff_restrict hk.measurableSet).2 ((hJ j i).1.mono_measure hm)
    refine ⟨hH.norm, ?_⟩
    unfold P
    rw [eLpNorm_norm _ hH.aestronglyMeasurable]
    unfold H
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hk.measurableSet]
    exact (ENNReal.toReal_mono (hJ j i).1.eLpNorm_ne_top
      (eLpNorm_mono_measure _ hm)).trans (hJ j i).2
  let Q := ∑ j, ∑ i, P j i
  have hQ : MemLp Q 6 volume ∧ (eLpNorm Q 6 volume).toReal ≤ 4 * (4 * L) :=
    four_sum (g := fun j => ∑ i, P j i) (fun j => four_sum (hP j))
  refine ⟨I + Q, hI.add hQ.1, ?_, ?_, ?_⟩
  · have hn := ENNReal.add_ne_top.mpr ⟨hI.eLpNorm_ne_top, hQ.1.eLpNorm_ne_top⟩
    refine (ENNReal.toReal_mono hn (eLpNorm_add_le (by norm_num))).trans ?_
    rw [ENNReal.toReal_add hI.eLpNorm_ne_top hQ.1.eLpNorm_ne_top]
    exact add_le_add le_rfl hQ.2
  · intro x hx
    simp only [Pi.add_apply, I, Q, Finset.sum_apply, P, H,
      Set.indicator_of_mem hx, Real.norm_eq_abs]
  · intro x hx
    simp [I, Q, Finset.sum_apply, P, H, Set.indicator_of_notMem hx]

/-- Keep the translated coefficient on the differentiated difference.
The error thus involves precisely the unshifted row entries. -/
private theorem row_estimate
    (a b p q : Fin 4 → Fin 4 → ℝ) (d z : Fin 4 → ℝ)
    (c r s M L t : ℝ)
    (hm : 0 ≤ M) (hl : 0 ≤ L) (ht : 0 ≤ t)
    (hc : |c| ≤ M) (hd : ∀ j, |d j| ≤ M)
    (ha : ∀ j i, |b j i| ≤ L ∧ |b j i - a j i| ≤ L * t)
    (hz : ∀ i, |z i| ≤ L * t) (hr : |s - r| ≤ L * t)
    (hp : (∑ j, ∑ i, a j i * p j i) = r)
    (hq : (∑ j, ∑ i, b j i * q j i) = s) :
    |∑ j, ∑ i, b j i * (d j * z i + c * (q j i - p j i))| ≤
      (16 * (L * M * L) + M * L) * t * (1 + ∑ j, ∑ i, |p j i|) := by
  let E := fun j i => b j i * d j * z i - c * (b j i - a j i) * p j i
  have he (j i : Fin 4) :
      |E j i| ≤ L * M * L * t + M * L * t * |p j i| := by
    unfold E
    refine (abs_sub _ _).trans ?_
    simp only [abs_mul]
    have h1 := mul_le_mul (ha j i).1 (hd j) (abs_nonneg _) hl
    have h2 := mul_le_mul hc (ha j i).2 (abs_nonneg _) hm
    refine add_le_add ?_ ?_
    · exact (mul_le_mul h1 (hz i) (abs_nonneg _) (mul_nonneg hl hm)).trans
        (by exact le_of_eq (by ring))
    · exact (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)).trans
        (by exact le_of_eq (by ring))
  have hsum : |∑ j, ∑ i, E j i| ≤
      16 * (L * M * L) * t + M * L * t * (∑ j, ∑ i, |p j i|) := by
    calc
      _ ≤ ∑ j, ∑ i, (L * M * L * t + M * L * t * |p j i|) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
        intro j _
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => he j i)
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
        ring
  have hid : (∑ j, ∑ i, b j i * (d j * z i + c * (q j i - p j i))) =
      (∑ j, ∑ i, E j i) + c * (s - r) := by
    rw [← hp, ← hq]
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    unfold E
    ring
  rw [hid]
  have hf : |c * (s - r)| ≤ M * (L * t) := by
    rw [abs_mul]
    exact mul_le_mul hc hr (abs_nonneg _) hm
  refine (abs_add_le _ _).trans ((add_le_add hsum hf).trans ?_)
  have hpos : 0 ≤ 16 * (L * M * L) * t * (∑ j, ∑ i, |p j i|) := by
    positivity
  linarith only [hpos]

theorem one_sixth_power_envelope_bounds_the_cutoff_values_and_all_translated_principal_rows :
  ∀ (χ : E4 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
    ∀ L : ℝ, 0 ≤ L → ∃ B : ℝ, 0 < B ∧
    ∀ (Ω : Set E4), IsOpen Ω →
    ∀ (A : E4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (u f : Fin 4 → E4 → ℝ) (J : Fin 4 → Fin 4 → E4 → ℝ) (h : E4) (t : ℝ),
      tsupport χ ⊆ Ω → (∀ x ∈ tsupport χ, x + h ∈ Ω) → ‖h‖ ≤ t →
      let μ : Measure E4 := volume
      (∀ j i, MemLp (J j i) 6 (μ.restrict Ω) ∧
        (eLpNorm (J j i) 6 (μ.restrict Ω)).toReal ≤ L) →
      (∀ᵐ x ∂μ.restrict Ω, ∀ k, (∑ j, ∑ i, A x k j i * J j i x) = f k x) →
      (∀ x ∈ tsupport χ, ∀ k j i, |A (x + h) k j i| ≤ L ∧
        |A (x + h) k j i - A x k j i| ≤ L * t) →
      (∀ x ∈ tsupport χ, ∀ i, |u i (x + h) - u i x| ≤ L * t ∧
        |f i (x + h) - f i x| ≤ L * t) →
      let v := fun (i : Fin 4) (x : E4) => χ x * (u i (x + h) - u i x)
      let K := fun (j i : Fin 4) (x : E4) =>
        coordinateDerivative χ j x * (u i (x + h) - u i x) +
          χ x * (J j i (x + h) - J j i x)
      ∃ F : E4 → ℝ, MemLp F 6 μ ∧ (eLpNorm F 6 μ).toReal ≤ B * t ∧
        ∀ᵐ x ∂μ, ∀ k, |v k x| ≤ F x ∧
          |∑ j, ∑ i, A (x + h) k j i * K j i x| ≤ F x := by
  intro χ hχ hc L hl
  obtain ⟨M, hm, hM⟩ := cutoff_bounds hχ hc
  let C := 16 * (L * M * L) + M * L
  let R := (eLpNorm ((tsupport χ).indicator (fun _ => (1 : ℝ))) 6 volume).toReal +
    4 * (4 * L)
  have hC : 0 ≤ C := by unfold C; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  refine ⟨C * R + 1, by positivity, ?_⟩
  intro Ω hΩ A u f J h t hs hshift hnorm
  dsimp only
  intro hJ heq hA hu
  have ht : 0 ≤ t := (norm_nonneg _).trans hnorm
  have hk : IsCompact (tsupport χ) := hc
  obtain ⟨G, hG, hb, hin, hout⟩ := local_mass hk hs hJ
  change (eLpNorm G 6 volume).toReal ≤ R at hb
  refine ⟨(C * t) • G, hG.const_mul (C * t), ?_, ?_⟩
  · rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm,
      Real.norm_of_nonneg (mul_nonneg hC ht)]
    calc
      _ ≤ C * t * R := mul_le_mul_of_nonneg_left hb (mul_nonneg hC ht)
      _ = C * R * t := by ring
      _ ≤ (C * R + 1) * t :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ht
  have he := (ae_restrict_iff' hΩ.measurableSet).mp heq
  have he' := (measurePreserving_add_right (volume : Measure E4) h).quasiMeasurePreserving.ae he
  filter_upwards [he, he'] with x hx hy
  intro k
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hxS : x ∈ tsupport χ
  · rw [hin x hxS]
    obtain ⟨hval, hder⟩ := hM x hxS
    constructor
    · rw [abs_mul]
      have hsmall : M * L ≤ C := le_add_of_nonneg_left (by positivity)
      have hmass : (1 : ℝ) ≤ 1 + ∑ j, ∑ i, |J j i x| :=
        le_add_of_nonneg_right (by positivity)
      calc
        _ ≤ M * (L * t) :=
          mul_le_mul hval (hu x hxS k).1 (abs_nonneg _) hm
        _ = M * L * t := by ring
        _ ≤ C * t := mul_le_mul_of_nonneg_right hsmall ht
        _ ≤ C * t * (1 + ∑ j, ∑ i, |J j i x|) :=
          le_mul_of_one_le_right (mul_nonneg hC ht) hmass
    · exact row_estimate (A x k) (A (x + h) k)
        (fun j i => J j i x) (fun j i => J j i (x + h))
        (fun j => coordinateDerivative χ j x) (fun i => u i (x + h) - u i x)
        (χ x) (f k x) (f k (x + h)) M L t hm hl ht hval hder
        (hA x hxS k) (fun i => (hu x hxS i).1) (hu x hxS k).2
        (hx (hs hxS) k) (hy (hshift x hxS) k)
  · have hz : χ x = 0 := by
      by_contra hn
      exact hxS (subset_tsupport χ hn)
    have hd (j : Fin 4) : coordinateDerivative χ j x = 0 := by
      have hsub : tsupport (coordinateDerivative χ j) ⊆ tsupport χ :=
        tsupport_fderiv_apply_subset ℝ (f := χ) (S4StereographicMetric.basis j)
      by_contra hn
      exact hxS (hsub (subset_tsupport _ hn))
    simp [hout x hxS, hz, hd]

end KnotHolonomy.ProofExecution20261113.OriginalTheSameTranslatedWeakPrincipalRowsHaveAUniformSixthPowerMajorantOnThePhysicalWindow
